module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Chyzak, Karen Yeats, "Bijections
   Between Łukasiewicz Walks and Generalized Tandem Walks", arXiv:1810.04117,
   https://arxiv.org/abs/1810.04117. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1810_04117.Transducer

/-!
# Parameters, Invariants, and the Main Bijection $\Phi_p : \mathcal{L}_p \simeq \mathcal{T}_p$
(`arXiv:1810.04117`, Sections 3.2–3.4)

Formalizes the abstract parameter framework (`WalkParam`), the concrete parameters
($\lambda, \zeta, \xi, v, z, \bar x, \bar y, k, \bar k, \bar r, \bar s$), the transition-variation
table (Figure 12), Proposition 5 (Equations (2)–(4) and strictness conditions), and the main
bijection Theorem 6 ($\mathcal{L}_p(n) \simeq \mathcal{T}_p(n)$ for $p \ge 1$ preserving
$k \mapsto \bar k$ and $|-1| \mapsto |(1,-1)|$). (Proposition 7 is in `Observations`.)

## Main declarations

- `WalkParam`: parameter tuple $(\alpha, \bar\alpha, \sigma_1, \sigma_2)$ acting additively
  on $\Sigma_p^\ast$, $S_p^\ast$, $A_p^\ast$, and $\mathbb{N}$.
- `lrTrace`, `rlTrace`: prefix/suffix state sequences
  $(H_{\mathrm{LR}, i}^{(w)}, v_{\mathrm{LR}, i}^{(w)})$ and
  $(H_{\mathrm{RL}, i}^{(\bar w)}, v_{\mathrm{RL}, i}^{(\bar w)})$.
- `lrParam`, `rlParam`, `lrDelta`, `rlDelta`, `TransitionInstance.delta`: LR/RL values,
  variations of a `WalkParam`, and transition variation $\Delta_\tau q$.
- `lenH`, `wtL`, `wtM`, `prop_ways_to_be_empty`: stack weights and Proposition 4.
- `paramLambda`, `paramZeta`, `paramXi`, `paramV`, `paramZ`, `paramXBar`, `paramYBar`,
  `paramK`, `paramKBar`, `paramRBar`, `paramSBar`: the 11 concrete parameters of Section 3.3.
- `TransitionInstance`, `fig_variations_gen_p`, `prop_inequalities`: Figure 12 per-tag variation
  table and Proposition 5 (including exact strictness characterizations).
- `phiP_of_isLukasiewiczWord`, `psiP_of_isPTandemWord`, `pLukasiewiczEquivPTandem` (Theorem 6):
  the main bijection $\mathcal{L}_p(n) \simeq \mathcal{T}_p(n)$ for $p \ge 1$ preserving length,
  $k \mapsto \bar k$, and `down` $\mapsto$ `SE`.
- `lrParam_paramSBar`, `lrParam_paramRBar`: closed forms for $\bar s_{\mathrm{LR}, i}^{(w)}$ and
  $\bar r_{\mathrm{LR}, i}^{(w)}$ (used in `Observations`).

## Source correspondence

- `sixsteps.tex`:
  - Section 3.2 (lines 1764–1930): `WalkParam`, `lrTrace`, `rlTrace`, `lrParam`, `rlParam`,
    `lrDelta`, `rlDelta`, `TransitionInstance.delta`.
  - Section 3.3 (lines 1932–2139): `prop_ways_to_be_empty`, concrete parameters,
    `TransitionInstance`, `fig_variations_gen_p`, `prop_inequalities`.
  - Section 3.4 (lines 2141–2267): `pLukasiewiczEquivPTandem` (Theorem 6). (Proposition 7 is in
    `Observations.lean`.)

## Formalization notes

In the proof of Theorem 6 (`sixsteps.tex`, line 2202), the sign of $z_{\mathrm{RL}, i}^{(\bar w)}$
is stated as nonnegative, whereas
$z_{\mathrm{RL}, i}^{(\bar w)} = \zeta_{\mathrm{RL}, i}^{(\bar w)} + v_{\mathrm{RL}, i}^{(\bar w)}
= -(\mathrm{wt}_\ell(H_i) + v_i) \le 0$ (meaning every suffix anchored at final height $0$ starts
at height $-z_{\mathrm{RL}, i}^{(\bar w)} \ge 0$ and remains in the upper half plane). The theorem
itself is unaffected (`rlTrace_suffix_height_eq`, `rlTrace_suffix_height_nonpos`).
-/

@[expose] public section

namespace Papers.arxiv_1810_04117

/-! ### Section 3.2: Parameters, LR/RL Traces, and Variations -/

/-- An abstract parameter $q = (\alpha, \bar\alpha, \sigma_1, \sigma_2)$ acting as a tuple
of monoid morphisms to `ℤ` on letters in $\Sigma_p$, $S_p$, $A_p$, and counter `v : ℕ`. -/
@[ext]
structure WalkParam (p : ℕ) : Type where
  /-- Weight on input letters $\mu \in \Sigma_p$. -/
  alpha : LukasiewiczStep p → ℤ
  /-- Weight on output letters $\bar a \in S_p$. -/
  alphaBar : PTandemStep p → ℤ
  /-- Weight on stack letters $a_{\ell,m} \in A_p$. -/
  sigma1 : StackLetter p → ℤ
  /-- Scalar multiplier for the counter $v \in \mathbb{N}$ ($\sigma_2(v) = v \cdot \sigma_2(1)$).
  -/
  sigma2 : ℤ

namespace WalkParam

/-- Word evaluation of `alpha` on `List (LukasiewiczStep p)`. -/
def evalAlpha {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p)) : ℤ :=
  (w.map q.alpha).sum

/-- Word evaluation of `alphaBar` on `List (PTandemStep p)`. -/
def evalAlphaBar {p : ℕ} (q : WalkParam p) (wBar : List (PTandemStep p)) : ℤ :=
  (wBar.map q.alphaBar).sum

/-- Word evaluation of `sigma1` on a stack `H : List (StackLetter p)`. -/
def evalSigma1 {p : ℕ} (q : WalkParam p) (H : List (StackLetter p)) : ℤ :=
  (H.map q.sigma1).sum

/-- Linear evaluation of `sigma2` on counter `v : ℕ`. -/
def evalSigma2 {p : ℕ} (q : WalkParam p) (v : ℕ) : ℤ :=
  (v : ℤ) * q.sigma2

@[simp, grind =] theorem evalAlpha_nil {p : ℕ} (q : WalkParam p) : q.evalAlpha [] = 0 := rfl
@[simp, grind =] theorem evalAlpha_cons {p : ℕ} (q : WalkParam p) (μ : LukasiewiczStep p)
    (w : List (LukasiewiczStep p)) :
    q.evalAlpha (μ :: w) = q.alpha μ + q.evalAlpha w := by simp [evalAlpha]
@[simp, grind =] theorem evalAlpha_append {p : ℕ} (q : WalkParam p)
    (w₁ w₂ : List (LukasiewiczStep p)) :
    q.evalAlpha (w₁ ++ w₂) = q.evalAlpha w₁ + q.evalAlpha w₂ := by
  simp [evalAlpha, List.sum_append]

@[simp, grind =] theorem evalAlphaBar_nil {p : ℕ} (q : WalkParam p) :
    q.evalAlphaBar [] = 0 := rfl
@[simp, grind =] theorem evalAlphaBar_cons {p : ℕ} (q : WalkParam p) (a : PTandemStep p)
    (wBar : List (PTandemStep p)) :
    q.evalAlphaBar (a :: wBar) = q.alphaBar a + q.evalAlphaBar wBar := by simp [evalAlphaBar]
@[simp, grind =] theorem evalAlphaBar_append {p : ℕ} (q : WalkParam p)
    (w₁ w₂ : List (PTandemStep p)) :
    q.evalAlphaBar (w₁ ++ w₂) = q.evalAlphaBar w₁ + q.evalAlphaBar w₂ := by
  simp [evalAlphaBar, List.sum_append]

@[simp, grind =] theorem evalSigma1_nil {p : ℕ} (q : WalkParam p) : q.evalSigma1 [] = 0 := rfl
@[simp, grind =] theorem evalSigma1_cons {p : ℕ} (q : WalkParam p) (a : StackLetter p)
    (H : List (StackLetter p)) :
    q.evalSigma1 (a :: H) = q.sigma1 a + q.evalSigma1 H := by simp [evalSigma1]
@[simp, grind =] theorem evalSigma1_append {p : ℕ} (q : WalkParam p)
    (H₁ H₂ : List (StackLetter p)) :
    q.evalSigma1 (H₁ ++ H₂) = q.evalSigma1 H₁ + q.evalSigma1 H₂ := by
  simp [evalSigma1, List.sum_append]

@[simp, grind =] theorem evalSigma2_zero {p : ℕ} (q : WalkParam p) : q.evalSigma2 0 = 0 := by
  simp [evalSigma2]

/-- Pointwise sum of two `WalkParam`s. -/
def add {p : ℕ} (q₁ q₂ : WalkParam p) : WalkParam p where
  alpha μ := q₁.alpha μ + q₂.alpha μ
  alphaBar a := q₁.alphaBar a + q₂.alphaBar a
  sigma1 b := q₁.sigma1 b + q₂.sigma1 b
  sigma2 := q₁.sigma2 + q₂.sigma2

/-- Pointwise difference of two `WalkParam`s. -/
def sub {p : ℕ} (q₁ q₂ : WalkParam p) : WalkParam p where
  alpha μ := q₁.alpha μ - q₂.alpha μ
  alphaBar a := q₁.alphaBar a - q₂.alphaBar a
  sigma1 b := q₁.sigma1 b - q₂.sigma1 b
  sigma2 := q₁.sigma2 - q₂.sigma2

/-- Integer scalar multiple of a `WalkParam`. -/
def smul {p : ℕ} (c : ℤ) (q : WalkParam p) : WalkParam p where
  alpha μ := c * q.alpha μ
  alphaBar a := c * q.alphaBar a
  sigma1 b := c * q.sigma1 b
  sigma2 := c * q.sigma2

instance instAdd {p : ℕ} : Add (WalkParam p) := ⟨add⟩
instance instSub {p : ℕ} : Sub (WalkParam p) := ⟨sub⟩
instance instSMul {p : ℕ} : SMul ℤ (WalkParam p) := ⟨smul⟩

@[simp] theorem add_alpha {p : ℕ} (q₁ q₂ : WalkParam p) (μ : LukasiewiczStep p) :
    (q₁ + q₂).alpha μ = q₁.alpha μ + q₂.alpha μ := rfl
@[simp] theorem add_alphaBar {p : ℕ} (q₁ q₂ : WalkParam p) (a : PTandemStep p) :
    (q₁ + q₂).alphaBar a = q₁.alphaBar a + q₂.alphaBar a := rfl
@[simp] theorem add_sigma1 {p : ℕ} (q₁ q₂ : WalkParam p) (b : StackLetter p) :
    (q₁ + q₂).sigma1 b = q₁.sigma1 b + q₂.sigma1 b := rfl
@[simp] theorem add_sigma2 {p : ℕ} (q₁ q₂ : WalkParam p) :
    (q₁ + q₂).sigma2 = q₁.sigma2 + q₂.sigma2 := rfl

@[simp] theorem sub_alpha {p : ℕ} (q₁ q₂ : WalkParam p) (μ : LukasiewiczStep p) :
    (q₁ - q₂).alpha μ = q₁.alpha μ - q₂.alpha μ := rfl
@[simp] theorem sub_alphaBar {p : ℕ} (q₁ q₂ : WalkParam p) (a : PTandemStep p) :
    (q₁ - q₂).alphaBar a = q₁.alphaBar a - q₂.alphaBar a := rfl
@[simp] theorem sub_sigma1 {p : ℕ} (q₁ q₂ : WalkParam p) (b : StackLetter p) :
    (q₁ - q₂).sigma1 b = q₁.sigma1 b - q₂.sigma1 b := rfl
@[simp] theorem sub_sigma2 {p : ℕ} (q₁ q₂ : WalkParam p) :
    (q₁ - q₂).sigma2 = q₁.sigma2 - q₂.sigma2 := rfl

@[simp] theorem smul_alpha {p : ℕ} (c : ℤ) (q : WalkParam p) (μ : LukasiewiczStep p) :
    (c • q).alpha μ = c * q.alpha μ := rfl
@[simp] theorem smul_alphaBar {p : ℕ} (c : ℤ) (q : WalkParam p) (a : PTandemStep p) :
    (c • q).alphaBar a = c * q.alphaBar a := rfl
@[simp] theorem smul_sigma1 {p : ℕ} (c : ℤ) (q : WalkParam p) (b : StackLetter p) :
    (c • q).sigma1 b = c * q.sigma1 b := rfl
@[simp] theorem smul_sigma2 {p : ℕ} (c : ℤ) (q : WalkParam p) :
    (c • q).sigma2 = c * q.sigma2 := rfl

@[simp] theorem evalAlpha_add {p : ℕ} (q₁ q₂ : WalkParam p) (w : List (LukasiewiczStep p)) :
    (q₁ + q₂).evalAlpha w = q₁.evalAlpha w + q₂.evalAlpha w := by
  induction w with
  | nil => simp
  | cons μ w ih => simp only [evalAlpha_cons, add_alpha, ih]; ring

@[simp] theorem evalAlphaBar_add {p : ℕ} (q₁ q₂ : WalkParam p) (wBar : List (PTandemStep p)) :
    (q₁ + q₂).evalAlphaBar wBar = q₁.evalAlphaBar wBar + q₂.evalAlphaBar wBar := by
  induction wBar with
  | nil => simp
  | cons a wBar ih => simp only [evalAlphaBar_cons, add_alphaBar, ih]; ring

@[simp] theorem evalSigma1_add {p : ℕ} (q₁ q₂ : WalkParam p) (H : List (StackLetter p)) :
    (q₁ + q₂).evalSigma1 H = q₁.evalSigma1 H + q₂.evalSigma1 H := by
  induction H with
  | nil => simp
  | cons b H ih => simp only [evalSigma1_cons, add_sigma1, ih]; ring

@[simp] theorem evalSigma2_add {p : ℕ} (q₁ q₂ : WalkParam p) (v : ℕ) :
    (q₁ + q₂).evalSigma2 v = q₁.evalSigma2 v + q₂.evalSigma2 v := by
  simp only [evalSigma2, add_sigma2]; ring

@[simp] theorem evalAlpha_sub {p : ℕ} (q₁ q₂ : WalkParam p) (w : List (LukasiewiczStep p)) :
    (q₁ - q₂).evalAlpha w = q₁.evalAlpha w - q₂.evalAlpha w := by
  induction w with
  | nil => simp
  | cons μ w ih => simp only [evalAlpha_cons, sub_alpha, ih]; ring

@[simp] theorem evalAlphaBar_sub {p : ℕ} (q₁ q₂ : WalkParam p) (wBar : List (PTandemStep p)) :
    (q₁ - q₂).evalAlphaBar wBar = q₁.evalAlphaBar wBar - q₂.evalAlphaBar wBar := by
  induction wBar with
  | nil => simp
  | cons a wBar ih => simp only [evalAlphaBar_cons, sub_alphaBar, ih]; ring

@[simp] theorem evalSigma1_sub {p : ℕ} (q₁ q₂ : WalkParam p) (H : List (StackLetter p)) :
    (q₁ - q₂).evalSigma1 H = q₁.evalSigma1 H - q₂.evalSigma1 H := by
  induction H with
  | nil => simp
  | cons b H ih => simp only [evalSigma1_cons, sub_sigma1, ih]; ring

@[simp] theorem evalSigma2_sub {p : ℕ} (q₁ q₂ : WalkParam p) (v : ℕ) :
    (q₁ - q₂).evalSigma2 v = q₁.evalSigma2 v - q₂.evalSigma2 v := by
  simp only [evalSigma2, sub_sigma2]; ring

@[simp] theorem evalSigma1_smul {p : ℕ} (c : ℤ) (q : WalkParam p) (H : List (StackLetter p)) :
    (c • q).evalSigma1 H = c * q.evalSigma1 H := by
  induction H with
  | nil => simp
  | cons b H ih => simp only [evalSigma1_cons, smul_sigma1, ih]; ring

end WalkParam

/-- LR state and output after `i` steps on `w`, returning `(wBar_prefix, H_i, v_i)`. -/
def lrTrace {p : ℕ} (w : List (LukasiewiczStep p)) (i : ℕ) :
    Option (List (PTandemStep p) × List (StackLetter p) × ℕ) :=
  lrRunFrom (w.take i) [] 0

theorem lrTrace_def {p : ℕ} (w : List (LukasiewiczStep p)) (i : ℕ) :
    lrTrace w i = lrRunFrom (w.take i) [] 0 := rfl

@[simp] theorem lrTrace_zero {p : ℕ} (w : List (LukasiewiczStep p)) :
    lrTrace w 0 = some ([], [], 0) := rfl

theorem lrTrace_of_ge {p : ℕ} (w : List (LukasiewiczStep p)) {i : ℕ} (hi : w.length ≤ i) :
    lrTrace w i = lrRunFrom w [] 0 := by
  simp [lrTrace, List.take_of_length_le hi]

private lemma list_take_split {α : Type*} (w : List α) {i j : ℕ} (hij : i ≤ j) :
    w.take j = w.take i ++ (w.drop i).take (j - i) := by
  have h1 := List.take_append_drop i (w.take j)
  rw [List.take_take, Nat.min_eq_left hij, List.drop_take] at h1
  exact h1.symm

/-- Prefix monotonicity of `lrRunFrom`: if the run succeeds on `w.take j`, it succeeds on
`w.take i` for all `i ≤ j`. -/
theorem lrTrace_mono {p : ℕ} (w : List (LukasiewiczStep p)) {i j : ℕ} (hij : i ≤ j)
    {wBarⱼ : List (PTandemStep p)} {Hⱼ : List (StackLetter p)} {vⱼ : ℕ}
    (h : lrTrace w j = some (wBarⱼ, Hⱼ, vⱼ)) :
    ∃ wBarᵢ Hᵢ vᵢ, lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ) ∧
      lrRunFrom ((w.drop i).take (j - i)) Hᵢ vᵢ = some (wBarⱼ.drop wBarᵢ.length, Hⱼ, vⱼ) ∧
      wBarᵢ ++ wBarⱼ.drop wBarᵢ.length = wBarⱼ := by
  unfold lrTrace at h ⊢
  rw [list_take_split w hij, lrRunFrom_append] at h
  cases hi' : lrRunFrom (w.take i) [] 0 with
  | none => rw [hi'] at h; simp at h
  | some si =>
    rcases si with ⟨wBarᵢ, Hᵢ, vᵢ⟩
    rw [hi'] at h
    simp only [Option.bind_some] at h
    cases hd : lrRunFrom ((w.drop i).take (j - i)) Hᵢ vᵢ with
    | none => rw [hd] at h; simp at h
    | some sd =>
      rcases sd with ⟨wBar_mid, H', v'⟩
      rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hwb, rfl, rfl⟩
      have hdrop : wBarⱼ.drop wBarᵢ.length = wBar_mid := by rw [← hwb]; simp
      refine ⟨wBarᵢ, Hᵢ, vᵢ, rfl, ?_, ?_⟩
      · rw [hdrop, hd]
      · rw [hdrop, hwb]

/-- RL trace at position `i` (`0 ≤ i ≤ wBar.length`) obtained by processing `wBar.drop i`
right-to-left from `(ε, 0)`: returns `(w_suffix, H_i, v_i)`. -/
def rlTrace {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) (i : ℕ) :
    List (LukasiewiczStep p) × List (StackLetter p) × ℕ :=
  rlRunTo hp (wBar.drop i) [] 0

theorem rlTrace_def {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) (i : ℕ) :
    rlTrace hp wBar i = rlRunTo hp (wBar.drop i) [] 0 := rfl

@[simp] theorem rlTrace_zero {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    rlTrace hp wBar 0 = rlRunTo hp wBar [] 0 := by simp [rlTrace]

theorem rlTrace_of_ge {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) {i : ℕ}
    (hi : wBar.length ≤ i) : rlTrace hp wBar i = ([], [], 0) := by
  simp [rlTrace, List.drop_eq_nil_of_le hi]

/-- Value $q_{\mathrm{LR}, i}^{(w)}$ of parameter `q` along the LR process after `i` steps
(`none` if an error occurs within the first `i` steps). -/
def lrParam {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p)) (i : ℕ) : Option ℤ :=
  (lrTrace w i).map fun x =>
    q.evalAlpha (w.take i) + q.evalAlphaBar x.1 + q.evalSigma1 x.2.1 + q.evalSigma2 x.2.2

theorem lrParam_def {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p)) (i : ℕ) :
    lrParam q w i = (lrTrace w i).map fun x =>
      q.evalAlpha (w.take i) + q.evalAlphaBar x.1 + q.evalSigma1 x.2.1 + q.evalSigma2 x.2.2 :=
  rfl

/-- Value $q_{\mathrm{RL}, i}^{(\bar w)}$ of parameter `q` along the RL process at index `i`. -/
def rlParam {p : ℕ} (hp : 1 ≤ p) (q : WalkParam p) (wBar : List (PTandemStep p)) (i : ℕ) : ℤ :=
  let x := rlTrace hp wBar i
  q.evalAlpha x.1 + q.evalAlphaBar (wBar.drop i) - q.evalSigma1 x.2.1 - q.evalSigma2 x.2.2

theorem rlParam_def {p : ℕ} (hp : 1 ≤ p) (q : WalkParam p) (wBar : List (PTandemStep p)) (i : ℕ) :
    rlParam hp q wBar i =
      let x := rlTrace hp wBar i
      q.evalAlpha x.1 + q.evalAlphaBar (wBar.drop i) - q.evalSigma1 x.2.1 - q.evalSigma2 x.2.2 :=
  rfl

/-- Single-step LR variation
$\Delta_{i \to j}^{(w)} q = q_{\mathrm{LR}, j}^{(w)} - q_{\mathrm{LR}, i}^{(w)}$ when defined. -/
def lrDelta {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p)) (i j : ℕ) : Option ℤ :=
  match lrParam q w j, lrParam q w i with
  | some qj, some qi => some (qj - qi)
  | _, _ => none

theorem lrDelta_def {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p)) (i j : ℕ) :
    lrDelta q w i j =
      match lrParam q w j, lrParam q w i with
      | some qj, some qi => some (qj - qi)
      | _, _ => none :=
  rfl

/-- RL variation
$\Delta_{i \leftarrow j}^{(\bar w)} q = q_{\mathrm{RL}, i}^{(\bar w)}
- q_{\mathrm{RL}, j}^{(\bar w)}$. -/
def rlDelta {p : ℕ} (hp : 1 ≤ p) (q : WalkParam p) (wBar : List (PTandemStep p)) (i j : ℕ) : ℤ :=
  rlParam hp q wBar i - rlParam hp q wBar j

/-- Transition instance $\tau = (\mu, H_L, v_L, H_R, v_R, \bar a)$ representing a valid
transition box from `(T1)` to `(T7)`. -/
@[ext]
structure TransitionInstance (p : ℕ) : Type where
  /-- Input Łukasiewicz step $\mu \in \Sigma_p$. -/
  mu : LukasiewiczStep p
  /-- Stack before transition $H_L \in A_p^\ast$. -/
  hL : List (StackLetter p)
  /-- Counter before transition $v_L \in \mathbb{N}$. -/
  vL : ℕ
  /-- Stack after transition $H_R \in A_p^\ast$. -/
  hR : List (StackLetter p)
  /-- Counter after transition $v_R \in \mathbb{N}$. -/
  vR : ℕ
  /-- Output tandem step $\bar a \in S_p$. -/
  aBar : PTandemStep p
  /-- Witness that `(μ, H_L, v_L) ↦ (H_R, v_R, aBar)` is a valid LR step. -/
  step_eq : lrStep mu hL vL = some (hR, vR, aBar)

namespace TransitionInstance

/-- Transition tag `(T1)`–`(T7)` of a valid `TransitionInstance`. -/
def tag {p : ℕ} (tau : TransitionInstance p) : TransitionTag :=
  lrStepTag tau.mu tau.hL tau.vL

theorem tag_def {p : ℕ} (tau : TransitionInstance p) :
    tau.tag = lrStepTag tau.mu tau.hL tau.vL :=
  rfl

/-- Variation $\Delta_\tau q$ of parameter `q` across transition instance `tau` (line 1922). -/
def delta {p : ℕ} (q : WalkParam p) (tau : TransitionInstance p) : ℤ :=
  q.alpha tau.mu + q.alphaBar tau.aBar + q.evalSigma1 tau.hR - q.evalSigma1 tau.hL +
    ((tau.vR : ℤ) - (tau.vL : ℤ)) * q.sigma2

theorem delta_def {p : ℕ} (q : WalkParam p) (tau : TransitionInstance p) :
    tau.delta q = q.alpha tau.mu + q.alphaBar tau.aBar + q.evalSigma1 tau.hR -
      q.evalSigma1 tau.hL + ((tau.vR : ℤ) - (tau.vL : ℤ)) * q.sigma2 := rfl

theorem delta_add {p : ℕ} (q₁ q₂ : WalkParam p) (tau : TransitionInstance p) :
    tau.delta (q₁ + q₂) = tau.delta q₁ + tau.delta q₂ := by
  simp only [delta, WalkParam.add_alpha, WalkParam.add_alphaBar, WalkParam.evalSigma1_add,
    WalkParam.add_sigma2]
  ring

theorem delta_sub {p : ℕ} (q₁ q₂ : WalkParam p) (tau : TransitionInstance p) :
    tau.delta (q₁ - q₂) = tau.delta q₁ - tau.delta q₂ := by
  simp only [delta, WalkParam.sub_alpha, WalkParam.sub_alphaBar, WalkParam.evalSigma1_sub,
    WalkParam.sub_sigma2]
  ring

theorem delta_smul {p : ℕ} (c : ℤ) (q : WalkParam p) (tau : TransitionInstance p) :
    tau.delta (c • q) = c * tau.delta q := by
  simp only [delta, WalkParam.smul_alpha, WalkParam.smul_alphaBar, WalkParam.evalSigma1_smul,
    WalkParam.smul_sigma2]
  ring

end TransitionInstance

/-! ### Step-by-step LR and RL transition decompositions -/

theorem lrTrace_step {p : ℕ} (w : List (LukasiewiczStep p)) {i : ℕ} (hi : i < w.length)
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    (htr : lrTrace w (i + 1) = some (wBarᵢ, Hᵢ, vᵢ)) :
    ∃ wBar₀ H₀ v₀ aBar,
      lrTrace w i = some (wBar₀, H₀, v₀) ∧
      lrStep w[i] H₀ v₀ = some (Hᵢ, vᵢ, aBar) ∧
      wBarᵢ = wBar₀ ++ [aBar] := by
  have hmono := lrTrace_mono w (Nat.le_succ i) htr
  rcases hmono with ⟨wBar₀, H₀, v₀, h0, hstep, hcat⟩
  have htake : (w.drop i).take 1 = [w[i]] := by
    rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero]
  rw [show i + 1 - i = 1 by omega, htake, lrRunFrom_cons] at hstep
  cases hlr : lrStep w[i] H₀ v₀ with
  | none => rw [hlr] at hstep; simp at hstep
  | some s1 =>
    rcases s1 with ⟨H₁, v₁, aBar⟩
    rw [hlr] at hstep
    simp only [Option.bind_some, lrRunFrom_nil, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hstep
    rcases hstep with ⟨hdrop, rfl, rfl⟩
    refine ⟨wBar₀, H₀, v₀, aBar, h0, hlr, ?_⟩
    rw [← hcat, ← hdrop]

theorem rlTrace_step {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) {i : ℕ}
    (hi : i < wBar.length) :
    let r₁ := rlTrace hp wBar (i + 1)
    let r₀ := rlTrace hp wBar i
    let step := rlStep hp r₁.2.1 r₁.2.2 wBar[i]
    r₀ = (step.1 :: r₁.1, step.2.1, step.2.2) ∧
      lrStep step.1 step.2.1 step.2.2 = some (r₁.2.1, r₁.2.2, wBar[i]) := by
  have hdrop : wBar.drop i = wBar[i] :: wBar.drop (i + 1) := List.drop_eq_getElem_cons hi
  refine ⟨?_, ?_⟩
  · simp only [rlTrace, hdrop, rlRunTo_cons]
  · exact lrStep_rlStep hp _ _ _

theorem lrDelta_succ_eq_transDelta {p : ℕ} (q : WalkParam p) (w : List (LukasiewiczStep p))
    {i : ℕ} (hi : i < w.length)
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    (htr : lrTrace w (i + 1) = some (wBarᵢ, Hᵢ, vᵢ)) :
    ∃ tau : TransitionInstance p, ∃ qi qj,
      lrParam q w i = some qi ∧ lrParam q w (i + 1) = some qj ∧
      qj - qi = tau.delta q ∧ tau.mu = w[i] := by
  obtain ⟨wBar₀, H₀, v₀, aBar, h0, hstep, hcat⟩ := lrTrace_step w hi htr
  let tau : TransitionInstance p := ⟨w[i], H₀, v₀, Hᵢ, vᵢ, aBar, hstep⟩
  refine ⟨tau,
    q.evalAlpha (w.take i) + q.evalAlphaBar wBar₀ + q.evalSigma1 H₀ + q.evalSigma2 v₀,
    q.evalAlpha (w.take (i + 1)) + q.evalAlphaBar wBarᵢ + q.evalSigma1 Hᵢ + q.evalSigma2 vᵢ,
    ?_, ?_, ?_, rfl⟩
  · simp [lrParam, h0]
  · simp [lrParam, htr]
  · have hwt : w.take (i + 1) = w.take i ++ [w[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
    rw [hwt, hcat, WalkParam.evalAlpha_append, WalkParam.evalAlphaBar_append]
    simp only [WalkParam.evalAlpha_cons, WalkParam.evalAlpha_nil, add_zero,
      WalkParam.evalAlphaBar_cons, WalkParam.evalAlphaBar_nil,
      WalkParam.evalSigma2, TransitionInstance.delta, tau]
    ring

theorem rlDelta_succ_eq_transDelta {p : ℕ} (hp : 1 ≤ p) (q : WalkParam p)
    (wBar : List (PTandemStep p)) {i : ℕ} (hi : i < wBar.length) :
    let r₁ := rlTrace hp wBar (i + 1)
    let step := rlStep hp r₁.2.1 r₁.2.2 wBar[i]
    let tau : TransitionInstance p :=
      ⟨step.1, step.2.1, step.2.2, r₁.2.1, r₁.2.2, wBar[i], (rlTrace_step hp wBar hi).2⟩
    rlDelta hp q wBar i (i + 1) = tau.delta q := by
  dsimp only
  have heq := (rlTrace_step hp wBar hi).1
  have hdrop : wBar.drop i = wBar[i] :: wBar.drop (i + 1) := List.drop_eq_getElem_cons hi
  have h01 : (rlTrace hp wBar i).1 =
      (rlStep hp (rlTrace hp wBar (i + 1)).2.1 (rlTrace hp wBar (i + 1)).2.2 wBar[i]).1 ::
        (rlTrace hp wBar (i + 1)).1 := congrArg Prod.fst heq
  have h021 : (rlTrace hp wBar i).2.1 =
      (rlStep hp (rlTrace hp wBar (i + 1)).2.1 (rlTrace hp wBar (i + 1)).2.2 wBar[i]).2.1 :=
    congrArg (fun x => x.2.1) heq
  have h022 : (rlTrace hp wBar i).2.2 =
      (rlStep hp (rlTrace hp wBar (i + 1)).2.1 (rlTrace hp wBar (i + 1)).2.2 wBar[i]).2.2 :=
    congrArg (fun x => x.2.2) heq
  simp only [rlDelta, rlParam]
  rw [h01, h021, h022]
  rw (occs := .pos [1]) [hdrop]
  simp only [WalkParam.evalAlpha_cons, WalkParam.evalAlphaBar_cons, WalkParam.evalSigma2,
    TransitionInstance.delta]
  ring

/-! ### Section 3.3: Concrete Stack Morphisms and the 11 Parameters -/

/-- Length $|H|$ of stack $H \in A_p^\ast$. -/
def lenH {p : ℕ} (H : List (StackLetter p)) : ℕ := H.length

/-- Weight $\mathrm{wt}_\ell(H) = \sum_{a_{\ell,m} \in H} (\ell + 1)$. -/
def wtL {p : ℕ} : List (StackLetter p) → ℕ
  | [] => 0
  | a :: H => (a.l + 1) + wtL H

/-- Weight $\mathrm{wt}_m(H) = \sum_{a_{\ell,m} \in H} (m + 1)$. -/
def wtM {p : ℕ} : List (StackLetter p) → ℕ
  | [] => 0
  | a :: H => (a.m + 1) + wtM H

@[simp, grind =] theorem lenH_nil {p : ℕ} : lenH ([] : List (StackLetter p)) = 0 := rfl
@[simp, grind =] theorem lenH_cons {p : ℕ} (a : StackLetter p) (H : List (StackLetter p)) :
    lenH (a :: H) = 1 + lenH H := by simp [lenH]; omega
@[simp, grind =] theorem wtL_nil {p : ℕ} : wtL ([] : List (StackLetter p)) = 0 := rfl
@[simp, grind =] theorem wtL_cons {p : ℕ} (a : StackLetter p) (H : List (StackLetter p)) :
    wtL (a :: H) = (a.l + 1) + wtL H := rfl
@[simp, grind =] theorem wtM_nil {p : ℕ} : wtM ([] : List (StackLetter p)) = 0 := rfl
@[simp, grind =] theorem wtM_cons {p : ℕ} (a : StackLetter p) (H : List (StackLetter p)) :
    wtM (a :: H) = (a.m + 1) + wtM H := rfl

/-- **Proposition 4 (lines 1962–1965)**:
For any stack $H \in A_p^\ast$, the conditions $|H| = 0$, $\mathrm{wt}_\ell(H) = 0$,
$\mathrm{wt}_m(H) = 0$, and $H = \epsilon$ are pairwise equivalent. -/
theorem prop_ways_to_be_empty {p : ℕ} (H : List (StackLetter p)) :
    (lenH H = 0 ↔ H = []) ∧ (wtL H = 0 ↔ H = []) ∧ (wtM H = 0 ↔ H = []) := by
  cases H with
  | nil => simp
  | cons a H => refine ⟨?_, ?_, ?_⟩ <;> simp [lenH]

/-- Parameter $\lambda$: stack length $|H|$. -/
def paramLambda (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar _ := 0; sigma1 _ := 1; sigma2 := 0

/-- Parameter $\zeta$: $\ell$-weight $\mathrm{wt}_\ell(H)$. -/
def paramZeta (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar _ := 0; sigma1 a := (a.l : ℤ) + 1; sigma2 := 0

/-- Parameter $\xi$: $m$-weight $\mathrm{wt}_m(H)$. -/
def paramXi (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar _ := 0; sigma1 a := (a.m : ℤ) + 1; sigma2 := 0

/-- Parameter $v$: counter value $v$. -/
def paramV (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar _ := 0; sigma1 _ := 0; sigma2 := 1

/-- Parameter $z$: $y$-coordinate of the Łukasiewicz walk $\sum \mu$. -/
def paramZ (p : ℕ) : WalkParam p where
  alpha μ := μ.1; alphaBar _ := 0; sigma1 _ := 0; sigma2 := 0

/-- Parameter $\bar x$: $x$-coordinate of the $p$-tandem walk $\sum \bar a_1$. -/
def paramXBar (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar a := a.toVec.1; sigma1 _ := 0; sigma2 := 0

/-- Parameter $\bar y$: $y$-coordinate of the $p$-tandem walk $\sum \bar a_2$. -/
def paramYBar (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar a := a.toVec.2; sigma1 _ := 0; sigma2 := 0

/-- Parameter $\bar k = \bar y - \bar x$: distance from the main diagonal on $S_p^\ast$. -/
def paramKBar (p : ℕ) : WalkParam p where
  alpha _ := 0; alphaBar a := a.toVec.2 - a.toVec.1; sigma1 _ := 0; sigma2 := 0

/-- Parameter $k$ on $\Sigma_p^\ast$: $p$ on $\mu \ge 0$ and $-2$ on $\mu = -1$. -/
def paramK (p : ℕ) : WalkParam p where
  alpha μ := if 0 ≤ μ.1 then (p : ℤ) else -2; alphaBar _ := 0; sigma1 _ := 0; sigma2 := 0

/-- Parameter $\bar r = \bar x - \xi$: excess of $\bar x$ over $\mathrm{wt}_m(H)$. -/
def paramRBar (p : ℕ) : WalkParam p := paramXBar p - paramXi p

/-- Parameter $\bar s = \bar y - v$: excess of $\bar y$ over $v$. -/
def paramSBar (p : ℕ) : WalkParam p := paramYBar p - paramV p

private lemma evalAlpha_const_zero {p : ℕ} (q : WalkParam p) (hq : ∀ μ, q.alpha μ = 0)
    (w : List (LukasiewiczStep p)) : q.evalAlpha w = 0 := by
  induction w with
  | nil => rfl
  | cons μ w ih => simp [hq μ, ih]

private lemma evalAlphaBar_const_zero {p : ℕ} (q : WalkParam p) (hq : ∀ a, q.alphaBar a = 0)
    (wBar : List (PTandemStep p)) : q.evalAlphaBar wBar = 0 := by
  induction wBar with
  | nil => rfl
  | cons a wBar ih => simp [hq a, ih]

private lemma evalSigma1_const_zero {p : ℕ} (q : WalkParam p) (hq : ∀ a, q.sigma1 a = 0)
    (H : List (StackLetter p)) : q.evalSigma1 H = 0 := by
  induction H with
  | nil => rfl
  | cons a H ih => simp [hq a, ih]

@[simp] theorem evalSigma1_paramLambda {p : ℕ} (H : List (StackLetter p)) :
    (paramLambda p).evalSigma1 H = (lenH H : ℤ) := by
  induction H with
  | nil => rfl
  | cons _ H ih =>
    simp only [WalkParam.evalSigma1_cons, lenH_cons, Nat.cast_add, Nat.cast_one, ih]
    rfl

@[simp] theorem evalSigma1_paramZeta {p : ℕ} (H : List (StackLetter p)) :
    (paramZeta p).evalSigma1 H = (wtL H : ℤ) := by
  induction H with
  | nil => rfl
  | cons a H ih =>
    simp only [WalkParam.evalSigma1_cons, wtL_cons, Nat.cast_add, Nat.cast_one, ih]
    rfl

@[simp] theorem evalSigma1_paramXi {p : ℕ} (H : List (StackLetter p)) :
    (paramXi p).evalSigma1 H = (wtM H : ℤ) := by
  induction H with
  | nil => rfl
  | cons a H ih =>
    simp only [WalkParam.evalSigma1_cons, wtM_cons, Nat.cast_add, Nat.cast_one, ih]
    rfl

@[simp] theorem evalSigma1_paramV {p : ℕ} (H : List (StackLetter p)) :
    (paramV p).evalSigma1 H = 0 := evalSigma1_const_zero _ (fun _ => rfl) H
@[simp] theorem evalSigma1_paramZ {p : ℕ} (H : List (StackLetter p)) :
    (paramZ p).evalSigma1 H = 0 := evalSigma1_const_zero _ (fun _ => rfl) H
@[simp] theorem evalSigma1_paramXBar {p : ℕ} (H : List (StackLetter p)) :
    (paramXBar p).evalSigma1 H = 0 := evalSigma1_const_zero _ (fun _ => rfl) H
@[simp] theorem evalSigma1_paramYBar {p : ℕ} (H : List (StackLetter p)) :
    (paramYBar p).evalSigma1 H = 0 := evalSigma1_const_zero _ (fun _ => rfl) H
@[simp] theorem evalSigma1_paramK {p : ℕ} (H : List (StackLetter p)) :
    (paramK p).evalSigma1 H = 0 := evalSigma1_const_zero _ (fun _ => rfl) H
@[simp] theorem evalSigma1_paramKBar {p : ℕ} (H : List (StackLetter p)) :
    (paramKBar p).evalSigma1 H = 0 := evalSigma1_const_zero _ (fun _ => rfl) H

@[simp] theorem evalSigma1_paramRBar {p : ℕ} (H : List (StackLetter p)) :
    (paramRBar p).evalSigma1 H = -(wtM H : ℤ) := by
  simp only [paramRBar, WalkParam.evalSigma1_sub, evalSigma1_paramXBar, evalSigma1_paramXi]; ring

@[simp] theorem evalSigma1_paramSBar {p : ℕ} (H : List (StackLetter p)) :
    (paramSBar p).evalSigma1 H = 0 := by
  simp only [paramSBar, WalkParam.evalSigma1_sub, evalSigma1_paramYBar, evalSigma1_paramV]; ring

theorem paramKBar_eq_sub (p : ℕ) : paramKBar p = paramYBar p - paramXBar p := by
  ext <;> simp [paramKBar, paramYBar, paramXBar]

@[simp] theorem delta_paramXBar {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramXBar p) = tau.aBar.toVec.1 := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramXBar, evalSigma1_paramXBar]
  change 0 + tau.aBar.toVec.1 + 0 - 0 + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramYBar {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramYBar p) = tau.aBar.toVec.2 := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramYBar, evalSigma1_paramYBar]
  change 0 + tau.aBar.toVec.2 + 0 - 0 + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramZ {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramZ p) = tau.mu.1 := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramZ, evalSigma1_paramZ]
  change tau.mu.1 + 0 + 0 - 0 + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramV {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramV p) = (tau.vR : ℤ) - (tau.vL : ℤ) := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramV, evalSigma1_paramV]
  change 0 + 0 + 0 - 0 + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 1 = _; ring

@[simp] theorem delta_paramLambda {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramLambda p) = (lenH tau.hR : ℤ) - (lenH tau.hL : ℤ) := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramLambda, evalSigma1_paramLambda]
  change 0 + 0 + (lenH tau.hR : ℤ) - (lenH tau.hL : ℤ) + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _
  ring

@[simp] theorem delta_paramZeta {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramZeta p) = (wtL tau.hR : ℤ) - (wtL tau.hL : ℤ) := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramZeta, evalSigma1_paramZeta]
  change 0 + 0 + (wtL tau.hR : ℤ) - (wtL tau.hL : ℤ) + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramXi {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramXi p) = (wtM tau.hR : ℤ) - (wtM tau.hL : ℤ) := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramXi, evalSigma1_paramXi]
  change 0 + 0 + (wtM tau.hR : ℤ) - (wtM tau.hL : ℤ) + ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramK {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramK p) = if 0 ≤ tau.mu.1 then (p : ℤ) else -2 := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramK, evalSigma1_paramK]
  change (if 0 ≤ tau.mu.1 then (p : ℤ) else -2) + 0 + 0 - 0 +
    ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramKBar {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramKBar p) = tau.aBar.toVec.2 - tau.aBar.toVec.1 := by
  unfold TransitionInstance.delta; rw [evalSigma1_paramKBar, evalSigma1_paramKBar]
  change 0 + (tau.aBar.toVec.2 - tau.aBar.toVec.1) + 0 - 0 +
    ((tau.vR : ℤ) - (tau.vL : ℤ)) * 0 = _; ring

@[simp] theorem delta_paramRBar {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramRBar p) = tau.aBar.toVec.1 - ((wtM tau.hR : ℤ) - (wtM tau.hL : ℤ)) := by
  rw [paramRBar, TransitionInstance.delta_sub, delta_paramXBar, delta_paramXi]

@[simp] theorem delta_paramSBar {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramSBar p) = tau.aBar.toVec.2 - ((tau.vR : ℤ) - (tau.vL : ℤ)) := by
  rw [paramSBar, TransitionInstance.delta_sub, delta_paramYBar, delta_paramV]

private lemma tuple11_eq {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁
    b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ b₁₁ : ℤ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) (h₅ : a₅ = b₅)
    (h₆ : a₆ = b₆) (h₇ : a₇ = b₇) (h₈ : a₈ = b₈) (h₉ : a₉ = b₉) (h₁₀ : a₁₀ = b₁₀)
    (h₁₁ : a₁₁ = b₁₁) :
    (a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, a₁₁) =
      (b₁, b₂, b₃, b₄, b₅, b₆, b₇, b₈, b₉, b₁₀, b₁₁) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁; rfl

/-- **Figure 12 (lines 2059–2091)**:
Exact values of all 11 parameter variations $(\Delta_\tau \bar x, \Delta_\tau \bar y, \Delta_\tau z,
\Delta_\tau v, \Delta_\tau \lambda, \Delta_\tau \zeta, \Delta_\tau \xi, \Delta_\tau k,
\Delta_\tau \bar k, \Delta_\tau \bar r, \Delta_\tau \bar s)$ and transition hypotheses for every
valid transition instance `tau` (`(T1)`–`(T7)`). -/
theorem fig_variations_gen_p {p : ℕ} (tau : TransitionInstance p) :
    let d : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
      (tau.delta (paramXBar p), tau.delta (paramYBar p), tau.delta (paramZ p),
       tau.delta (paramV p), tau.delta (paramLambda p), tau.delta (paramZeta p),
       tau.delta (paramXi p), tau.delta (paramK p), tau.delta (paramKBar p),
       tau.delta (paramRBar p), tau.delta (paramSBar p))
    tau.tag ≠ .t8 ∧
    (tau.tag = .t1 → d = ((0 : ℤ), (p : ℤ), (p : ℤ), (p : ℤ), 0, 0, 0, (p : ℤ), (p : ℤ), 0, 0)) ∧
    (tau.tag = .t2 → 0 ≤ tau.mu.1 ∧ tau.mu.1 ≤ (p : ℤ) - 1 ∧
      d = ((0 : ℤ), (p : ℤ), tau.mu.1, tau.mu.1, 0, 0, 0, (p : ℤ), (p : ℤ), 0,
        (p : ℤ) - tau.mu.1)) ∧
    (tau.tag = .t3 → ∃ a H', tau.hL = a :: H' ∧ (p : ℤ) - a.m - 1 ≥ a.l ∧
      d = (-(a.m : ℤ) - 1, (p : ℤ) - a.m - 1, -1, (a.l : ℤ), -1, -(a.l : ℤ) - 1,
        -(a.m : ℤ) - 1, -2, (p : ℤ), 0, (p : ℤ) - a.m - 1 - a.l)) ∧
    (tau.tag = .t4 → ∃ a H', tau.hL = a :: H' ∧ (p : ℤ) - a.m - 1 = a.l ∧
      d = (-(a.m : ℤ) - 1, (p : ℤ) - a.m - 1, -1, (a.l : ℤ), -1, -(a.l : ℤ) - 1,
        -(a.m : ℤ) - 1, -2, (p : ℤ), 0, 0)) ∧
    (tau.tag = .t5 → 0 ≤ tau.mu.1 ∧ tau.mu.1 ≤ (p : ℤ) - 1 ∧
      d = ((1 : ℤ), -1, tau.mu.1, -1, 1, tau.mu.1 + 1, 1, (p : ℤ), -2, 0, 0)) ∧
    (tau.tag = .t6 → ∃ a H', tau.hL = a :: H' ∧ (p : ℤ) - a.m - 2 ≥ a.l ∧
      d = ((1 : ℤ), -1, -1, -1, 0, 0, 1, -2, -2, 0, 0)) ∧
    (tau.tag = .t7 → d = ((1 : ℤ), -1, -1, -1, 0, 0, 0, -2, -2, 1, 0)) := by
  dsimp only
  simp only [delta_paramXBar, delta_paramYBar, delta_paramZ, delta_paramV, delta_paramLambda,
    delta_paramZeta, delta_paramXi, delta_paramK, delta_paramKBar, delta_paramRBar, delta_paramSBar]
  rcases tau with ⟨μ, H_L, v_L, H_R, v_R, aBar, hstep⟩
  dsimp only [TransitionInstance.tag]
  rcases lrStep_eq_some_cases hstep with
      ⟨htag, hμ, rfl, rfl, rfl⟩ | ⟨htag, _, hnonneg, hv, rfl, rfl, rfl⟩ |
      ⟨htag, hμ, hv, b, H₀, rfl, rfl, rfl, rfl⟩ | ⟨htag, hμ, hv, b, H₀, rfl, hsum, rfl, rfl, rfl⟩ |
      ⟨htag, _, hnonneg, hv, hlt, rfl, rfl, rfl⟩ |
      ⟨htag, hμ, hv, b, H₀, hlt, rfl, hsum, rfl, rfl, rfl⟩ | ⟨htag, hμ, hv, rfl, rfl, rfl, rfl⟩
  · have hge : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    simp only [htag, hμ, hge, ↓reduceIte, PTandemStep.toVec_up, Nat.cast_zero, neg_zero, sub_zero,
      reduceCtorEq, IsEmpty.forall_iff, forall_true_left, ne_eq, not_false_eq_true, true_and,
      and_true]
    apply tuple11_eq <;> omega
  · have hle : μ.1 ≤ (p : ℤ) - 1 := by have := μ.2.2; omega
    have hkp : (if 0 ≤ μ.1 then (p : ℤ) else -2) = p := by
      simp only [hnonneg, ↓reduceIte]
    simp only [htag, hkp, PTandemStep.toVec_up, Nat.cast_zero, neg_zero, sub_zero,
      reduceCtorEq, IsEmpty.forall_iff, forall_true_left, ne_eq, not_false_eq_true, true_and,
      and_true]
    refine ⟨hnonneg, hle, ?_⟩
    apply tuple11_eq <;> omega
  · have hn0 : ¬ (0 : ℤ) ≤ -1 := by omega
    have ha := b.sum_lt
    simp only [htag, hμ, hn0, ↓reduceIte, PTandemStep.toVec_up, wtM_cons, wtL_cons, lenH_cons,
      Nat.cast_add, Nat.cast_one, reduceCtorEq, IsEmpty.forall_iff, forall_true_left, ne_eq,
      not_false_eq_true, true_and, and_true]
    refine ⟨b, H_R, rfl, by omega, ?_⟩
    apply tuple11_eq <;> omega
  · have hn0 : ¬ (0 : ℤ) ≤ -1 := by omega
    have ha := b.sum_lt
    simp only [htag, hμ, hn0, ↓reduceIte, PTandemStep.toVec_up, wtM_cons, wtL_cons, lenH_cons,
      Nat.cast_add, Nat.cast_one, reduceCtorEq, IsEmpty.forall_iff, forall_true_left, ne_eq,
      not_false_eq_true, true_and, and_true]
    refine ⟨b, H_R, rfl, by omega, ?_⟩
    apply tuple11_eq <;> omega
  · have hle : μ.1 ≤ (p : ℤ) - 1 := by have := μ.2.2; omega
    have hkp : (if 0 ≤ μ.1 then (p : ℤ) else -2) = p := by
      simp only [hnonneg, ↓reduceIte]
    simp only [htag, hkp, PTandemStep.toVec_southEast, wtM_cons, wtL_cons,
      lenH_cons, Nat.cast_add, Nat.cast_one, reduceCtorEq, IsEmpty.forall_iff, forall_true_left,
      ne_eq, not_false_eq_true, true_and, and_true]
    refine ⟨hnonneg, hle, ?_⟩
    apply tuple11_eq <;> omega
  · have hn0 : ¬ (0 : ℤ) ≤ -1 := by omega
    have ha := b.sum_lt
    simp only [htag, hμ, hn0, ↓reduceIte, PTandemStep.toVec_southEast, wtM_cons, wtL_cons,
      lenH_cons, Nat.cast_add, Nat.cast_one, reduceCtorEq, IsEmpty.forall_iff, forall_true_left,
      ne_eq, not_false_eq_true, true_and, and_true]
    refine ⟨b, H₀, rfl, by omega, ?_⟩
    apply tuple11_eq <;> omega
  · have hn0 : ¬ (0 : ℤ) ≤ -1 := by omega
    simp only [htag, hμ, hn0, ↓reduceIte, PTandemStep.toVec_southEast, wtM_nil, wtL_nil, lenH_nil,
      reduceCtorEq, IsEmpty.forall_iff, forall_true_left, ne_eq, not_false_eq_true, true_and]
    apply tuple11_eq <;> omega

/-- **Proposition 5 (lines 2093–2119)**:
1. $\Delta_\tau \bar x \ge \Delta_\tau \xi$, with strictness iff `tau.tag = .t7`
   (implying $H_L = H_R = \epsilon$ and $\Delta_\tau \bar r = 1$);
2. $\Delta_\tau \bar y \ge \Delta_\tau v$, with strictness iff
   (`tau.tag = .t2` or (`tau.tag = .t3` with $p - m - 1 > \ell$)), implying $v_L = 0$;
3. $\Delta_\tau z = \Delta_\tau \zeta + \Delta_\tau v$;
4. $\Delta_\tau k - \Delta_\tau \bar k = (p + 2) \Delta_\tau \lambda$;
5. $\Delta_\tau \bar x = \Delta_\tau \bar r + \Delta_\tau \xi$ and
   $\Delta_\tau \bar y = \Delta_\tau \bar s + \Delta_\tau v$, with $\Delta_\tau \bar r \ge 0$ and
   $\Delta_\tau \bar s \ge 0$. -/
theorem prop_inequalities {p : ℕ} (tau : TransitionInstance p) :
    tau.delta (paramXBar p) ≥ tau.delta (paramXi p) ∧
    tau.delta (paramYBar p) ≥ tau.delta (paramV p) ∧
    tau.delta (paramZ p) = tau.delta (paramZeta p) + tau.delta (paramV p) ∧
    tau.delta (paramK p) - tau.delta (paramKBar p) = (p + 2 : ℤ) * tau.delta (paramLambda p) ∧
    tau.delta (paramXBar p) = tau.delta (paramRBar p) + tau.delta (paramXi p) ∧
    tau.delta (paramYBar p) = tau.delta (paramSBar p) + tau.delta (paramV p) ∧
    0 ≤ tau.delta (paramRBar p) ∧
    0 ≤ tau.delta (paramSBar p) ∧
    (tau.delta (paramXBar p) > tau.delta (paramXi p) ↔ tau.tag = .t7) ∧
    (tau.delta (paramXBar p) > tau.delta (paramXi p) →
      tau.hL = [] ∧ tau.hR = [] ∧ tau.delta (paramRBar p) = 1) ∧
    (tau.delta (paramYBar p) > tau.delta (paramV p) ↔
      tau.tag = .t2 ∨ ∃ a H', tau.tag = .t3 ∧ tau.hL = a :: H' ∧ a.l + a.m < p - 1) ∧
    (tau.delta (paramYBar p) > tau.delta (paramV p) → tau.vL = 0) := by
  have hstate : (tau.tag = .t2 → tau.vL = 0) ∧ (tau.tag = .t3 → tau.vL = 0) ∧
      (tau.tag = .t7 → tau.hL = [] ∧ tau.hR = []) := by
    rcases tau with ⟨μ, H_L, v_L, H_R, v_R, aBar, hstep⟩
    dsimp only [TransitionInstance.tag]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · rcases lrStep_eq_some_cases hstep with ⟨ht, _⟩ | ⟨ht, _, _, hv, _⟩ | ⟨ht, _, hv, _⟩ |
        ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _, _, rfl, rfl, _⟩ <;>
      · rw [ht] at h; first | exact hv | exact ⟨rfl, rfl⟩ | cases h
  have hfig := fig_variations_gen_p tau
  cases htag : tau.tag
  · have hd := hfig.2.1 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
      ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, _, h, _, _⟩ <;> cases h⟩,
      fun h => by omega⟩
  · obtain ⟨hq0, hqp, hd⟩ := hfig.2.2.1 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
      ⟨fun _ => Or.inl rfl, fun _ => by omega⟩, fun _ => hstate.1 htag⟩
  · obtain ⟨a, H', hL, hle, hd⟩ := hfig.2.2.2.1 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have ha := a.sum_lt
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
      ⟨fun h => Or.inr ⟨a, H', rfl, hL, by omega⟩, fun h => ?_⟩, fun _ => hstate.2.1 htag⟩
    rcases h with h | ⟨a', _, _, heq, hlt⟩
    · exact absurd h (by decide)
    · rw [hL] at heq; injection heq with haeq _; subst haeq; omega
  · obtain ⟨a, H', hL, heq, hd⟩ := hfig.2.2.2.2.1 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
      ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, _, h, _, _⟩ <;> cases h⟩,
      fun h => by omega⟩
  · obtain ⟨hq0, hqp, hd⟩ := hfig.2.2.2.2.2.1 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
      ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, _, h, _, _⟩ <;> cases h⟩,
      fun h => by omega⟩
  · obtain ⟨a, H', hL, hle, hd⟩ := hfig.2.2.2.2.2.2.1 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun h => by omega, fun h => by cases h⟩, fun h => by omega,
      ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, _, h, _, _⟩ <;> cases h⟩,
      fun h => by omega⟩
  · have hd := hfig.2.2.2.2.2.2.2 htag; simp only [Prod.mk.injEq] at hd
    rcases hd with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hh := hstate.2.2 htag
    refine ⟨by omega, by omega, by omega, by rw [h8, h9, h5]; ring, by omega, by omega,
      by omega, by omega, ⟨fun _ => rfl, fun _ => by omega⟩,
      fun _ => ⟨hh.1, hh.2, h10⟩,
      ⟨fun h => by omega, fun h => by rcases h with h | ⟨_, _, h, _, _⟩ <;> cases h⟩,
      fun h => by omega⟩
  · exact absurd htag hfig.1

/-! ### Prefix and Suffix Sum Invariants for LR and RL Runs -/

private lemma wordDisp_fst_eq_evalAlphaBar {p : ℕ} (wBar : List (PTandemStep p)) :
    (wordDisp PTandemStep.toVec wBar).1 = (paramXBar p).evalAlphaBar wBar := by
  induction wBar with
  | nil => simp
  | cons a wBar ih => simp only [wordDisp_cons, WalkParam.evalAlphaBar_cons, paramXBar, ih]

private lemma wordDisp_snd_eq_evalAlphaBar {p : ℕ} (wBar : List (PTandemStep p)) :
    (wordDisp PTandemStep.toVec wBar).2 = (paramYBar p).evalAlphaBar wBar := by
  induction wBar with
  | nil => simp
  | cons a wBar ih => simp only [wordDisp_cons, WalkParam.evalAlphaBar_cons, paramYBar, ih]

private lemma wordHeight_eq_evalAlpha {p : ℕ} (w : List (LukasiewiczStep p)) :
    wordHeight LukasiewiczStep.toInt w = (paramZ p).evalAlpha w := by
  induction w with
  | nil => simp
  | cons μ w ih => simp only [wordHeight_cons, WalkParam.evalAlpha_cons, paramZ, ih]; rfl

/-- Telescoping LR invariants across `k ≤ w.length` steps when `lrTrace w k = some (wBar, H, v)`.
-/
theorem lrTrace_invariants {p : ℕ} (w : List (LukasiewiczStep p)) :
    ∀ k ≤ w.length, ∀ {wBar : List (PTandemStep p)} {H : List (StackLetter p)} {v : ℕ},
      lrTrace w k = some (wBar, H, v) →
      (wordDisp PTandemStep.toVec wBar).1 ≥ (wtM H : ℤ) ∧
      (wordDisp PTandemStep.toVec wBar).2 ≥ (v : ℤ) ∧
      wordHeight LukasiewiczStep.toInt (w.take k) = (wtL H : ℤ) + (v : ℤ) ∧
      (paramK p).evalAlpha (w.take k) - (paramKBar p).evalAlphaBar wBar =
        ((p : ℤ) + 2) * (lenH H : ℤ) := by
  intro k hk
  induction k with
  | zero =>
    intro wBar H v htr
    simp only [lrTrace_zero, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl, rfl⟩
    simp
  | succ k ih =>
    intro wBar H v htr
    have hk' : k < w.length := hk
    obtain ⟨wBar₀, H₀, v₀, aBar, h0, hstep, hcat⟩ := lrTrace_step w hk' htr
    obtain ⟨hx0, hy0, hz0, hk0⟩ := ih hk'.le h0
    let tau : TransitionInstance p := ⟨w[k], H₀, v₀, H, v, aBar, hstep⟩
    have hineq := prop_inequalities tau
    simp only [delta_paramXBar, delta_paramXi, delta_paramYBar, delta_paramV, delta_paramZ,
      delta_paramZeta, delta_paramK, delta_paramKBar, delta_paramLambda] at hineq
    have hwt : w.take (k + 1) = w.take k ++ [w[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    rw [hcat, hwt, wordDisp_append, wordHeight_append, WalkParam.evalAlpha_append,
      WalkParam.evalAlphaBar_append]
    simp only [wordDisp_cons, wordDisp_nil, add_zero, wordHeight_cons, wordHeight_nil,
      LukasiewiczStep.toInt_coe, WalkParam.evalAlpha_cons, WalkParam.evalAlpha_nil,
      WalkParam.evalAlphaBar_cons, WalkParam.evalAlphaBar_nil]
    have hka : (paramK p).alpha w[k] = if 0 ≤ w[k].1 then (p : ℤ) else -2 := rfl
    have hkab : (paramKBar p).alphaBar aBar = aBar.toVec.2 - aBar.toVec.1 := rfl
    rw [hka, hkab]
    have h1 := hineq.1
    have h2 := hineq.2.1
    have h3 := hineq.2.2.1
    have h4 := hineq.2.2.2.1
    dsimp only [tau] at h1 h2 h3 h4
    have hmul : ((p : ℤ) + 2) * ((lenH H : ℤ) - (lenH H₀ : ℤ)) =
        ((p : ℤ) + 2) * (lenH H : ℤ) - ((p : ℤ) + 2) * (lenH H₀ : ℤ) := by ring
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The LR run succeeds without error on any prefix of a $p$-Łukasiewicz walk. -/
theorem lrTrace_of_isLukasiewiczWord {p : ℕ} {w : List (LukasiewiczStep p)}
    (hw : IsLukasiewiczWord w) :
    ∀ k ≤ w.length, ∃ wBar H v, lrTrace w k = some (wBar, H, v) := by
  intro k hk
  induction k with
  | zero => exact ⟨[], [], 0, rfl⟩
  | succ k ih =>
    have hk' : k < w.length := hk
    obtain ⟨wBar₀, H₀, v₀, h0⟩ := ih hk'.le
    have ⟨_, _, hz0, _⟩ := lrTrace_invariants w k hk'.le h0
    have hnonneg : 0 ≤ wordHeight LukasiewiczStep.toInt (w.take (k + 1)) :=
      hw.2 (w.take (k + 1)) (List.take_prefix (k + 1) w)
    have hwt : w.take (k + 1) = w.take k ++ [w[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk', Option.toList_some]
    have hstep_ne : lrStep w[k] H₀ v₀ ≠ none := by
      intro hnone
      obtain ⟨hμ, rfl, rfl⟩ := (lrStep_eq_none_iff w[k] H₀ v₀).mp hnone
      rw [hwt, wordHeight_append, hz0, hμ] at hnonneg
      simp only [wtL_nil, Nat.cast_zero, zero_add, wordHeight_cons, wordHeight_nil,
        LukasiewiczStep.toInt_coe, LukasiewiczStep.val_down, add_zero] at hnonneg
      omega
    cases hlr : lrStep w[k] H₀ v₀ with
    | none => exact absurd hlr hstep_ne
    | some s1 =>
      rcases s1 with ⟨H₁, v₁, aBar⟩
      refine ⟨wBar₀ ++ [aBar], H₁, v₁, ?_⟩
      simp only [lrTrace, hwt, lrRunFrom_append]
      change (lrTrace w k).bind _ = _
      rw [h0]
      simp [hlr]

private lemma evalAlpha_paramK_zero (u : List (LukasiewiczStep 0)) :
    (paramK 0).evalAlpha u = -2 * (letterCount u (LukasiewiczStep.down 0) : ℤ) := by
  induction u with
  | nil => simp
  | cons μ u ih =>
    have hcases : μ = LukasiewiczStep.down 0 ∨ μ.1 = 0 := by
      rcases μ with ⟨z, hz1, hz2⟩
      have : z = -1 ∨ z = 0 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with rfl | h0
    · simp only [WalkParam.evalAlpha_cons, letterCount_cons, ↓reduceIte, ih]
      simp only [paramK, LukasiewiczStep.val_down]; omega
    · have hne : μ ≠ LukasiewiczStep.down 0 := fun h => by
        have := congrArg Subtype.val h; simp at this; omega
      have hge : (0 : ℤ) ≤ μ.1 := by omega
      simp only [WalkParam.evalAlpha_cons, letterCount_cons, hne, ↓reduceIte, add_zero, ih]
      simp only [paramK, hge, ↓reduceIte, Nat.cast_zero, zero_add]

private lemma evalAlphaBar_paramKBar_zero (u : List (PTandemStep 0)) :
    (paramKBar 0).evalAlphaBar u = -2 * (letterCount u .southEast : ℤ) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a with
    | up j =>
      fin_cases j
      simp only [WalkParam.evalAlphaBar_cons, letterCount_cons, reduceCtorEq, ↓reduceIte,
        add_zero, ih]
      simp [paramKBar]
    | southEast =>
      simp only [WalkParam.evalAlphaBar_cons, letterCount_cons, ↓reduceIte, ih]
      simp only [paramKBar, PTandemStep.toVec_southEast]; omega

private lemma evalAlpha_paramK_pos {p : ℕ} (u : List (LukasiewiczStep p)) :
    (paramK p).evalAlpha u =
      (p : ℤ) * (u.length : ℤ) -
        ((p : ℤ) + 2) * (letterCount u (LukasiewiczStep.down p) : ℤ) := by
  induction u with
  | nil => simp
  | cons μ u ih =>
    by_cases hμ : μ = LukasiewiczStep.down p
    · subst hμ
      simp only [WalkParam.evalAlpha_cons, letterCount_cons, ↓reduceIte, List.length_cons, ih]
      simp only [paramK, LukasiewiczStep.val_down]
      have hn : ¬ (0 : ℤ) ≤ -1 := by omega
      simp only [hn, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
    · have hne : μ.1 ≠ -1 := fun heq => hμ (Subtype.ext heq)
      have hge : (0 : ℤ) ≤ μ.1 := by have := μ.2.1; omega
      simp only [WalkParam.evalAlpha_cons, letterCount_cons, hμ, ↓reduceIte, add_zero,
        List.length_cons, ih]
      simp only [paramK, hge, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring

private lemma evalAlphaBar_paramKBar_pos {p : ℕ} (u : List (PTandemStep p)) :
    (paramKBar p).evalAlphaBar u =
      (p : ℤ) * (u.length : ℤ) - ((p : ℤ) + 2) * (letterCount u .southEast : ℤ) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a with
    | up j =>
      simp only [WalkParam.evalAlphaBar_cons, letterCount_cons, reduceCtorEq, ↓reduceIte,
        add_zero, List.length_cons, ih]
      simp only [paramKBar, PTandemStep.toVec_up, Nat.cast_add, Nat.cast_one]; ring
    | southEast =>
      simp only [WalkParam.evalAlphaBar_cons, letterCount_cons, ↓reduceIte, List.length_cons, ih]
      simp only [paramKBar, PTandemStep.toVec_southEast, Nat.cast_add, Nat.cast_one]; ring

/-- **Theorem 6 (forward direction)**:
For any $p$-Łukasiewicz word `w`, $\Phi_p(w)$ is defined (`lrRunFrom w [] 0 = some (wBar, [], 0)`),
`wBar` is a $p$-tandem word, `wBar.length = w.length`,
`(paramK p).evalAlpha w = (paramKBar p).evalAlphaBar wBar`,
and `letterCount w (.down p) = letterCount wBar .southEast`. -/
theorem phiP_of_isLukasiewiczWord {p : ℕ} {w : List (LukasiewiczStep p)}
    (hw : IsLukasiewiczWord w) :
    ∃ wBar, lrRunFrom w [] 0 = some (wBar, [], 0) ∧
      IsPTandemWord wBar ∧
      wBar.length = w.length ∧
      (paramK p).evalAlpha w = (paramKBar p).evalAlphaBar wBar ∧
      letterCount w (LukasiewiczStep.down p) = letterCount wBar .southEast := by
  obtain ⟨wBar, Hₙ, vₙ, htr⟩ := lrTrace_of_isLukasiewiczWord hw w.length le_rfl
  rw [lrTrace_of_ge w le_rfl] at htr
  have htr' : lrTrace w w.length = some (wBar, Hₙ, vₙ) := by rwa [lrTrace_of_ge w le_rfl]
  have ⟨hx, hy, hz, hk⟩ := lrTrace_invariants w w.length le_rfl htr'
  rw [List.take_of_length_le le_rfl] at hz hk
  rw [hw.1] at hz
  have hwt0 : wtL Hₙ = 0 := by omega
  have hv0 : vₙ = 0 := by omega
  obtain rfl := (prop_ways_to_be_empty Hₙ).2.1.mp hwt0
  subst hv0
  have hpt : IsPTandemWord wBar := by
    intro u hu
    obtain ⟨k, hklen, htake⟩ : ∃ k ≤ w.length, u = wBar.take k := by
      have hlen : wBar.length = w.length := lrRunFrom_length w [] 0 htr
      refine ⟨u.length, by have := hu.length_le; omega, List.prefix_iff_eq_take.mp hu⟩
    obtain ⟨wBarₖ, Hₖ, vₖ, htrk⟩ := lrTrace_of_isLukasiewiczWord hw k hklen
    have hmono := lrTrace_mono w hklen htr'
    rcases hmono with ⟨wBarₖ', Hₖ', vₖ', htrk', _, hcat⟩
    rw [htrk] at htrk'
    simp only [Option.some.injEq, Prod.mk.injEq] at htrk'
    rcases htrk' with ⟨rfl, rfl, rfl⟩
    have hlenk : wBarₖ.length = k := by
      rw [lrRunFrom_length (w.take k) [] 0 htrk, List.length_take_of_le hklen]
    have hu_eq : u = wBarₖ := by rw [htake, ← hcat, List.take_left' hlenk]
    rw [hu_eq]
    have ⟨hxk, hyk, _, _⟩ := lrTrace_invariants w k hklen htrk
    exact ⟨by omega, by omega⟩
  have hlen : wBar.length = w.length := lrRunFrom_length w [] 0 htr
  have hkeq : (paramK p).evalAlpha w = (paramKBar p).evalAlphaBar wBar := by
    simp only [lenH_nil, Nat.cast_zero, mul_zero] at hk; omega
  refine ⟨wBar, htr, hpt, hlen, hkeq, ?_⟩
  by_cases hp0 : p = 0
  · subst hp0
    rw [evalAlpha_paramK_zero, evalAlphaBar_paramKBar_zero] at hkeq; omega
  · rw [evalAlpha_paramK_pos, evalAlphaBar_paramKBar_pos, hlen] at hkeq
    have hmul : ((p : ℤ) + 2) * (letterCount w (LukasiewiczStep.down p) : ℤ) =
        ((p : ℤ) + 2) * (letterCount wBar .southEast : ℤ) := by omega
    have hpos : (p : ℤ) + 2 ≠ 0 := by omega
    exact Int.ofNat.inj (mul_left_cancel₀ hpos hmul)

/-! ### Backward (RL) Analysis and Proof of Theorem 6 -/

theorem rlDelta_step_ineqs {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) {i : ℕ}
    (hi : i < wBar.length) :
    let r₁ := rlTrace hp wBar (i + 1)
    let r₀ := rlTrace hp wBar i
    rlDelta hp (paramZ p) wBar i (i + 1) =
      rlDelta hp (paramZeta p) wBar i (i + 1) + rlDelta hp (paramV p) wBar i (i + 1) ∧
    0 ≤ rlDelta hp (paramRBar p) wBar i (i + 1) ∧
    0 ≤ rlDelta hp (paramSBar p) wBar i (i + 1) ∧
    (0 < rlDelta hp (paramRBar p) wBar i (i + 1) → r₀.2.1 = [] ∧ r₁.2.1 = []) ∧
    (0 < rlDelta hp (paramSBar p) wBar i (i + 1) → r₀.2.2 = 0) := by
  dsimp only
  have heq := (rlTrace_step hp wBar hi).1
  have hlr := (rlTrace_step hp wBar hi).2
  let r₁ := rlTrace hp wBar (i + 1)
  let step := rlStep hp r₁.2.1 r₁.2.2 wBar[i]
  let tau : TransitionInstance p :=
    ⟨step.1, step.2.1, step.2.2, r₁.2.1, r₁.2.2, wBar[i], hlr⟩
  have hineq := prop_inequalities tau
  have hdz := rlDelta_succ_eq_transDelta hp (paramZ p) wBar hi
  have hdzeta := rlDelta_succ_eq_transDelta hp (paramZeta p) wBar hi
  have hdv := rlDelta_succ_eq_transDelta hp (paramV p) wBar hi
  have hdr := rlDelta_succ_eq_transDelta hp (paramRBar p) wBar hi
  have hds := rlDelta_succ_eq_transDelta hp (paramSBar p) wBar hi
  refine ⟨?_, ?_, ?_, fun hgt => ?_, fun hgt => ?_⟩
  · rw [hdz, hdzeta, hdv]; exact hineq.2.2.1
  · rw [hdr]; exact hineq.2.2.2.2.2.2.1
  · rw [hds]; exact hineq.2.2.2.2.2.2.2.1
  · have hstrict : tau.delta (paramXBar p) > tau.delta (paramXi p) := by
      have h1 := hineq.2.2.2.2.1
      change rlDelta hp (paramRBar p) wBar i (i + 1) = tau.delta (paramRBar p) at hdr
      rw [hdr] at hgt; omega
    have hl := hineq.2.2.2.2.2.2.2.2.2.1 hstrict
    rw [heq]; exact ⟨hl.1, hl.2.1⟩
  · have hstrict : tau.delta (paramYBar p) > tau.delta (paramV p) := by
      have h1 := hineq.2.2.2.2.2.1
      change rlDelta hp (paramSBar p) wBar i (i + 1) = tau.delta (paramSBar p) at hds
      rw [hds] at hgt; omega
    have hl := hineq.2.2.2.2.2.2.2.2.2.2.2 hstrict
    rw [heq]; exact hl

/-- Exact suffix-height identity along the RL process:
`wordHeight (rlTrace hp wBar i).1 = -(wtL H_i + v_i) ≤ 0`. -/
theorem rlTrace_suffix_height_eq {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ i ≤ wBar.length,
      wordHeight LukasiewiczStep.toInt (rlTrace hp wBar i).1 =
        -((wtL (rlTrace hp wBar i).2.1 : ℤ) + ((rlTrace hp wBar i).2.2 : ℤ)) := by
  intro i hi
  suffices ∀ d ≤ wBar.length,
      wordHeight LukasiewiczStep.toInt (rlTrace hp wBar (wBar.length - d)).1 =
        -((wtL (rlTrace hp wBar (wBar.length - d)).2.1 : ℤ) +
          ((rlTrace hp wBar (wBar.length - d)).2.2 : ℤ)) by
    have := this (wBar.length - i) (Nat.sub_le _ _)
    rwa [Nat.sub_sub_self hi] at this
  intro d hd
  induction d with
  | zero => simp [rlTrace_of_ge hp wBar le_rfl]
  | succ d ih =>
    have hd' : d ≤ wBar.length := Nat.le_of_succ_le hd
    have hidx : wBar.length - (d + 1) < wBar.length := by omega
    have hsucc : wBar.length - (d + 1) + 1 = wBar.length - d := by omega
    have hdz := (rlDelta_step_ineqs hp wBar hidx).1
    rw [hsucc] at hdz
    have hz_val : ∀ j, rlParam hp (paramZ p) wBar j =
        wordHeight LukasiewiczStep.toInt (rlTrace hp wBar j).1 := by
      intro j; unfold rlParam; dsimp only
      rw [← wordHeight_eq_evalAlpha, evalAlphaBar_const_zero (paramZ p) (fun _ => rfl),
        evalSigma1_paramZ]
      change wordHeight LukasiewiczStep.toInt (rlTrace hp wBar j).1 + 0 - 0 -
        ((rlTrace hp wBar j).2.2 : ℤ) * 0 = _; ring
    have hzeta_val : ∀ j, rlParam hp (paramZeta p) wBar j =
        -(wtL (rlTrace hp wBar j).2.1 : ℤ) := by
      intro j; unfold rlParam; dsimp only
      rw [evalAlpha_const_zero (paramZeta p) (fun _ => rfl),
        evalAlphaBar_const_zero (paramZeta p) (fun _ => rfl), evalSigma1_paramZeta]
      change 0 + 0 - (wtL _ : ℤ) - ((rlTrace hp wBar j).2.2 : ℤ) * 0 = _; ring
    have hv_val : ∀ j, rlParam hp (paramV p) wBar j =
        -((rlTrace hp wBar j).2.2 : ℤ) := by
      intro j; unfold rlParam; dsimp only
      rw [evalAlpha_const_zero (paramV p) (fun _ => rfl),
        evalAlphaBar_const_zero (paramV p) (fun _ => rfl), evalSigma1_paramV]
      change 0 + 0 - 0 - ((rlTrace hp wBar j).2.2 : ℤ) * 1 = _; ring
    have hih := ih hd'
    simp only [rlDelta] at hdz
    rw [hz_val, hz_val, hzeta_val, hzeta_val, hv_val, hv_val] at hdz
    omega

theorem rlTrace_suffix_height_nonpos {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ i ≤ wBar.length, wordHeight LukasiewiczStep.toInt (rlTrace hp wBar i).1 ≤ 0 := by
  intro i hi
  rw [rlTrace_suffix_height_eq hp wBar i hi]
  omega

theorem rlParam_rBar_antitone {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ {i j}, i ≤ j → j ≤ wBar.length →
      rlParam hp (paramRBar p) wBar j ≤ rlParam hp (paramRBar p) wBar i := by
  intro i j hij hj
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep := (rlDelta_step_ineqs hp wBar hj).2.1
    have hih := ih (Nat.le_of_lt hj)
    change rlParam hp (paramRBar p) wBar m - rlParam hp (paramRBar p) wBar (m + 1) ≥ 0 at hstep
    exact le_trans (by omega : rlParam hp (paramRBar p) wBar (m + 1) ≤
      rlParam hp (paramRBar p) wBar m) hih

theorem rlParam_sBar_antitone {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ {i j}, i ≤ j → j ≤ wBar.length →
      rlParam hp (paramSBar p) wBar j ≤ rlParam hp (paramSBar p) wBar i := by
  intro i j hij hj
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hstep := (rlDelta_step_ineqs hp wBar hj).2.2.1
    have hih := ih (Nat.le_of_lt hj)
    change rlParam hp (paramSBar p) wBar m - rlParam hp (paramSBar p) wBar (m + 1) ≥ 0 at hstep
    exact le_trans (by omega : rlParam hp (paramSBar p) wBar (m + 1) ≤
      rlParam hp (paramSBar p) wBar m) hih

private lemma rlParam_rBar_eq {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) (i : ℕ) :
    rlParam hp (paramRBar p) wBar i =
      (wordDisp PTandemStep.toVec (wBar.drop i)).1 + (wtM (rlTrace hp wBar i).2.1 : ℤ) := by
  unfold rlParam; dsimp only
  rw [paramRBar, WalkParam.evalAlpha_sub, WalkParam.evalAlphaBar_sub, WalkParam.evalSigma1_sub,
    WalkParam.evalSigma2_sub, evalAlpha_const_zero (paramXBar p) (fun _ => rfl),
    evalAlpha_const_zero (paramXi p) (fun _ => rfl),
    evalAlphaBar_const_zero (paramXi p) (fun _ => rfl),
    evalSigma1_paramXBar, evalSigma1_paramXi, ← wordDisp_fst_eq_evalAlphaBar]
  change (0 - 0) + ((wordDisp PTandemStep.toVec (wBar.drop i)).1 - 0) -
    (0 - (wtM (rlTrace hp wBar i).2.1 : ℤ)) -
    (((rlTrace hp wBar i).2.2 : ℤ) * 0 - ((rlTrace hp wBar i).2.2 : ℤ) * 0) = _
  ring

private lemma rlParam_sBar_eq {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) (i : ℕ) :
    rlParam hp (paramSBar p) wBar i =
      (wordDisp PTandemStep.toVec (wBar.drop i)).2 + ((rlTrace hp wBar i).2.2 : ℤ) := by
  unfold rlParam; dsimp only
  rw [paramSBar, WalkParam.evalAlpha_sub, WalkParam.evalAlphaBar_sub, WalkParam.evalSigma1_sub,
    WalkParam.evalSigma2_sub, evalAlpha_const_zero (paramYBar p) (fun _ => rfl),
    evalAlpha_const_zero (paramV p) (fun _ => rfl),
    evalAlphaBar_const_zero (paramV p) (fun _ => rfl),
    evalSigma1_paramYBar, evalSigma1_paramV, ← wordDisp_snd_eq_evalAlphaBar]
  change (0 - 0) + ((wordDisp PTandemStep.toVec (wBar.drop i)).2 - 0) - (0 - 0) -
    (((rlTrace hp wBar i).2.2 : ℤ) * 0 - ((rlTrace hp wBar i).2.2 : ℤ) * 1) = _
  ring

private lemma exists_last_eq_of_antitone_nat {f : ℕ → ℤ} (n : ℕ)
    (hant : ∀ {a b}, a ≤ b → b ≤ n → f b ≤ f a) :
    ∃ j ≤ n, f j = f 0 ∧ (j = n ∨ ∃ j1 ≤ n, j1 = j + 1 ∧ f j1 < f j) := by
  induction n with
  | zero => exact ⟨0, le_rfl, rfl, Or.inl rfl⟩
  | succ n ih =>
    by_cases hfull : f (n + 1) = f 0
    · exact ⟨n + 1, le_rfl, hfull, Or.inl rfl⟩
    · have hle : f (n + 1) ≤ f 0 := hant (Nat.zero_le _) le_rfl
      have hlt_all : f (n + 1) < f 0 := lt_of_le_of_ne hle hfull
      obtain ⟨j, hjle, hjeq, hjmax⟩ := ih (fun {a b} hab hb => hant hab (Nat.le_succ_of_le hb))
      rcases hjmax with rfl | ⟨j1, hj1le, hj1eq, hj1lt⟩
      · exact ⟨j, Nat.le_succ_of_le hjle, hjeq, Or.inr ⟨j + 1, le_rfl, rfl, by omega⟩⟩
      · exact ⟨j, Nat.le_succ_of_le hjle, hjeq, Or.inr ⟨j1, Nat.le_succ_of_le hj1le, hj1eq, hj1lt⟩⟩

private lemma psiP_drop_eq_rlTrace {p : ℕ} (hp : 1 ≤ p) (wBar : List (PTandemStep p)) :
    ∀ k ≤ wBar.length, (psiP hp wBar).drop k = (rlTrace hp wBar k).1 := by
  intro k hk
  rw [psiP_def, rlTrace_def]
  have hsplit := rlRunTo_append hp (wBar.take k) (wBar.drop k) [] 0
  rw [List.take_append_drop] at hsplit
  dsimp only at hsplit
  have hlen : (rlRunTo hp (wBar.take k) (rlRunTo hp (wBar.drop k) [] 0).2.1
      (rlRunTo hp (wBar.drop k) [] 0).2.2).1.length = k := by
    rw [rlRunTo_length, List.length_take_of_le hk]
  rw [hsplit]
  simp [hlen]

/-- **Theorem 6 (backward direction)**:
For any `1 ≤ p` and quarter-plane $p$-tandem word `wBar`, the RL run from `([], 0)` terminates
with `(H_0, v_0) = ([], 0)`, `psiP hp wBar` is a $p$-Łukasiewicz word of the same length,
`phiP (psiP hp wBar) = some wBar`,
`(paramK p).evalAlpha (psiP hp wBar) = (paramKBar p).evalAlphaBar wBar`,
and `letterCount (psiP hp wBar) (.down p) = letterCount wBar .southEast`. -/
theorem psiP_of_isPTandemWord {p : ℕ} (hp : 1 ≤ p) {wBar : List (PTandemStep p)}
    (hwBar : IsPTandemWord wBar) :
    (rlRunTo hp wBar [] 0).2 = ([], 0) ∧
      IsLukasiewiczWord (psiP hp wBar) ∧
      (psiP hp wBar).length = wBar.length ∧
      phiP (psiP hp wBar) = some wBar ∧
      (paramK p).evalAlpha (psiP hp wBar) = (paramKBar p).evalAlphaBar wBar ∧
      letterCount (psiP hp wBar) (LukasiewiczStep.down p) = letterCount wBar .southEast := by
  have hdisp_split : ∀ j ≤ wBar.length,
      (wordDisp PTandemStep.toVec (wBar.take j)).1 +
        (wordDisp PTandemStep.toVec (wBar.drop j)).1 =
          (wordDisp PTandemStep.toVec wBar).1 ∧
      (wordDisp PTandemStep.toVec (wBar.take j)).2 +
        (wordDisp PTandemStep.toVec (wBar.drop j)).2 =
          (wordDisp PTandemStep.toVec wBar).2 := by
    intro j _
    have happ := wordDisp_append PTandemStep.toVec (wBar.take j) (wBar.drop j)
    rw [List.take_append_drop] at happ
    exact ⟨(congrArg Prod.fst happ).symm, (congrArg Prod.snd happ).symm⟩
  -- Prove H_0 = [] using paramRBar
  obtain ⟨jx, hjx_le, hjx_eq, hjx_max⟩ :=
    exists_last_eq_of_antitone_nat wBar.length (rlParam_rBar_antitone hp wBar)
  have hwtM_jx : wtM (rlTrace hp wBar jx).2.1 = 0 := by
    rcases hjx_max with rfl | ⟨j1, hj1_le, hj1_eq, hj1_lt⟩
    · simp [rlTrace_of_ge hp wBar le_rfl]
    · subst hj1_eq
      have hpos : 0 < rlDelta hp (paramRBar p) wBar jx (jx + 1) := by
        simp only [rlDelta]; omega
      have hnil := ((rlDelta_step_ineqs hp wBar hj1_le).2.2.2.1 hpos).1
      rw [hnil]; rfl
  have hH0 : (rlTrace hp wBar 0).2.1 = [] := by
    rw [rlParam_rBar_eq, rlParam_rBar_eq, hwtM_jx, Nat.cast_zero, add_zero, List.drop_zero]
      at hjx_eq
    have hspj := (hdisp_split jx hjx_le).1
    have hnonneg : 0 ≤ (wordDisp PTandemStep.toVec (wBar.take jx)).1 :=
      (hwBar (wBar.take jx) (List.take_prefix jx wBar)).1
    have hwt0 : wtM (rlTrace hp wBar 0).2.1 = 0 := by omega
    exact (prop_ways_to_be_empty (rlTrace hp wBar 0).2.1).2.2.mp hwt0
  -- Prove v_0 = 0 using paramSBar
  obtain ⟨jy, hjy_le, hjy_eq, hjy_max⟩ :=
    exists_last_eq_of_antitone_nat wBar.length (rlParam_sBar_antitone hp wBar)
  have hv_jy : (rlTrace hp wBar jy).2.2 = 0 := by
    rcases hjy_max with rfl | ⟨j1, hj1_le, hj1_eq, hj1_lt⟩
    · simp [rlTrace_of_ge hp wBar le_rfl]
    · subst hj1_eq
      have hpos : 0 < rlDelta hp (paramSBar p) wBar jy (jy + 1) := by
        simp only [rlDelta]; omega
      exact (rlDelta_step_ineqs hp wBar hj1_le).2.2.2.2 hpos
  have hv0 : (rlTrace hp wBar 0).2.2 = 0 := by
    rw [rlParam_sBar_eq, rlParam_sBar_eq, hv_jy, Nat.cast_zero, add_zero, List.drop_zero]
      at hjy_eq
    have hspj := (hdisp_split jy hjy_le).2
    have hnonneg : 0 ≤ (wordDisp PTandemStep.toVec (wBar.take jy)).2 :=
      (hwBar (wBar.take jy) (List.take_prefix jy wBar)).2
    omega
  have hend : (rlRunTo hp wBar [] 0).2 = ([], 0) := by
    rw [← rlTrace_zero hp wBar]
    exact Prod.ext hH0 hv0
  have hphi : phiP (psiP hp wBar) = some wBar := phiP_psiP_eq_of_end_eq hp wBar hend
  have hrun : lrRunFrom (psiP hp wBar) [] 0 = some (wBar, [], 0) := by
    have hrun' := lrRunFrom_rlRunTo hp wBar [] 0
    have h1 : (rlRunTo hp wBar [] 0).2.1 = [] := congrArg Prod.fst hend
    have h2 : (rlRunTo hp wBar [] 0).2.2 = 0 := congrArg Prod.snd hend
    change lrRunFrom (psiP hp wBar) (rlRunTo hp wBar [] 0).2.1 (rlRunTo hp wBar [] 0).2.2 =
      some (wBar, [], 0) at hrun'
    rwa [h1, h2] at hrun'
  have htr_all : lrTrace (psiP hp wBar) (psiP hp wBar).length = some (wBar, [], 0) := by
    rw [lrTrace_of_ge _ le_rfl]; exact hrun
  have ⟨_, _, htot, hkeq⟩ := lrTrace_invariants (psiP hp wBar) (psiP hp wBar).length le_rfl htr_all
  rw [List.take_of_length_le le_rfl] at htot hkeq
  have htot0 : wordHeight LukasiewiczStep.toInt (psiP hp wBar) = 0 := by simpa using htot
  have hpref : ∀ u, u <+: psiP hp wBar → 0 ≤ wordHeight LukasiewiczStep.toInt u := by
    intro u hu
    have hu_len : u.length ≤ (psiP hp wBar).length := hu.length_le
    have hw_len : (psiP hp wBar).length = wBar.length := psiP_length hp wBar
    have hsuf := rlTrace_suffix_height_nonpos hp wBar u.length (by omega)
    rw [← psiP_drop_eq_rlTrace hp wBar u.length (by omega)] at hsuf
    have happ := wordHeight_append LukasiewiczStep.toInt
      ((psiP hp wBar).take u.length) ((psiP hp wBar).drop u.length)
    rw [List.take_append_drop, htot0] at happ
    rw [List.prefix_iff_eq_take.mp hu]
    omega
  have hlen : (psiP hp wBar).length = wBar.length := psiP_length hp wBar
  have hkeq' : (paramK p).evalAlpha (psiP hp wBar) = (paramKBar p).evalAlphaBar wBar := by
    simp only [lenH_nil, Nat.cast_zero, mul_zero] at hkeq; omega
  have hdown : letterCount (psiP hp wBar) (LukasiewiczStep.down p) =
      letterCount wBar .southEast := by
    have hw_luk : IsLukasiewiczWord (psiP hp wBar) := ⟨htot0, hpref⟩
    obtain ⟨wBar', hrun', _, _, _, hdown'⟩ := phiP_of_isLukasiewiczWord hw_luk
    rw [hrun] at hrun'
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun'
    rcases hrun' with ⟨rfl, _, _⟩
    exact hdown'
  exact ⟨hend, ⟨htot0, hpref⟩, hlen, hphi, hkeq', hdown⟩

/-- **Theorem 6**:
For `1 ≤ p` and any `n : ℕ`, $\Phi_p$ and $\Psi_p$ restrict to mutually inverse bijections
between length-`n` $p$-Łukasiewicz walks and length-`n` quarter-plane $p$-tandem walks,
preserving $k \mapsto \bar k$ and `letterCount w (.down p) = letterCount wBar .southEast`. -/
def pLukasiewiczEquivPTandem {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    { w : List (LukasiewiczStep p) // w.length = n ∧ IsLukasiewiczWord w } ≃
      { wBar : List (PTandemStep p) // wBar.length = n ∧ IsPTandemWord wBar } where
  toFun w :=
    ⟨(phiP w.1).get (by
      obtain ⟨wBar, hrun, _⟩ := phiP_of_isLukasiewiczWord w.2.2
      have hphi : phiP w.1 = some wBar := phiP_eq_some_of_lrRunFrom hrun
      simp [hphi]),
     by
      obtain ⟨wBar, hrun, hpt, hlen, _⟩ := phiP_of_isLukasiewiczWord w.2.2
      have hphi : phiP w.1 = some wBar := phiP_eq_some_of_lrRunFrom hrun
      simp [hphi, hlen, w.2.1, hpt]⟩
  invFun wBar :=
    ⟨psiP hp wBar.1,
     by
      obtain ⟨_, hluk, hlen, _⟩ := psiP_of_isPTandemWord hp wBar.2.2
      exact ⟨hlen.trans wBar.2.1, hluk⟩⟩
  left_inv w := by
    ext1
    obtain ⟨wBar, hrun, _⟩ := phiP_of_isLukasiewiczWord w.2.2
    have hphi : phiP w.1 = some wBar := phiP_eq_some_of_lrRunFrom hrun
    simp only [hphi, Option.get_some]
    exact psiP_phiP_eq_of_end_eq hp w.1 hrun
  right_inv wBar := by
    ext1
    obtain ⟨_, _, _, hphi, _⟩ := psiP_of_isPTandemWord hp wBar.2.2
    simp only [hphi, Option.get_some]

theorem pLukasiewiczEquivPTandem_apply_k {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (w : { w : List (LukasiewiczStep p) // w.length = n ∧ IsLukasiewiczWord w }) :
    (paramKBar p).evalAlphaBar (pLukasiewiczEquivPTandem hp n w).1 =
      (paramK p).evalAlpha w.1 := by
  obtain ⟨wBar, hrun, _, _, hk, _⟩ := phiP_of_isLukasiewiczWord w.2.2
  have hphi : phiP w.1 = some wBar := phiP_eq_some_of_lrRunFrom hrun
  change (paramKBar p).evalAlphaBar ((phiP w.1).get _) = (paramK p).evalAlpha w.1
  simp only [hphi, Option.get_some]
  exact hk.symm

theorem pLukasiewiczEquivPTandem_apply_down_count {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (w : { w : List (LukasiewiczStep p) // w.length = n ∧ IsLukasiewiczWord w }) :
    letterCount (pLukasiewiczEquivPTandem hp n w).1 .southEast =
      letterCount w.1 (LukasiewiczStep.down p) := by
  obtain ⟨wBar, hrun, _, _, _, hd⟩ := phiP_of_isLukasiewiczWord w.2.2
  have hphi : phiP w.1 = some wBar := phiP_eq_some_of_lrRunFrom hrun
  change letterCount ((phiP w.1).get _) .southEast = letterCount w.1 (LukasiewiczStep.down p)
  simp only [hphi, Option.get_some]
  exact hd.symm

/-- Closed form of $\bar s_{\mathrm{LR}, i}^{(w)}$ along a valid LR trace. -/
theorem lrParam_paramSBar {p : ℕ} (w : List (LukasiewiczStep p)) {i : ℕ}
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    (htr : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) :
    lrParam (paramSBar p) w i = some ((wordDisp PTandemStep.toVec wBarᵢ).2 - (vᵢ : ℤ)) := by
  unfold lrParam; rw [htr]; simp only [Option.map_some, Option.some.injEq]
  rw [paramSBar, WalkParam.evalAlpha_sub, WalkParam.evalAlphaBar_sub, WalkParam.evalSigma1_sub,
    WalkParam.evalSigma2_sub, evalAlpha_const_zero (paramYBar p) (fun _ => rfl),
    evalAlpha_const_zero (paramV p) (fun _ => rfl),
    evalAlphaBar_const_zero (paramV p) (fun _ => rfl),
    evalSigma1_paramYBar, evalSigma1_paramV, ← wordDisp_snd_eq_evalAlphaBar]
  change (0 - 0) + ((wordDisp PTandemStep.toVec wBarᵢ).2 - 0) + (0 - 0) +
    ((vᵢ : ℤ) * 0 - (vᵢ : ℤ) * 1) = _; ring

/-- Closed form of $\bar r_{\mathrm{LR}, i}^{(w)}$ along a valid LR trace. -/
theorem lrParam_paramRBar {p : ℕ} (w : List (LukasiewiczStep p)) {i : ℕ}
    {wBarᵢ : List (PTandemStep p)} {Hᵢ : List (StackLetter p)} {vᵢ : ℕ}
    (htr : lrTrace w i = some (wBarᵢ, Hᵢ, vᵢ)) :
    lrParam (paramRBar p) w i = some ((wordDisp PTandemStep.toVec wBarᵢ).1 - (wtM Hᵢ : ℤ)) := by
  unfold lrParam; rw [htr]; simp only [Option.map_some, Option.some.injEq]
  rw [paramRBar, WalkParam.evalAlpha_sub, WalkParam.evalAlphaBar_sub, WalkParam.evalSigma1_sub,
    WalkParam.evalSigma2_sub, evalAlpha_const_zero (paramXBar p) (fun _ => rfl),
    evalAlpha_const_zero (paramXi p) (fun _ => rfl),
    evalAlphaBar_const_zero (paramXi p) (fun _ => rfl),
    evalSigma1_paramXBar, evalSigma1_paramXi, ← wordDisp_fst_eq_evalAlphaBar]
  change (0 - 0) + ((wordDisp PTandemStep.toVec wBarᵢ).1 - 0) + (0 - (wtM Hᵢ : ℤ)) +
    ((vᵢ : ℤ) * 0 - (vᵢ : ℤ) * 0) = _; ring

/-! ### Intended-domain witness verification (`p = 5`, Example 3) and RL sign witness -/

theorem ex5_isLukasiewiczWord : IsLukasiewiczWord ex5Lukasiewicz := by
  refine ⟨by decide, ?_⟩
  rw [forall_isPrefix_iff_forall_take]
  decide

theorem ex5_isPTandemWord : IsPTandemWord ex5Tandem := by
  change ∀ w', w' <+: ex5Tandem → _
  rw [forall_isPrefix_iff_forall_take]
  decide

theorem ex5_equiv_check :
    (pLukasiewiczEquivPTandem (by omega : 1 ≤ 5) 21
      ⟨ex5Lukasiewicz, rfl, ex5_isLukasiewiczWord⟩).1 = ex5Tandem := by
  have hphi : phiP ex5Lukasiewicz = some ex5Tandem := ex5_phiP_eq
  dsimp [pLukasiewiczEquivPTandem]
  simp only [hphi, Option.get_some]

/-- Counterexample witnessing that $z_{\mathrm{RL}, 1}^{(\bar w)} = -1 < 0$ on the valid 1-tandem
walk `[(0, 1), (1, -1)]` (`sixsteps.tex`, line 2202). -/
theorem rlTrace_z_counterexample_at_1 :
    let wBar : List (PTandemStep 1) := [.up 0, .southEast]
    IsPTandemWord wBar ∧ rlParam (by omega : 1 ≤ 1) (paramZ 1) wBar 1 = -1 := by
  refine ⟨?_, by decide⟩
  change ∀ w', w' <+: ([.up 0, .southEast] : List (PTandemStep 1)) → _
  rw [forall_isPrefix_iff_forall_take]
  decide

end Papers.arxiv_1810_04117
