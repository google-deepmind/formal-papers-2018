module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sukanya Saha, Krishnendu Rarhi, Abhishek
   Bhattacharya, "Systematization of a 256-bit lightweight block cipher Marvin",
   arXiv:1806.07051, https://arxiv.org/abs/1806.07051. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_1806_07051.CipherStructure
public import Papers.arxiv_1806_07051.Defs
public import Papers.arxiv_1806_07051.SBox
public import Papers.arxiv_1806_07051.WideTrail
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete `RM(2, 5)` L-Box Witness, Non-Vacuity, and 4-Round Counterexample (`arXiv:1806.07051`)

This module constructs:
1. An explicit `16 × 16` symmetric involutive binary matrix `rm25LBox` derived from the binary
   Reed–Muller code `RM(2, 5)` over `MvPolynomial (Fin 5) (ZMod 2)`, proving
   `rm25LBox * rm25LBox = 1` and exact optimal branch number `8` (`main.tex:241-254`) via the
   Plotkin/Shannon minimum-weight induction `2 ^ (m - r) ≤ hammingNorm f`.
2. A concrete Set-preserving, all-4-block-spreading `concretePermuteSets` permutation matching the
   specification of `PermuteSets` in `main.tex:219-230`.
3. A concrete nontrivial four-round differential trail `marvinCounterexampleTrail` for the valid
   Marvin instantiation `(marvinSBoxFun, rm25LBox, concretePermuteSets)` with **exact active S-box
   count `16 < 40`** and **exact characteristic probability `2⁻²⁴ > 2⁻⁸⁰`**, refuting the claimed
   40-active-S-box and `2⁻⁸⁰` bounds of `main.tex:294-303`.
4. Unconditional non-degenerate joint-hypothesis non-vacuity witnesses for both Marvin's standing
   assumptions (`marvin_standing_hypotheses_nonvacuity`) and the Wide Trail Four-Round Propagation
   Theorem (`wideTrail_fourRound_nonvacuity`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_1806_07051

/-! ### 1. Explicit `16 × 16` symmetric involutive branch-8 matrix from `RM(2, 5)` -/

private def rm25AMasks : Fin 16 → Fin 32 :=
  ![0, 30, 29, 3, 27, 26, 6, 7, 23, 9, 10, 11, 19, 18, 17, 16]

private def rm25BMasks : Fin 16 → Fin 32 :=
  ![31, 1, 2, 28, 4, 5, 25, 24, 8, 22, 21, 20, 12, 13, 14, 15]

private def rm25InvGAMasks : Fin 16 → ℕ :=
  ![7229, 9224, 1032, 56324, 49030, 8070, 9344, 25736,
    24576, 3096, 15006, 46742, 53724, 9684, 2130, 7290]

private def rm25LRowMasks : Fin 16 → ℕ :=
  ![15554, 52273, 15416, 52420, 38534, 26182, 38441, 26137,
    65024, 3568, 64511, 1807, 17749, 34213, 5546, 9562]

/-- Explicit `16 × 16` binary involutive matrix derived from a complement-paired systematic
encoding of the self-dual `[32, 16, 8]` binary Reed–Muller code `RM(2, 5)` (`main.tex:241-254`). -/
def rm25LBox : Matrix (Fin 16) (Fin 16) (ZMod 2) :=
  Matrix.of fun i j ↦ (((rm25LRowMasks i >>> j.val) % 2 : ℕ) : ZMod 2)

/-- `rm25LBox` is symmetric (`rm25LBoxᵀ = rm25LBox`). -/
theorem rm25LBox_symmetric : rm25LBoxᵀ = rm25LBox := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `rm25LBox` is involutive (`rm25LBox * rm25LBox = 1`, `main.tex:244`). -/
theorem rm25LBox_involutive : rm25LBox * rm25LBox = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Rowwise multiplication by `rm25LBox` is an involution on `Fin 16 → ZMod 2`. -/
theorem rm25LBox_mulVec_involutive : Function.Involutive rm25LBox.mulVec := by
  intro x
  rw [Matrix.mulVec_mulVec, rm25LBox_involutive, Matrix.one_mulVec]

/-- `rm25LBox` as an involutive permutation of `Fin 16 → ZMod 2`. -/
def rm25LBoxEquiv : Equiv.Perm (Fin 16 → ZMod 2) where
  toFun := rm25LBox.mulVec
  invFun := rm25LBox.mulVec
  left_inv := rm25LBox_mulVec_involutive
  right_inv := rm25LBox_mulVec_involutive

@[simp] theorem rm25LBoxEquiv_apply (x : Fin 16 → ZMod 2) :
    rm25LBoxEquiv x = rm25LBox.mulVec x := by
  rfl

private def vec5OfFin32 (m : Fin 32) : Fin 5 → ZMod 2 :=
  fun b ↦ (((m.val >>> b.val) % 2 : ℕ) : ZMod 2)

private def fin32OfVec5 (v : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨(v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val + 16 * (v 4).val, by
    have h0 := ZMod.val_lt (v 0)
    have h1 := ZMod.val_lt (v 1)
    have h2 := ZMod.val_lt (v 2)
    have h3 := ZMod.val_lt (v 3)
    have h4 := ZMod.val_lt (v 4)
    omega⟩

private lemma vec5OfFin32_fin32OfVec5 (v : Fin 5 → ZMod 2) :
    vec5OfFin32 (fin32OfVec5 v) = v := by
  have hv : v = ![v 0, v 1, v 2, v 3, v 4] := by
    funext b
    fin_cases b <;> rfl
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hz (v 0) with h0 | h0 <;> rcases hz (v 1) with h1 | h1 <;>
    rcases hz (v 2) with h2 | h2 <;> rcases hz (v 3) with h3 | h3 <;>
    rcases hz (v 4) with h4 | h4 <;>
    · rw [hv, h0, h1, h2, h3, h4]
      decide

private lemma fin32OfVec5_vec5OfFin32 (m : Fin 32) :
    fin32OfVec5 (vec5OfFin32 m) = m := by
  fin_cases m <;> decide

private lemma hammingNorm_add_le_zmod2 {ι : Type*} [Fintype ι] (f g : ι → ZMod 2) :
    hammingNorm (f + g) ≤ hammingNorm f + hammingNorm g := by
  classical
  unfold hammingNorm
  have hsub : (Finset.univ.filter fun i : ι ↦ (f + g) i ≠ 0) ⊆
      (Finset.univ.filter fun i : ι ↦ f i ≠ 0) ∪ (Finset.univ.filter fun i : ι ↦ g i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
      at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma hammingNorm_cons_split {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    hammingNorm f =
      hammingNorm (fun y : Fin m → ZMod 2 ↦ f (Fin.cons 0 y)) +
        hammingNorm (fun y : Fin m → ZMod 2 ↦ f (Fin.cons 1 y)) := by
  classical
  let e : (ZMod 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun v ↦ (v 0, Fin.tail v)
      left_inv := fun ⟨a, y⟩ ↦ by ext <;> simp
      right_inv := fun v ↦ Fin.cons_self_tail v }
  have hcard : hammingNorm f =
      (Finset.univ.filter fun p : ZMod 2 × (Fin m → ZMod 2) ↦ f (e p) ≠ 0).card := by
    unfold hammingNorm
    refine (Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_).symm
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hv ⊢
      exact hv
  rw [hcard]
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  have hsum2 : ∀ F : ZMod 2 → ℕ, (∑ a : ZMod 2, F a) = F 0 + F 1 := fun F ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
  rw [hsum2]
  simp only [hammingNorm, Finset.card_filter, e]
  rfl

private noncomputable def tailExp {m : ℕ} (e : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin m ↦ e i.succ)

private lemma tailExp_sum_add_zero {m : ℕ} (e : Fin (m + 1) →₀ ℕ) :
    (tailExp e).sum (fun _ k ↦ k) + e 0 = e.sum (fun _ k ↦ k) := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fin.sum_univ_succ, add_comm]
  congr 1

/-- **Reed–Muller minimum Hamming weight (`2 ^ (m - r)`)**: every nonzero `m`-variable Boolean
function represented by a polynomial `p : MvPolynomial (Fin m) (ZMod 2)` of total degree `≤ r`
(`r ≤ m`) has Hamming weight at least `2 ^ (m - r)`. -/
theorem two_pow_sub_le_hammingNorm_of_totalDegree_le :
    ∀ (m r : ℕ), r ≤ m → ∀ (p : MvPolynomial (Fin m) (ZMod 2)),
      p.totalDegree ≤ r → (fun v : Fin m → ZMod 2 ↦ MvPolynomial.eval v p) ≠ 0 →
      2 ^ (m - r) ≤ hammingNorm (fun v : Fin m → ZMod 2 ↦ MvPolynomial.eval v p) := by
  intro m
  induction m with
  | zero =>
    intro r hr p _ hne
    have hr0 : r = 0 := by omega
    subst hr0
    have hpos : 0 < hammingNorm (fun v : Fin 0 → ZMod 2 ↦ MvPolynomial.eval v p) := by
      rw [hammingNorm, Finset.card_pos]
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      apply hne
      funext v
      have hv := h (Finset.mem_univ v)
      push Not at hv
      exact hv
    rw [Nat.sub_self, pow_zero]
    exact hpos
  | succ m ih =>
    intro r hr p hp hne
    by_cases hr0 : r = 0
    · subst hr0
      have hdeg0 : p.totalDegree = 0 := Nat.le_zero.mp hp
      have hconst : ∀ v : Fin (m + 1) → ZMod 2,
          MvPolynomial.eval v p = MvPolynomial.eval 0 p := by
        intro v
        rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hle := MvPolynomial.le_totalDegree he
        rw [hdeg0, Nat.le_zero, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
          Finset.sum_eq_zero_iff] at hle
        have he0 : ∀ i : Fin (m + 1), e i = 0 := fun i ↦ hle i (Finset.mem_univ i)
        simp [he0]
      have hc1 : MvPolynomial.eval 0 p ≠ 0 := by
        intro hc0
        apply hne
        funext v
        rw [hconst v, hc0]
        rfl
      have hfilt : (Finset.univ.filter fun v : Fin (m + 1) → ZMod 2 ↦
          MvPolynomial.eval v p ≠ 0) = Finset.univ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hconst v]
        exact hc1
      rw [Nat.sub_zero, hammingNorm, hfilt, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin]
    · by_cases hrm : r = m + 1
      · subst hrm
        have hpos : 0 < hammingNorm (fun v : Fin (m + 1) → ZMod 2 ↦ MvPolynomial.eval v p) := by
          rw [hammingNorm, Finset.card_pos]
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
          apply hne
          funext v
          have hv := h (Finset.mem_univ v)
          push Not at hv
          exact hv
        rw [Nat.sub_self, pow_zero]
        exact hpos
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        have hr'le : r' + 1 ≤ m := by omega
        -- Reduce `p` to squarefree `q` and split into `g_poly + X 0 * h_poly`.
        let q := reduceSquarefree p
        have hq_eval : ∀ v : Fin (m + 1) → ZMod 2, MvPolynomial.eval v q = MvPolynomial.eval v p :=
          eval_reduceSquarefree p
        have hq_deg : q.totalDegree ≤ r' + 1 := (totalDegree_reduceSquarefree_le p).trans hp
        have hq_ml : IsMultilinearPoly q := isMultilinearPoly_reduceSquarefree p
        let gPoly : MvPolynomial (Fin m) (ZMod 2) :=
          ∑ e ∈ q.support.filter (fun e ↦ e 0 = 0),
            MvPolynomial.monomial (tailExp e) (q.coeff e)
        let hPoly : MvPolynomial (Fin m) (ZMod 2) :=
          ∑ e ∈ q.support.filter (fun e ↦ e 0 = 1),
            MvPolynomial.monomial (tailExp e) (q.coeff e)
        have hg_deg : gPoly.totalDegree ≤ r' + 1 := by
          classical
          rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
          intro d hd
          have hsub : gPoly.support ⊆
              (q.support.filter (fun e ↦ e 0 = 0)).biUnion fun e ↦
                (MvPolynomial.monomial (tailExp e) (q.coeff e)).support :=
            MvPolynomial.support_sum
          rcases Finset.mem_biUnion.mp (hsub hd) with ⟨e, he, hd'⟩
          have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
          subst heq
          have heq_mem := (Finset.mem_filter.mp he).1
          have hle := MvPolynomial.le_totalDegree heq_mem
          have hsum := tailExp_sum_add_zero e
          omega
        have hh_deg : hPoly.totalDegree ≤ r' := by
          classical
          rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
          intro d hd
          have hsub : hPoly.support ⊆
              (q.support.filter (fun e ↦ e 0 = 1)).biUnion fun e ↦
                (MvPolynomial.monomial (tailExp e) (q.coeff e)).support :=
            MvPolynomial.support_sum
          rcases Finset.mem_biUnion.mp (hsub hd) with ⟨e, he, hd'⟩
          have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd')
          subst heq
          have he_q := (Finset.mem_filter.mp he).1
          have he_0 := (Finset.mem_filter.mp he).2
          have hle := MvPolynomial.le_totalDegree he_q
          have hsum := tailExp_sum_add_zero e
          omega
        have hpart : ∀ (a : ZMod 2) (y : Fin m → ZMod 2),
            MvPolynomial.eval (Fin.cons a y) q =
              MvPolynomial.eval y gPoly + a * MvPolynomial.eval y hPoly := by
          intro a y
          rw [MvPolynomial.eval_eq']
          have hdisj : Disjoint (q.support.filter fun e ↦ e 0 = 0)
              (q.support.filter fun e ↦ e 0 = 1) := by
            rw [Finset.disjoint_filter]
            intro e _ h0 h1; omega
          have hunion : q.support = (q.support.filter fun e ↦ e 0 = 0) ∪
              (q.support.filter fun e ↦ e 0 = 1) := by
            ext e
            simp only [Finset.mem_union, Finset.mem_filter]
            constructor
            · intro he
              have hle1 := hq_ml.le_one he 0
              have h01 : e 0 = 0 ∨ e 0 = 1 := by omega
              rcases h01 with h0 | h1
              · exact Or.inl ⟨he, h0⟩
              · exact Or.inr ⟨he, h1⟩
            · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
          conv_lhs => rw [hunion, Finset.sum_union hdisj]
          have hG : (∑ e ∈ q.support.filter fun e ↦ e 0 = 0,
              q.coeff e * ∏ i : Fin (m + 1), (Fin.cons a y : Fin (m + 1) → ZMod 2) i ^ e i) =
              MvPolynomial.eval y gPoly := by
            unfold gPoly
            rw [map_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have he0 : e 0 = 0 := (Finset.mem_filter.mp he).2
            rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_succ]
            simp [he0, tailExp]
          have hH : (∑ e ∈ q.support.filter fun e ↦ e 0 = 1,
              q.coeff e * ∏ i : Fin (m + 1), (Fin.cons a y : Fin (m + 1) → ZMod 2) i ^ e i) =
              a * MvPolynomial.eval y hPoly := by
            unfold hPoly
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have he1 : e 0 = 1 := (Finset.mem_filter.mp he).2
            rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Fin.prod_univ_succ]
            simp only [Fin.cons_zero, he1, pow_one, Fin.cons_succ, tailExp]
            have hfun : ∀ x : Fin m,
                (Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ e i.succ) x = e x.succ :=
              fun _ ↦ rfl
            simp only [hfun]
            ring
          rw [hG, hH]
        let gf : (Fin m → ZMod 2) → ZMod 2 := fun y ↦ MvPolynomial.eval y gPoly
        let hf : (Fin m → ZMod 2) → ZMod 2 := fun y ↦ MvPolynomial.eval y hPoly
        have hsplit : hammingNorm (fun v : Fin (m + 1) → ZMod 2 ↦ MvPolynomial.eval v p) =
            hammingNorm gf + hammingNorm (gf + hf) := by
          have heq_fn : (fun v : Fin (m + 1) → ZMod 2 ↦ MvPolynomial.eval v p) =
              (fun v : Fin (m + 1) → ZMod 2 ↦ MvPolynomial.eval v q) :=
            funext fun v ↦ (hq_eval v).symm
          rw [heq_fn, hammingNorm_cons_split]
          congr 1
          · congr 1; funext y; simp [gf, hpart 0 y]
          · congr 1; funext y; simp [gf, hf, hpart 1 y]
        rw [hsplit]
        by_cases hh0 : hf = 0
        · have hg_ne : gf ≠ 0 := by
            intro hg0
            apply hne
            funext v
            rw [← hq_eval v, ← Fin.cons_self_tail v, hpart (v 0) (Fin.tail v)]
            change gf (Fin.tail v) + v 0 * hf (Fin.tail v) = 0
            rw [hg0, hh0]
            simp
          have hih : 2 ^ (m - (r' + 1)) ≤ hammingNorm gf :=
            ih (r' + 1) hr'le gPoly hg_deg hg_ne
          have hpow : 2 ^ (m + 1 - (r' + 1)) = 2 * 2 ^ (m - (r' + 1)) := by
            have hsub : m + 1 - (r' + 1) = (m - (r' + 1)) + 1 := by omega
            rw [hsub, pow_succ, mul_comm]
          rw [hh0, add_zero, hpow]
          omega
        · have hih := ih r' (by omega) hPoly hh_deg hh0
          have htri : hammingNorm hf ≤ hammingNorm gf + hammingNorm (gf + hf) := by
            have hhh : hf = gf + (gf + hf) := by
              funext y
              simp only [Pi.add_apply, ← add_assoc]
              rw [CharTwo.add_self_eq_zero, zero_add]
            conv_lhs => rw [hhh]
            exact hammingNorm_add_le_zmod2 gf (gf + hf)
          have hsub : m + 1 - (r' + 1) = m - r' := by omega
          rw [hsub]
          exact le_trans hih htri

private lemma totalDegree_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) (d : ℕ) (h : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm) with ⟨i, hi, hmi⟩
  exact (MvPolynomial.le_totalDegree hmi).trans (h i hi)

private noncomputable def rm25MonomialPoly (k : Fin 16) : MvPolynomial (Fin 5) (ZMod 2) :=
  ![1, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4,
    MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 0 * MvPolynomial.X 3, MvPolynomial.X 0 * MvPolynomial.X 4,
    MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 1 * MvPolynomial.X 3,
    MvPolynomial.X 1 * MvPolynomial.X 4, MvPolynomial.X 2 * MvPolynomial.X 3,
    MvPolynomial.X 2 * MvPolynomial.X 4, MvPolynomial.X 3 * MvPolynomial.X 4] k

private lemma totalDegree_rm25MonomialPoly_le_two (k : Fin 16) :
    (rm25MonomialPoly k).totalDegree ≤ 2 := by
  fin_cases k
  · simp [rm25MonomialPoly]
  · simp [rm25MonomialPoly]
  · simp [rm25MonomialPoly]
  · simp [rm25MonomialPoly]
  · simp [rm25MonomialPoly]
  · simp [rm25MonomialPoly]
  all_goals
    dsimp [rm25MonomialPoly]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private noncomputable def rm25BasisPoly (j : Fin 16) : MvPolynomial (Fin 5) (ZMod 2) :=
  ∑ k : Fin 16,
    MvPolynomial.C ((((rm25InvGAMasks j >>> k.val) % 2 : ℕ) : ZMod 2)) * rm25MonomialPoly k

private lemma totalDegree_rm25BasisPoly_le_two (j : Fin 16) :
    (rm25BasisPoly j).totalDegree ≤ 2 := by
  unfold rm25BasisPoly
  refine totalDegree_sum_le _ _ 2 fun k _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_rm25MonomialPoly_le_two k

private def rm25EvalMonomial (k : Fin 16) (v : Fin 5 → ZMod 2) : ZMod 2 :=
  ![1, v 0, v 1, v 2, v 3, v 4, v 0 * v 1, v 0 * v 2, v 0 * v 3, v 0 * v 4,
    v 1 * v 2, v 1 * v 3, v 1 * v 4, v 2 * v 3, v 2 * v 4, v 3 * v 4] k

private lemma eval_rm25MonomialPoly (k : Fin 16) (v : Fin 5 → ZMod 2) :
    MvPolynomial.eval v (rm25MonomialPoly k) = rm25EvalMonomial k v := by
  fin_cases k <;> simp [rm25MonomialPoly, rm25EvalMonomial]

private def rm25BasisCodeword (j : Fin 16) (v : Fin 5 → ZMod 2) : ZMod 2 :=
  ∑ k : Fin 16, ((((rm25InvGAMasks j >>> k.val) % 2 : ℕ) : ZMod 2)) * rm25EvalMonomial k v

private lemma eval_rm25BasisPoly (j : Fin 16) (v : Fin 5 → ZMod 2) :
    MvPolynomial.eval v (rm25BasisPoly j) = rm25BasisCodeword j v := by
  unfold rm25BasisPoly rm25BasisCodeword
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, MvPolynomial.eval_C, eval_rm25MonomialPoly]

private lemma rm25BasisCodeword_eval_A (j i : Fin 16) :
    rm25BasisCodeword j (vec5OfFin32 (rm25AMasks i)) = if j = i then 1 else 0 := by
  fin_cases j <;> fin_cases i <;> decide

private lemma rm25BasisCodeword_eval_B (j i : Fin 16) :
    rm25BasisCodeword j (vec5OfFin32 (rm25BMasks i)) = rm25LBox i j := by
  fin_cases j <;> fin_cases i <;> decide

private noncomputable def splitFin32Equiv : Fin 16 ⊕ Fin 16 ≃ Fin 32 := by
  let f : Fin 16 ⊕ Fin 16 → Fin 32 := Sum.elim rm25AMasks rm25BMasks
  have hinj : Function.Injective f := by
    intro x y h
    rcases x with i | i <;> rcases y with j | j
    · congr 1; fin_cases i <;> fin_cases j <;> first | rfl | (simp [f, rm25AMasks] at h)
    · fin_cases i <;> fin_cases j <;> simp [f, rm25AMasks, rm25BMasks] at h
    · fin_cases i <;> fin_cases j <;> simp [f, rm25AMasks, rm25BMasks] at h
    · congr 1; fin_cases i <;> fin_cases j <;> first | rfl | (simp [f, rm25BMasks] at h)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by decide⟩
  exact Equiv.ofBijective f hbij

private noncomputable def rm25EncodePoly (x : Fin 16 → ZMod 2) : MvPolynomial (Fin 5) (ZMod 2) :=
  ∑ j : Fin 16, MvPolynomial.C (x j) * rm25BasisPoly j

private lemma totalDegree_rm25EncodePoly_le_two (x : Fin 16 → ZMod 2) :
    (rm25EncodePoly x).totalDegree ≤ 2 := by
  unfold rm25EncodePoly
  refine totalDegree_sum_le _ _ 2 fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact totalDegree_rm25BasisPoly_le_two j

private noncomputable def rm25Encode (x : Fin 16 → ZMod 2) (v : Fin 5 → ZMod 2) : ZMod 2 :=
  MvPolynomial.eval v (rm25EncodePoly x)

private lemma rm25Encode_eval_A (x : Fin 16 → ZMod 2) (i : Fin 16) :
    rm25Encode x (vec5OfFin32 (rm25AMasks i)) = x i := by
  unfold rm25Encode rm25EncodePoly
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, eval_rm25BasisPoly, rm25BasisCodeword_eval_A]
  simp

private lemma rm25Encode_eval_B (x : Fin 16 → ZMod 2) (i : Fin 16) :
    rm25Encode x (vec5OfFin32 (rm25BMasks i)) = rm25LBox.mulVec x i := by
  unfold rm25Encode rm25EncodePoly
  rw [map_sum]
  simp only [map_mul, MvPolynomial.eval_C, eval_rm25BasisPoly, rm25BasisCodeword_eval_B,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hammingNorm_rm25Encode (x : Fin 16 → ZMod 2) :
    hammingNorm (rm25Encode x) = hammingNorm x + hammingNorm (rm25LBox.mulVec x) := by
  classical
  let e : (Fin 16 ⊕ Fin 16) ≃ (Fin 5 → ZMod 2) :=
    splitFin32Equiv.trans
      { toFun := vec5OfFin32
        invFun := fin32OfVec5
        left_inv := fin32OfVec5_vec5OfFin32
        right_inv := vec5OfFin32_fin32OfVec5 }
  have hcard : hammingNorm (rm25Encode x) =
      (Finset.univ.filter fun u : Fin 16 ⊕ Fin 16 ↦ rm25Encode x (e u) ≠ 0).card := by
    unfold hammingNorm
    refine (Finset.card_bij (fun u _ ↦ e u) ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu
    · intro u₁ _ u₂ _ h
      exact e.injective h
    · intro v hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hv ⊢
      exact hv
  rw [hcard]
  simp only [Finset.card_filter, Fintype.sum_sum_type]
  have hA : (∑ i : Fin 16, if rm25Encode x (e (Sum.inl i)) ≠ 0 then 1 else 0) =
      hammingNorm x := by
    simp only [hammingNorm, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heA : e (Sum.inl i) = vec5OfFin32 (rm25AMasks i) := rfl
    rw [heA, rm25Encode_eval_A]
  have hB : (∑ i : Fin 16, if rm25Encode x (e (Sum.inr i)) ≠ 0 then 1 else 0) =
      hammingNorm (rm25LBox.mulVec x) := by
    simp only [hammingNorm, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heB : e (Sum.inr i) = vec5OfFin32 (rm25BMasks i) := rfl
    rw [heB, rm25Encode_eval_B]
  rw [hA, hB]

/-- **Exact optimal branch number `8` of `rm25LBox` (`main.tex:252`)**:
proved conceptually via `two_pow_sub_le_hammingNorm_of_totalDegree_le` on `RM(2, 5)`
(`2 ^ (5 - 2) = 8`), paired with the weight-`1 + 7 = 8` witness `Pi.single 0 1`. -/
theorem rm25LBox_branchNumber_eq_eight :
    linearBranchNumber rm25LBox.mulVec = 8 := by
  have : Nontrivial (Fin 16 → ZMod 2) :=
    ⟨⟨Pi.single 0 1, 0, fun h ↦ by simpa using congrFun h 0⟩⟩
  apply le_antisymm
  · let e0 : Fin 16 → ZMod 2 := Pi.single 0 1
    have he0 : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h 0
    have hw : hammingNorm e0 + hammingNorm (rm25LBox.mulVec e0) = 8 := by decide
    calc
      linearBranchNumber rm25LBox.mulVec
        = branchNumber hammingNorm rm25LBox.mulVec := linearBranchNumber_eq _
      _ ≤ hammingNorm e0 + hammingNorm (rm25LBox.mulVec e0) :=
          branchNumber_le hammingNorm rm25LBox.mulVec he0
      _ = 8 := hw
  · rw [linearBranchNumber_eq, le_branchNumber_iff]
    intro x hx
    have hfx_ne : rm25Encode x ≠ 0 := by
      intro h0
      apply hx
      funext i
      rw [← rm25Encode_eval_A x i, h0]
      rfl
    have hmin := two_pow_sub_le_hammingNorm_of_totalDegree_le 5 2 (by omega)
      (rm25EncodePoly x) (totalDegree_rm25EncodePoly_le_two x) hfx_ne
    change 2 ^ (5 - 2) ≤ hammingNorm (rm25Encode x) at hmin
    rw [hammingNorm_rm25Encode] at hmin
    simpa using hmin

/-- The weight-4 vector `0x000f` (active on columns `0, 1, 2, 3`). -/
@[expose] def firstFourVec : Fin 16 → ZMod 2 :=
  fun c ↦ if c.val < 4 then 1 else 0

/-- `firstFourVec` is a weight-4 fixed vector of `rm25LBox`. -/
theorem rm25LBox_mulVec_firstFourVec : rm25LBox.mulVec firstFourVec = firstFourVec := by
  funext i
  fin_cases i <;> decide

/-! ### 2. Concrete block-spreading `PermuteSets` and 4-round 16-active-S-box counterexample -/

/-- A concrete Set-preserving, all-4-block-spreading `PermuteSets` permutation on
`Fin 4 × Fin 4 × Fin 16` (`main.tex:219-230`): the 16 columns are partitioned into 4 color
groups `g = c / 4` of 4 Sets each (`2` consecutive column pairs × `2` vertical halves), and
group `g` of block `blk` moves intact to block `(blk + g + 1) mod 4`. -/
def concretePermuteSets : Equiv.Perm (Fin 4 × Fin 4 × Fin 16) where
  toFun p := (⟨(p.1.val + p.2.2.val / 4 + 1) % 4, by omega⟩, p.2.1, p.2.2)
  invFun p := (⟨(p.1.val + 3 - p.2.2.val / 4) % 4, by omega⟩, p.2.1, p.2.2)
  left_inv p := by
    rcases p with ⟨blk, r, c⟩
    ext <;> dsimp
    have h1 : blk.val < 4 := blk.isLt
    have h2 : c.val < 16 := c.isLt
    omega
  right_inv p := by
    rcases p with ⟨blk, r, c⟩
    ext <;> dsimp
    have h1 : blk.val < 4 := blk.isLt
    have h2 : c.val < 16 := c.isLt
    omega

/-- `concretePermuteSets` preserves 4-bit Sets (moving every color group of 4 Sets intact across
all 4 blocks `{0, 1, 2, 3}`, matching `main.tex:222-230`). -/
theorem concretePermuteSets_spreads_all_blocks (blk : Fin 4) :
    ∀ dst : Fin 4, ∃ g : Fin 4,
      ∀ (r : Fin 4) (c : Fin 16), c.val / 4 = g.val →
        (concretePermuteSets (blk, r, c)).1 = dst := by
  intro dst
  refine ⟨⟨(dst.val + 3 - blk.val) % 4, by omega⟩, fun r c hc ↦ ?_⟩
  apply Fin.ext
  change (blk.val + c.val / 4 + 1) % 4 = dst.val
  dsimp at hc
  have hb : blk.val < 4 := blk.isLt
  have hd : dst.val < 4 := dst.isLt
  omega

/-- Single-block, single-row state active on columns `0, 1, 2, 3` (`firstFourVec`). -/
@[expose] def marvinFourColState (blk : Fin 4) (r : Fin 4) : MarvinState :=
  fun blk' r' c ↦ if blk' = blk ∧ r' = r ∧ c.val < 4 then 1 else 0

private lemma xlsBundle_marvinFourColState (blk r blk' : Fin 4) (c : Fin 16) :
    xlsBundle (marvinFourColState blk r) blk' c =
      if blk' = blk ∧ c.val < 4 then Pi.single r 1 else 0 := by
  funext r'
  by_cases h : blk' = blk ∧ c.val < 4
  · rcases h with ⟨rfl, hc⟩
    by_cases hr : r' = r
    · subst hr; simp [xlsBundle_apply, marvinFourColState, hc]
    · simp [xlsBundle_apply, marvinFourColState, hc, hr, Pi.single_eq_of_ne]
  · simp only [xlsBundle_apply, marvinFourColState, h, ↓reduceIte, Pi.zero_apply,
      ite_eq_right_iff]
    rintro ⟨h1, _, h3⟩
    exact absurd ⟨h1, h3⟩ h

private lemma piSingle_zero_eq : (Pi.single (0 : Fin 4) (1 : ZMod 2)) = ![1, 0, 0, 0] := by
  decide

private lemma piSingle_one_eq : (Pi.single (1 : Fin 4) (1 : ZMod 2)) = ![0, 1, 0, 0] := by
  decide

private lemma marvinLinearStep_fourCol (blk r : Fin 4) :
    xlsMatrixLBoxLayer rm25LBox
      (xlsCoordPermEquiv concretePermuteSets (marvinFourColState blk r)) =
    marvinFourColState (⟨(blk.val + 1) % 4, by omega⟩) r := by
  have hperm :
      xlsCoordPermEquiv concretePermuteSets (marvinFourColState blk r) =
        marvinFourColState (⟨(blk.val + 1) % 4, by omega⟩) r := by
    funext blk' r' c
    simp only [xlsCoordPermEquiv_apply, concretePermuteSets, marvinFourColState,
      Equiv.coe_fn_symm_mk]
    by_cases hc : c.val < 4
    · have hdiv : c.val / 4 = 0 := by omega
      have hiff :
          (⟨(blk'.val + 3 - c.val / 4) % 4, by omega⟩ : Fin 4) = blk ↔
            blk' = (⟨(blk.val + 1) % 4, by omega⟩ : Fin 4) := by
        rw [Fin.ext_iff, Fin.ext_iff]
        dsimp
        have h1 : blk.val < 4 := blk.isLt
        have h2 : blk'.val < 4 := blk'.isLt
        omega
      by_cases hb : blk' = ⟨(blk.val + 1) % 4, by omega⟩
      · subst hb
        have h1 := hiff.mpr rfl
        simp only [hc, h1, and_true, true_and]
      · simp [hc, hb, mt hiff.mp hb]
    · simp [hc]
  rw [hperm]
  funext blk' r' c
  change (rm25LBox.mulVec (marvinFourColState ⟨(blk.val + 1) % 4, by omega⟩ r blk' r')) c =
    marvinFourColState ⟨(blk.val + 1) % 4, by omega⟩ r blk' r' c
  by_cases hbr : blk' = ⟨(blk.val + 1) % 4, by omega⟩ ∧ r' = r
  · rcases hbr with ⟨rfl, rfl⟩
    have hrow : marvinFourColState ⟨(blk.val + 1) % 4, by omega⟩ r'
        ⟨(blk.val + 1) % 4, by omega⟩ r' = firstFourVec := by
      funext j
      simp [marvinFourColState, firstFourVec]
    rw [hrow, rm25LBox_mulVec_firstFourVec]
  · have hrow : marvinFourColState ⟨(blk.val + 1) % 4, by omega⟩ r blk' r' = 0 := by
      funext j
      simp only [marvinFourColState, Pi.zero_apply, ite_eq_right_iff]
      rintro ⟨h1, h2, _⟩
      exact absurd ⟨h1, h2⟩ hbr
    rw [hrow, Matrix.mulVec_zero]

private lemma bundleWeight_marvinFourColState (blk r : Fin 4) :
    bundleWeight (marvinFourColState blk r) = 4 := by
  rw [bundleWeight_eq_card]
  have hf : (Finset.univ.filter fun p : Fin 4 × Fin 16 ↦
      xlsBundle (marvinFourColState blk r) p.1 p.2 ≠ 0) =
      {(blk, (0 : Fin 16)), (blk, 1), (blk, 2), (blk, 3)} := by
    ext ⟨blk', c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, xlsBundle_marvinFourColState]
    constructor
    · intro hne
      have hc : blk' = blk ∧ c.val < 4 := by
        by_contra hnc
        exact hne (by simp [hnc])
      rcases hc with ⟨rfl, hclt⟩
      fin_cases c <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have hlt : (0 : Fin 16).val < 4 := by decide
        simp only [hlt, and_self, ↓reduceIte]
        intro h0; simpa using congrFun h0 r
      · have hlt : (1 : Fin 16).val < 4 := by decide
        simp only [hlt, and_self, ↓reduceIte]
        intro h0; simpa using congrFun h0 r
      · have hlt : (2 : Fin 16).val < 4 := by decide
        simp only [hlt, and_self, ↓reduceIte]
        intro h0; simpa using congrFun h0 r
      · have hlt : (3 : Fin 16).val < 4 := by decide
        simp only [hlt, and_self, ↓reduceIte]
        intro h0; simpa using congrFun h0 r
  rw [hf]
  fin_cases blk <;> decide

private lemma layerDiffProb_fourCol_0_to_1 (blk : Fin 4) :
    layerDiffProb marvinSBoxFun (marvinFourColState blk 0) (marvinFourColState blk 1) =
      (2 : ℝ) ^ (-4 : ℤ) := by
  rw [layerDiffProb_eq_prod]
  let S4 : Finset (Fin 4 × Fin 16) := {(blk, (0 : Fin 16)), (blk, 1), (blk, 2), (blk, 3)}
  have hsub : (∏ p : Fin 4 × Fin 16,
      diffProb marvinSBoxFun (xlsBundle (marvinFourColState blk 0) p.1 p.2)
        (xlsBundle (marvinFourColState blk 1) p.1 p.2)) =
      ∏ p ∈ S4, diffProb marvinSBoxFun (xlsBundle (marvinFourColState blk 0) p.1 p.2)
        (xlsBundle (marvinFourColState blk 1) p.1 p.2) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun ⟨blk', c⟩ _ hp ↦ ?_
    have hnc : ¬ (blk' = blk ∧ c.val < 4) := by
      rintro ⟨rfl, hclt⟩
      apply hp
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases c <;> simp_all
    simp [xlsBundle_marvinFourColState, hnc, diffProb_zero_zero]
  rw [hsub]
  have hval : ∀ p ∈ S4,
      diffProb marvinSBoxFun (xlsBundle (marvinFourColState blk 0) p.1 p.2)
        (xlsBundle (marvinFourColState blk 1) p.1 p.2) = (1 / 2 : ℝ) := by
    intro ⟨blk', c⟩ hp
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    have hc : blk' = blk ∧ c.val < 4 := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp only [xlsBundle_marvinFourColState, hc, and_self, ↓reduceIte,
      piSingle_zero_eq, piSingle_one_eq, diffProb_eq_div]
    rw [marvinSBox_ddtCount_e0_e1]
    norm_num
  rw [Finset.prod_congr rfl hval, Finset.prod_const]
  have hcard : S4.card = 4 := by
    simp only [S4]
    fin_cases blk <;> decide
  rw [hcard]
  norm_num

private lemma layerDiffProb_fourCol_1_to_0 (blk : Fin 4) :
    layerDiffProb marvinSBoxFun (marvinFourColState blk 1) (marvinFourColState blk 0) =
      (2 : ℝ) ^ (-8 : ℤ) := by
  rw [layerDiffProb_eq_prod]
  let S4 : Finset (Fin 4 × Fin 16) := {(blk, (0 : Fin 16)), (blk, 1), (blk, 2), (blk, 3)}
  have hsub : (∏ p : Fin 4 × Fin 16,
      diffProb marvinSBoxFun (xlsBundle (marvinFourColState blk 1) p.1 p.2)
        (xlsBundle (marvinFourColState blk 0) p.1 p.2)) =
      ∏ p ∈ S4, diffProb marvinSBoxFun (xlsBundle (marvinFourColState blk 1) p.1 p.2)
        (xlsBundle (marvinFourColState blk 0) p.1 p.2) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun ⟨blk', c⟩ _ hp ↦ ?_
    have hnc : ¬ (blk' = blk ∧ c.val < 4) := by
      rintro ⟨rfl, hclt⟩
      apply hp
      simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      fin_cases c <;> simp_all
    simp [xlsBundle_marvinFourColState, hnc, diffProb_zero_zero]
  rw [hsub]
  have hval : ∀ p ∈ S4,
      diffProb marvinSBoxFun (xlsBundle (marvinFourColState blk 1) p.1 p.2)
        (xlsBundle (marvinFourColState blk 0) p.1 p.2) = (1 / 4 : ℝ) := by
    intro ⟨blk', c⟩ hp
    simp only [S4, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    have hc : blk' = blk ∧ c.val < 4 := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp only [xlsBundle_marvinFourColState, hc, and_self, ↓reduceIte,
      piSingle_one_eq, piSingle_zero_eq, diffProb_eq_div]
    rw [marvinSBox_ddtCount_e1_e0]
    norm_num
  rw [Finset.prod_congr rfl hval, Finset.prod_const]
  have hcard : S4.card = 4 := by
    simp only [S4]
    fin_cases blk <;> decide
  rw [hcard]
  norm_num

/-- Concrete four-round differential trail for the valid Marvin instantiation
`(marvinSBoxFun, rm25LBox, concretePermuteSets)` cycling across all 4 blocks `0 → 1 → 2 → 3`
with 4 active S-boxes per round. -/
def marvinCounterexampleTrail :
    DiffTrail4 marvinSBoxFun
      (fun X ↦ xlsMatrixLBoxLayer rm25LBox (xlsCoordPermEquiv concretePermuteSets X))
      (fun X ↦ xlsMatrixLBoxLayer rm25LBox (xlsCoordPermEquiv concretePermuteSets X)) where
  x₀ := marvinFourColState 0 0
  y₀ := marvinFourColState 0 1
  x₁ := marvinFourColState 1 1
  y₁ := marvinFourColState 1 0
  x₂ := marvinFourColState 2 0
  y₂ := marvinFourColState 2 1
  x₃ := marvinFourColState 3 1
  y₃ := marvinFourColState 3 0
  sbox₀ blk c := by
    rw [xlsBundle_marvinFourColState, xlsBundle_marvinFourColState]
    by_cases h : blk = 0 ∧ c.val < 4
    · simp only [h, and_self, ↓reduceIte, piSingle_zero_eq, piSingle_one_eq]
      rw [marvinSBox_ddtCount_e0_e1]
      omega
    · simp only [h, ↓reduceIte]
      rw [ddtCount_zero_zero]
      omega
  lin₀ := (marvinLinearStep_fourCol 0 1).symm
  sbox₁ blk c := by
    rw [xlsBundle_marvinFourColState, xlsBundle_marvinFourColState]
    by_cases h : blk = 1 ∧ c.val < 4
    · simp only [h, and_self, ↓reduceIte, piSingle_one_eq, piSingle_zero_eq]
      rw [marvinSBox_ddtCount_e1_e0]
      omega
    · simp only [h, ↓reduceIte]
      rw [ddtCount_zero_zero]
      omega
  lin₁ := (marvinLinearStep_fourCol 1 0).symm
  sbox₂ blk c := by
    rw [xlsBundle_marvinFourColState, xlsBundle_marvinFourColState]
    by_cases h : blk = 2 ∧ c.val < 4
    · simp only [h, and_self, ↓reduceIte, piSingle_zero_eq, piSingle_one_eq]
      rw [marvinSBox_ddtCount_e0_e1]
      omega
    · simp only [h, ↓reduceIte]
      rw [ddtCount_zero_zero]
      omega
  lin₂ := (marvinLinearStep_fourCol 2 1).symm
  sbox₃ blk c := by
    rw [xlsBundle_marvinFourColState, xlsBundle_marvinFourColState]
    by_cases h : blk = 3 ∧ c.val < 4
    · simp only [h, and_self, ↓reduceIte, piSingle_one_eq, piSingle_zero_eq]
      rw [marvinSBox_ddtCount_e1_e0]
      omega
    · simp only [h, ↓reduceIte]
      rw [ddtCount_zero_zero]
      omega
  nontrivial := by
    intro h0
    have h1 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [marvinFourColState] at h1

/-- Exact active S-box count of `marvinCounterexampleTrail`: `16` (strictly less than `40`). -/
theorem marvinCounterexampleTrail_activeSBoxes :
    marvinCounterexampleTrail.activeSBoxes = 16 := by
  rw [DiffTrail4.activeSBoxes_eq]
  change bundleWeight (marvinFourColState 0 0) + bundleWeight (marvinFourColState 1 1) +
      bundleWeight (marvinFourColState 2 0) + bundleWeight (marvinFourColState 3 1) = 16
  rw [bundleWeight_marvinFourColState, bundleWeight_marvinFourColState,
    bundleWeight_marvinFourColState, bundleWeight_marvinFourColState]

/-- Exact four-round differential characteristic probability of `marvinCounterexampleTrail`:
`2⁻²⁴` (strictly greater than `2⁻⁸⁰`). -/
theorem marvinCounterexampleTrail_charProb :
    marvinCounterexampleTrail.charProb = (2 : ℝ) ^ (-24 : ℤ) := by
  rw [DiffTrail4.charProb_eq]
  change layerDiffProb marvinSBoxFun (marvinFourColState 0 0) (marvinFourColState 0 1) *
      layerDiffProb marvinSBoxFun (marvinFourColState 1 1) (marvinFourColState 1 0) *
      layerDiffProb marvinSBoxFun (marvinFourColState 2 0) (marvinFourColState 2 1) *
      layerDiffProb marvinSBoxFun (marvinFourColState 3 1) (marvinFourColState 3 0) =
      (2 : ℝ) ^ (-24 : ℤ)
  rw [layerDiffProb_fourCol_0_to_1, layerDiffProb_fourCol_1_to_0,
    layerDiffProb_fourCol_0_to_1, layerDiffProb_fourCol_1_to_0]
  norm_num

/-- **Refutation of Marvin's 40-active-S-box and `2⁻⁸⁰` 4-round differential bounds
(`main.tex:294-303`)**:
there exist a genuine `16 × 16` symmetric involutive binary matrix `L` of exact branch number `8`
and a Set-preserving, all-4-block-spreading coordinate permutation `P` satisfying every text
specification in `main.tex:219-254`, such that four rounds `(L ∘ P ∘ S)⁴` with Algorithm 3's
`marvinSBoxFun` admit a nontrivial differential trail activating only `16 < 40` S-boxes with
characteristic probability `2⁻²⁴ > 2⁻⁸⁰`. -/
theorem exists_marvin_fourRound_trail_lt_forty :
    ∃ (L : Matrix (Fin 16) (Fin 16) (ZMod 2)) (P : Equiv.Perm (Fin 4 × Fin 4 × Fin 16))
      (T : DiffTrail4 marvinSBoxFun
        (fun X ↦ xlsMatrixLBoxLayer L (xlsCoordPermEquiv P X))
        (fun X ↦ xlsMatrixLBoxLayer L (xlsCoordPermEquiv P X))),
      L * L = 1 ∧ linearBranchNumber L.mulVec = 8 ∧
      (∀ blk dst : Fin 4, ∃ g : Fin 4,
        ∀ (r : Fin 4) (c : Fin 16), c.val / 4 = g.val → (P (blk, r, c)).1 = dst) ∧
      T.activeSBoxes = 16 ∧ T.activeSBoxes < 40 ∧
      T.charProb = (2 : ℝ) ^ (-24 : ℤ) ∧ (2 : ℝ) ^ (-80 : ℤ) < T.charProb := by
  refine ⟨rm25LBox, concretePermuteSets, marvinCounterexampleTrail,
    rm25LBox_involutive, rm25LBox_branchNumber_eq_eight,
    concretePermuteSets_spreads_all_blocks,
    marvinCounterexampleTrail_activeSBoxes,
    by rw [marvinCounterexampleTrail_activeSBoxes]; omega,
    marvinCounterexampleTrail_charProb,
    by rw [marvinCounterexampleTrail_charProb]; norm_num⟩

/-! ### 3. Unconditional non-degenerate joint-hypothesis non-vacuity witnesses -/

/-- The `4 × 4` binary off-diagonal matrix `J - I` (`[8, 4, 4]` extended Hamming diffusion). -/
def hamming4Matrix : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Off-diagonal block mixing `mix4Blocks X blk = ∑ blk' ≠ blk, X blk'` on 4-block states. -/
@[expose] def mix4Blocks {s l : ℕ} (X : XLSState 4 s l) : XLSState 4 s l :=
  fun blk ↦ ∑ blk' : Fin 4, if blk' = blk then 0 else X blk'

private lemma hamming4Matrix_involutive : hamming4Matrix * hamming4Matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma hamming4Matrix_branchNumber_ge_four :
    ∀ v : Fin 4 → ZMod 2, v ≠ 0 → 4 ≤ hammingNorm v + hammingNorm (hamming4Matrix.mulVec v) := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  intro v hv
  rcases hz (v 0) with h0 | h0 <;> rcases hz (v 1) with h1 | h1 <;>
    rcases hz (v 2) with h2 | h2 <;> rcases hz (v 3) with h3 | h3
  · exfalso; apply hv; funext i; fin_cases i <;> assumption
  all_goals
    have hv_eq : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
    rw [hv_eq, h0, h1, h2, h3]
    decide

private lemma mix4Blocks_zero {s l : ℕ} : mix4Blocks (0 : XLSState 4 s l) = 0 := by
  funext blk r c
  simp [mix4Blocks]

private lemma mix4Blocks_branchNumber_ge_four {s l : ℕ} :
    ∀ X : XLSState 4 s l, X ≠ 0 → 4 ≤ blockWeight X + blockWeight (mix4Blocks X) := by
  intro X hX
  let act : Finset (Fin 4) := Finset.univ.filter fun blk : Fin 4 ↦ X blk ≠ 0
  let outAct : Finset (Fin 4) := Finset.univ.filter fun blk : Fin 4 ↦ mix4Blocks X blk ≠ 0
  have hbwX : blockWeight X = act.card := blockWeight_eq_card X
  have hbwM : blockWeight (mix4Blocks X) = outAct.card := blockWeight_eq_card (mix4Blocks X)
  rw [hbwX, hbwM]
  let S : LSState s l := ∑ blk : Fin 4, X blk
  have hmix : ∀ blk : Fin 4, mix4Blocks X blk = S + X blk := by
    intro blk
    have hsplit : S = X blk + mix4Blocks X blk := by
      have h1 : S = X blk + ∑ blk' ∈ (Finset.univ.erase blk), X blk' :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ blk)).symm
      have h2 : mix4Blocks X blk = ∑ blk' ∈ (Finset.univ.erase blk), X blk' := by
        unfold mix4Blocks
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        congr 1
        ext blk'
        simp [and_comm]
      rw [h1, h2]
    calc
      mix4Blocks X blk = (X blk + X blk) + mix4Blocks X blk := by
        rw [lsState_add_self, zero_add]
      _ = (X blk + mix4Blocks X blk) + X blk := by abel
      _ = S + X blk := by rw [← hsplit]
  by_cases hS : S = 0
  · have hsub : act ⊆ outAct := by
      intro blk hblk
      simp only [act, outAct, Finset.mem_filter, Finset.mem_univ, true_and] at hblk ⊢
      rw [hmix blk, hS, zero_add]
      exact hblk
    have hcard_ne_one : act.card ≠ 1 := by
      intro hc1
      rcases Finset.card_eq_one.mp hc1 with ⟨blk₀, hblk₀⟩
      have hS_eq : S = X blk₀ := by
        have hsub' : S = ∑ blk ∈ act, X blk := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun blk _ hblk ↦ ?_
          simp only [act, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hblk
          exact hblk
        rw [hsub', hblk₀, Finset.sum_singleton]
      have hne0 : X blk₀ ≠ 0 := by
        have hmem : blk₀ ∈ act := by rw [hblk₀]; exact Finset.mem_singleton_self blk₀
        exact (Finset.mem_filter.mp hmem).2
      exact hne0 (hS_eq ▸ hS)
    have hpos : 0 < act.card := by
      rw [← hbwX, Nat.pos_iff_ne_zero]
      exact mt (blockWeight_eq_zero_iff X).mp hX
    have hge2 : 2 ≤ act.card := by omega
    have hle : act.card ≤ outAct.card := Finset.card_le_card hsub
    omega
  · have hcompl : Finset.univ \ act ⊆ outAct := by
      intro blk hblk
      simp only [act, outAct, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_not] at hblk ⊢
      rw [hmix blk, hblk, add_zero]
      exact hS
    have hle : (Finset.univ \ act).card ≤ outAct.card := Finset.card_le_card hcompl
    have hsdiff : (Finset.univ \ act).card = 4 - act.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hact_le : act.card ≤ 4 := by
      calc act.card ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
        _ = 4 := by simp
    omega

/-- **Joint non-vacuity of Marvin's standing hypotheses (`main.tex:187-254`)**:
unconditionally inhabits all sound component assumptions simultaneously on concrete non-degenerate
objects (`rm25LBox` symmetric involutive of branch number `8`, `concretePermuteSets` Set-preserving
and all-4-block-spreading, `marvinSBoxEquiv` bijective of algebraic degree `3` and linear
correlation `2⁻¹`, and an explicit involutive 4-bit S-box witnessing
`xlsEncryptEquiv_symm_of_involutive`). -/
theorem marvin_standing_hypotheses_nonvacuity :
    ∃ (L : Matrix (Fin 16) (Fin 16) (ZMod 2))
      (P : Equiv.Perm (Fin 4 × Fin 4 × Fin 16))
      (S_inv : Equiv.Perm (Fin 4 → ZMod 2)),
      Lᵀ = L ∧ L * L = 1 ∧ linearBranchNumber L.mulVec = 8 ∧
      (∀ blk dst : Fin 4, ∃ g : Fin 4,
        ∀ (r : Fin 4) (c : Fin 16), c.val / 4 = g.val → (P (blk, r, c)).1 = dst) ∧
      Function.Bijective marvinSBoxFun ∧
      sboxAlgebraicDegree marvinSBoxFun = 3 ∧
      maxLinearCorr marvinSBoxFun = (2 : ℝ) ^ (-1 : ℤ) ∧
      Function.Involutive S_inv ∧ S_inv ≠ Equiv.refl _ := by
  let S_inv : Equiv.Perm (Fin 4 → ZMod 2) :=
    { toFun := fun v ↦ ![v 1, v 0, v 3, v 2]
      invFun := fun v ↦ ![v 1, v 0, v 3, v 2]
      left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun v ↦ by funext i; fin_cases i <;> rfl }
  refine ⟨rm25LBox, concretePermuteSets, S_inv,
    rm25LBox_symmetric, rm25LBox_involutive, rm25LBox_branchNumber_eq_eight,
    concretePermuteSets_spreads_all_blocks,
    marvinSBoxFun_bijective, marvinSBox_algebraicDegree_eq_three,
    marvinSBox_maxLinearCorr_eq_half,
    fun v ↦ by funext i; fin_cases i <;> rfl,
    fun h ↦ by
      have hv := congrArg (fun e : Equiv.Perm (Fin 4 → ZMod 2) ↦ e ![1, 0, 0, 0]) h
      exact absurd (congrFun hv 0) (by decide)⟩

/-- **Joint non-vacuity of the Wide Trail Four-Round Propagation Theorem (`main.tex:285-290`)**:
constructs a concrete non-degenerate 4-block × 4-bundle × 4-bit cipher using `marvinSBoxFun`,
block-local `[8, 4, 4]` diffusion `hamming4Matrix`, and cross-block diffusion `mix4Blocks`,
jointly satisfying all hypotheses of `wideTrail_fourRound_diff_active_sboxes_ge` and
`wideTrail_fourRound_linear_active_sboxes_ge` with `B_θ = 4`, `blockBranchNumber Θ = 4`,
and exhibiting a concrete nontrivial `DiffTrail4` with `16 ≤ T.activeSBoxes`. -/
theorem wideTrail_fourRound_nonvacuity :
    ∃ (θ_blk : LSState 4 4 → LSState 4 4) (Θ : XLSState 4 4 4 → XLSState 4 4 4)
      (T : DiffTrail4 marvinSBoxFun (fun X blk ↦ θ_blk (X blk)) Θ),
      (∀ B : LSState 4 4, θ_blk B = 0 ↔ B = 0) ∧
      (∀ B : LSState 4 4, B ≠ 0 → 4 ≤ lsBundleWeight B + lsBundleWeight (θ_blk B)) ∧
      Θ 0 = 0 ∧
      4 ≤ blockBranchNumber Θ ∧
      16 ≤ T.activeSBoxes := by
  let θ_blk : LSState 4 4 → LSState 4 4 := lsLBoxLayer hamming4Matrix.mulVec
  have hθ_zero : ∀ B : LSState 4 4, θ_blk B = 0 ↔ B = 0 := by
    intro B
    constructor
    · intro h
      funext r
      have hr : hamming4Matrix.mulVec (B r) = 0 := congrFun h r
      have hmul := congrArg hamming4Matrix.mulVec hr
      rw [Matrix.mulVec_mulVec, hamming4Matrix_involutive, Matrix.one_mulVec, Matrix.mulVec_zero]
        at hmul
      exact hmul
    · rintro rfl
      funext r
      exact Matrix.mulVec_zero _
  have hθ_bn : ∀ B : LSState 4 4, B ≠ 0 → 4 ≤ lsBundleWeight B + lsBundleWeight (θ_blk B) :=
    lsLBoxLayer_bundleBranchNumber_ge hamming4Matrix.mulVec hamming4Matrix_branchNumber_ge_four
  have : Nontrivial (XLSState 4 4 4) :=
    ⟨⟨xlsUnitBit 0 0 0, 0, xlsUnitBit_ne_zero 0 0 0⟩⟩
  have hΘ_bn : 4 ≤ blockBranchNumber (mix4Blocks (s := 4) (l := 4)) := by
    rw [blockBranchNumber_eq]
    exact (le_branchNumber_iff blockWeight _).mpr mix4Blocks_branchNumber_ge_four
  -- Construct a concrete nontrivial 4-round trail using the weight-2 fixed vector ![1, 1, 0, 0]:
  let v2 : Fin 4 → ZMod 2 := ![1, 1, 0, 0]
  have hv2_fix : hamming4Matrix.mulVec v2 = v2 := by
    funext i; fin_cases i <;> decide
  let mkSt (r : Fin 4) : XLSState 4 4 4 :=
    fun blk r' c ↦ if (blk = 0 ∨ blk = 1) ∧ r' = r ∧ (c = 0 ∨ c = 1) then 1 else 0
  have hθ_mk : ∀ r : Fin 4, (fun blk ↦ θ_blk (mkSt r blk)) = mkSt r := by
    intro r
    funext blk r' c
    change (hamming4Matrix.mulVec (mkSt r blk r')) c = mkSt r blk r' c
    by_cases h : (blk = 0 ∨ blk = 1) ∧ r' = r
    · rcases h with ⟨hb, rfl⟩
      have hrow : mkSt r' blk r' = v2 := by
        funext j; fin_cases j <;> simp [mkSt, v2, hb]
      rw [hrow, hv2_fix]
    · have hrow : mkSt r blk r' = 0 := by
        funext j
        simp only [mkSt, Pi.zero_apply, ite_eq_right_iff]
        rintro ⟨h1, h2, _⟩
        exact absurd ⟨h1, h2⟩ h
      rw [hrow, Matrix.mulVec_zero]
  have hΘ_mk : ∀ r : Fin 4, mix4Blocks (mkSt r) = mkSt r := by
    have hsum4 : ∀ f : Fin 4 → ZMod 2, (∑ i : Fin 4, f i) = f 0 + f 1 + f 2 + f 3 := fun f ↦ by
      simp [Fin.sum_univ_succ, add_assoc]
    intro r
    funext blk r' c
    unfold mix4Blocks
    rw [Finset.sum_apply, Finset.sum_apply, hsum4]
    have hterm : ∀ b0 : Fin 4,
        (if b0 = blk then (0 : LSState 4 4) else mkSt r b0) r' c =
          if b0 = blk then 0 else mkSt r b0 r' c := fun b0 ↦ by
      split_ifs <;> rfl
    rw [hterm 0, hterm 1, hterm 2, hterm 3]
    by_cases hr : r' = r
    · subst hr
      simp only [mkSt, true_and]
      fin_cases blk <;> fin_cases c <;> decide
    · simp [mkSt, hr]
  have hsbox_01 : ∀ (blk c : Fin 4),
      0 < ddtCount marvinSBoxFun (xlsBundle (mkSt 0) blk c) (xlsBundle (mkSt 1) blk c) := by
    intro blk c
    by_cases h : (blk = 0 ∨ blk = 1) ∧ (c = 0 ∨ c = 1)
    · have hb0 : xlsBundle (mkSt 0) blk c = ![1, 0, 0, 0] := by
        funext r'; fin_cases r' <;> simp [xlsBundle_apply, mkSt, h]
      have hb1 : xlsBundle (mkSt 1) blk c = ![0, 1, 0, 0] := by
        funext r'; fin_cases r' <;> simp [xlsBundle_apply, mkSt, h]
      rw [hb0, hb1, marvinSBox_ddtCount_e0_e1]
      omega
    · have hb0 : xlsBundle (mkSt 0) blk c = 0 := by
        funext r'
        simp only [xlsBundle_apply, mkSt, Pi.zero_apply, ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩; exact absurd ⟨h1, h3⟩ h
      have hb1 : xlsBundle (mkSt 1) blk c = 0 := by
        funext r'
        simp only [xlsBundle_apply, mkSt, Pi.zero_apply, ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩; exact absurd ⟨h1, h3⟩ h
      rw [hb0, hb1, ddtCount_zero_zero]
      omega
  have hsbox_10 : ∀ (blk c : Fin 4),
      0 < ddtCount marvinSBoxFun (xlsBundle (mkSt 1) blk c) (xlsBundle (mkSt 0) blk c) := by
    intro blk c
    by_cases h : (blk = 0 ∨ blk = 1) ∧ (c = 0 ∨ c = 1)
    · have hb1 : xlsBundle (mkSt 1) blk c = ![0, 1, 0, 0] := by
        funext r'; fin_cases r' <;> simp [xlsBundle_apply, mkSt, h]
      have hb0 : xlsBundle (mkSt 0) blk c = ![1, 0, 0, 0] := by
        funext r'; fin_cases r' <;> simp [xlsBundle_apply, mkSt, h]
      rw [hb1, hb0, marvinSBox_ddtCount_e1_e0]
      omega
    · have hb1 : xlsBundle (mkSt 1) blk c = 0 := by
        funext r'
        simp only [xlsBundle_apply, mkSt, Pi.zero_apply, ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩; exact absurd ⟨h1, h3⟩ h
      have hb0 : xlsBundle (mkSt 0) blk c = 0 := by
        funext r'
        simp only [xlsBundle_apply, mkSt, Pi.zero_apply, ite_eq_right_iff]
        rintro ⟨h1, _, h3⟩; exact absurd ⟨h1, h3⟩ h
      rw [hb1, hb0, ddtCount_zero_zero]
      omega
  let T : DiffTrail4 marvinSBoxFun (fun X blk ↦ θ_blk (X blk)) mix4Blocks :=
    { x₀ := mkSt 0
      y₀ := mkSt 1
      x₁ := mkSt 1
      y₁ := mkSt 0
      x₂ := mkSt 0
      y₂ := mkSt 1
      x₃ := mkSt 1
      y₃ := mkSt 0
      sbox₀ := hsbox_01
      lin₀ := (hθ_mk 1).symm
      sbox₁ := hsbox_10
      lin₁ := (hΘ_mk 0).symm
      sbox₂ := hsbox_01
      lin₂ := (hθ_mk 1).symm
      sbox₃ := hsbox_10
      nontrivial := fun h0 ↦ by
        have h1 := congrFun (congrFun (congrFun h0 0) 0) 0
        simp [mkSt] at h1 }
  have hact := wideTrail_fourRound_diff_active_sboxes_ge marvinSBoxFun_bijective.injective
    hθ_zero hθ_bn T
  refine ⟨θ_blk, mix4Blocks, T, hθ_zero, hθ_bn, mix4Blocks_zero, hΘ_bn, ?_⟩
  have h16 : 16 ≤ 4 * blockBranchNumber (mix4Blocks (s := 4) (l := 4)) := by omega
  exact le_trans h16 hact

end Papers.arxiv_1806_07051
