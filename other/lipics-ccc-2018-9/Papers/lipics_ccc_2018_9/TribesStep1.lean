module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "Communication Complexity
   with Small Advantage", lipics-ccc-2018-9, DOI: https://doi.org/10.4230/LIPIcs.CCC.2018.9.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2018_9.Defs
import all Papers.lipics_ccc_2018_9.Defs
import all Papers.lipics_ccc_2018_9.TribesLowerBound
import Papers.lipics_ccc_2018_9.InfoCostBasics
import Papers.lipics_ccc_2018_9.GadgetReductions
import Papers.lipics_ccc_2018_9.SetIntersectionIC
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tribes Step 1 and Theorem 1 (§1.1, §2, §2.1)

This module completes Step 1 (§2.1) and Theorem 1 (§1.1, §2) of Thomas Watson's
*Communication Complexity with Small Advantage* (LIPIcs CCC 2018):

- `theorem_1_tribesThreeEq_lower`: $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}'_{\ell, m}) \ge
  \frac{1}{256} \varepsilon \ell m$ for $m \ge 2$ and $0 \le \varepsilon \le 1/2$.
- `theorem_1_lower`: $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{\ell, m}) \ge
  \frac{1}{1024} \varepsilon \ell m$ for $m \ge 2$ and $0 \le \varepsilon \le 1/2$.
- `theorem_1`: the matching two-sided bound $\frac{1}{1024} \varepsilon \ell m \le
  \mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{\ell, m}) \le 10 \varepsilon \ell m$ when
  $m \ge 2$, $0 \le \varepsilon \le 1/2$, and $\varepsilon \ell \ge 1$.
- `theorem_1_nonvacuity_witness`: concrete non-degenerate instantiation (`ℓ = 4, m = 6, ε = 1/4`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity InformationTheory

namespace Papers.lipics_ccc_2018_9

/-! ### Private `PMF` and Information-Theory Helpers -/

private lemma pmf_map_equiv_apply {α β : Type*} (P : PMF α) (e : α ≃ β) (b : β) :
    (P.map e) b = P (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; simp [show b ≠ e a from fun h ↦ ha (by simp [h])]

private lemma uniformFintype_map_equiv {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [pmf_map_equiv_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_congr e]

private lemma pmfProd_uniformFintype {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    pmfProd (PMF.uniformFintype α) (PMF.uniformFintype β) = PMF.uniformFintype (α × β) := by
  ext ⟨a, b⟩
  simp only [pmfProd_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

private lemma pmfProd_map_left {α₁ α₂ β : Type*} (P : PMF α₁) (Q : PMF β) (f : α₁ → α₂) :
    pmfProd (P.map f) Q = (pmfProd P Q).map (Prod.map f id) := by
  classical
  ext ⟨a₂, b⟩
  rw [pmfProd_apply, PMF.map_apply, PMF.map_apply, tsum_prod', ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a₁ ↦ ?_
  rw [tsum_eq_single b]
  · by_cases ha : a₂ = f a₁ <;> simp [ha, pmfProd_apply]
  · intro b' hb'; simp [Ne.symm hb']

private lemma pmfProd_map_prodCongr {α₁ α₂ β₁ β₂ : Type*}
    (P₁ : PMF α₁) (P₂ : PMF β₁) (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) :
    (pmfProd P₁ P₂).map (Equiv.prodCongr e₁ e₂) = pmfProd (P₁.map e₁) (P₂.map e₂) := by
  ext ⟨a₂, b₂⟩
  rw [pmf_map_equiv_apply, pmfProd_apply, pmfProd_apply, pmf_map_equiv_apply,
    pmf_map_equiv_apply]
  rfl

private lemma pmfProd_map_pair_apply {Ω₁ Ω₂ α β : Type*}
    (P₁ : PMF Ω₁) (P₂ : PMF Ω₂) (f : Ω₁ → α) (g : Ω₂ → β) (a : α) (b : β) :
    ((pmfProd P₁ P₂).map fun ω ↦ (f ω.1, g ω.2)) (a, b) = (P₁.map f) a * (P₂.map g) b := by
  classical
  simp only [PMF.map_apply]
  rw [tsum_prod']
  simp_rw [pmfProd_apply]
  have hsplit : ∀ ω₁ ω₂,
      (if (a, b) = (f ω₁, g ω₂) then P₁ ω₁ * P₂ ω₂ else 0) =
        (if a = f ω₁ then P₁ ω₁ else 0) * (if b = g ω₂ then P₂ ω₂ else 0) := by
    intro ω₁ ω₂; by_cases ha : a = f ω₁ <;> by_cases hb : b = g ω₂ <;> simp [ha, hb]
  simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private lemma condEntropyRVBits_map {Ω Ω' α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) :
    condEntropyRVBits (P.map φ) U V = condEntropyRVBits P (U ∘ φ) (V ∘ φ) := by
  simp only [condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (φ : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    condMutualInfoRVBits (P.map φ) U V W = condMutualInfoRVBits P (U ∘ φ) (V ∘ φ) (W ∘ φ) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl

private lemma condEntropyRVBits_comp_inj_left {Ω α α' β : Type*}
    [Fintype α] [Fintype α'] [Fintype β] (P : PMF Ω) {f : α → α'} (hf : Function.Injective f)
    (U : Ω → α) (V : Ω → β) :
    condEntropyRVBits P (f ∘ U) V = condEntropyRVBits P U V := by
  classical
  rw [condEntropyRVBits_def, condEntropyRVBits_def]; congr 1
  let q : PMF (α × β) := P.map fun ω ↦ (U ω, V ω)
  have hq' : (P.map fun ω ↦ ((f ∘ U) ω, V ω)) = q.map (Prod.map f id) :=
    (PMF.map_comp (fun ω ↦ (U ω, V ω)) P (Prod.map f id)).symm
  have hsnd : (q.map (Prod.map f id)).map Prod.snd = q.map Prod.snd :=
    PMF.map_comp (Prod.map f id) q Prod.snd
  rw [hq', pmfCondEntropyReal_def, pmfCondEntropyReal_def, hsnd]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hzero : ∀ a' ∈ (Finset.univ : Finset α'), a' ∉ Finset.univ.image f →
      ((q.map (Prod.map f id)) (a', b)).toReal *
        Real.log (((q.map Prod.snd) b).toReal / ((q.map (Prod.map f id)) (a', b)).toReal) = 0 := by
    intro a' _ ha'
    have hq0 : (q.map (Prod.map f id)) (a', b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; rintro ⟨a, b'⟩
      simp only [ite_eq_right_iff, Prod.map_apply, id_eq, Prod.mk.injEq]
      rintro ⟨h1, _⟩; exact False.elim (ha' (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, h1.symm⟩))
    simp [hq0]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) hzero,
    Finset.sum_image (fun _ _ _ _ hxy ↦ hf hxy)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hval : (q.map (Prod.map f id)) (f a, b) = q (a, b) := by
    rw [PMF.map_apply, tsum_eq_single (a, b)]; · simp
    · rintro ⟨a₁, b₁⟩ hne
      have hneq : (f a, b) ≠ (f a₁, b₁) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨ha, hb⟩; exact hne (Prod.ext (hf ha.symm) hb.symm)
      simp [hneq]
  rw [hval]

private lemma condMutualInfoRVBits_comp_inj_left {Ω α α' β γ : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype γ] (P : PMF Ω) {f : α → α'}
    (hf : Function.Injective f) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    condMutualInfoRVBits P (f ∘ U) V W = condMutualInfoRVBits P U V W := by
  rw [condMutualInfoRVBits_def, condMutualInfoRVBits_def, condEntropyRVBits_comp_inj_left P hf U W]
  exact congrArg (condEntropyRVBits P U W + condEntropyRVBits P V W - ·)
    (condEntropyRVBits_comp_inj_left P (hf.prodMap Function.injective_id)
      (fun ω ↦ (U ω, V ω)) W)

private lemma bind_map_pair_apply {ι Ω : Type*} (μ : PMF ι) (Q : ι → PMF Ω) (i : ι) (ω : Ω) :
    (μ.bind fun j ↦ (Q j).map fun ω' ↦ (j, ω')) (i, ω) = μ i * Q i ω := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single i]
  · congr 1; rw [tsum_eq_single ω]; · simp
    · intro ω' hω'; simp [Ne.symm hω']
  · intro j hj; rw [mul_eq_zero]; right; rw [tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hj]

private lemma condMutualInfoRVBits_bind_right_dep {ι Ω α β γ : Type*}
    [Fintype ι] [Fintype α] [Fintype β] [Fintype γ] (μ : PMF ι) (Q : ι → PMF Ω)
    (U : ι → Ω → α) (V : ι → Ω → β) (W : ι → Ω → γ) :
    condMutualInfoRVBits (μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω))
      (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ (p.1, W p.1 p.2)) =
      ∑ i : ι, (μ i).toReal * condMutualInfoRVBits (Q i) (U i) (V i) (W i) := by
  let M : PMF (ι × Ω) := μ.bind fun i ↦ (Q i).map fun ω ↦ (i, ω)
  let Q' : ι → PMF (ι × Ω) := fun i ↦ (Q i).map fun ω ↦ (i, ω)
  have hM : M.map (fun p ↦ (p.1, p)) = μ.bind fun i ↦ (Q' i).map fun p ↦ (i, p) := by
    classical
    ext ⟨i, j, ω⟩; rw [bind_map_pair_apply, PMF.map_apply]
    by_cases hij : i = j
    · subst hij; rw [tsum_eq_single (i, ω)]
      · simp only [↓reduceIte, M, Q', bind_map_pair_apply, PMF.map_apply]
        congr 1; rw [tsum_eq_single ω]; · simp
        · intro ω' hω'; simp [Ne.symm hω']
      · rintro ⟨j', ω'⟩ hne
        have hneq : (i, i, ω) ≠ (j', j', ω') := fun h ↦ hne (Prod.mk.inj h).2.symm
        simp [hneq]
    · have hR : Q' i (j, ω) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]; intro ω'; simp [Ne.symm hij]
      rw [hR, mul_zero, tsum_eq_zero_iff]; rintro ⟨j', ω'⟩
      have hneq : (i, j, ω) ≠ (j', j', ω') := fun h ↦ by
        rcases Prod.mk.inj h with ⟨h1, h2⟩; exact hij (h1.trans (Prod.mk.inj h2).1.symm)
      simp [hneq]
  have h := condMutualInfoRVBits_bind_right μ Q'
    (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ W p.1 p.2)
  rw [← hM, condMutualInfoRVBits_map] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ congrArg ((μ i).toReal * ·) ?_)
  exact condMutualInfoRVBits_map (Q i) (fun ω ↦ (i, ω))
    (fun p ↦ U p.1 p.2) (fun p ↦ V p.1 p.2) (fun p ↦ W p.1 p.2)

private lemma condMutualInfoRVBits_pmfProd_indep_left {Ω₁ Ω₂ α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P₁ : PMF Ω₁) (P₂ : PMF Ω₂)
    (U : Ω₁ → α) (V : Ω₂ → β) (W : Ω₂ → γ) :
    condMutualInfoRVBits (pmfProd P₁ P₂) (fun ω ↦ U ω.1) (fun ω ↦ V ω.2) (fun ω ↦ W ω.2) = 0 := by
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro x y w
  let e₁ : α × (β × γ) ≃ α × β × γ :=
    { toFun := fun p ↦ (p.1, p.2.1, p.2.2), invFun := fun p ↦ (p.1, (p.2.1, p.2.2)),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h12 : ((pmfProd P₁ P₂).map fun ω ↦ (U ω.1, V ω.2, W ω.2)) (x, y, w) =
      (P₁.map U) x * (P₂.map fun ω₂ ↦ (V ω₂, W ω₂)) (y, w) := by
    have hcomp : (fun ω : Ω₁ × Ω₂ ↦ (U ω.1, V ω.2, W ω.2)) =
        e₁ ∘ fun ω ↦ (U ω.1, (V ω.2, W ω.2)) := rfl
    rw [hcomp, ← PMF.map_comp,
      pmf_map_equiv_apply ((pmfProd P₁ P₂).map fun ω ↦ (U ω.1, (V ω.2, W ω.2))) e₁ (x, y, w)]
    exact pmfProd_map_pair_apply P₁ P₂ U (fun ω₂ ↦ (V ω₂, W ω₂)) x (y, w)
  have hw : ((pmfProd P₁ P₂).map fun ω ↦ W ω.2) w = (P₂.map W) w := by
    have hcomp : (fun ω : Ω₁ × Ω₂ ↦ W ω.2) = W ∘ Prod.snd := rfl
    rw [hcomp, ← PMF.map_comp, pmfProd_map_snd]
  have huw : ((pmfProd P₁ P₂).map fun ω ↦ (U ω.1, W ω.2)) (x, w) = (P₁.map U) x * (P₂.map W) w :=
    pmfProd_map_pair_apply P₁ P₂ U W x w
  have hvw : ((pmfProd P₁ P₂).map fun ω ↦ (V ω.2, W ω.2)) (y, w) =
      (P₂.map fun ω₂ ↦ (V ω₂, W ω₂)) (y, w) := by
    have hcomp : (fun ω : Ω₁ × Ω₂ ↦ (V ω.2, W ω.2)) = (fun ω₂ ↦ (V ω₂, W ω₂)) ∘ Prod.snd := rfl
    rw [hcomp, ← PMF.map_comp, pmfProd_map_snd]
  rw [h12, hw, huw, hvw]; ring

/-! ### Alice Dispatch Tree -/

private lemma commTree_leafIndex_restrict {X Y X' Y' Λ : Type*}
    (T : CommTree X Y Λ) (ιX : X' → X) (ιY : Y' → Y) (x' : X') (y' : Y') :
    (T.restrict ιX ιY).leafIndex x' y' =
      Fin.cast (T.numLeaves_restrict ιX ιY).symm (T.leafIndex (ιX x') (ιY y')) := by
  apply Fin.ext
  induction T with
  | leaf _ => rfl
  | alice d z o ihz iho =>
    simp only [CommTree.restrict_alice, CommTree.leafIndex_alice, Function.comp_apply]
    by_cases h : d (ιX x') = true
    · simp only [h, ↓reduceIte, Fin.val_natAdd, CommTree.numLeaves_restrict]
      rw [Fin.val_cast] at iho
      exact congrArg (z.numLeaves + ·) iho
    · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h,
        ite_eq_right_iff.mpr fun ht ↦ absurd ht h, Fin.val_castAdd]
      rw [Fin.val_cast] at ihz
      exact ihz
  | bob d z o ihz iho =>
    simp only [CommTree.restrict_bob, CommTree.leafIndex_bob, Function.comp_apply]
    by_cases h : d (ιY y') = true
    · simp only [h, ↓reduceIte, Fin.val_natAdd, CommTree.numLeaves_restrict]
      rw [Fin.val_cast] at iho
      exact congrArg (z.numLeaves + ·) iho
    · rw [ite_eq_right_iff.mpr fun ht ↦ absurd ht h,
        ite_eq_right_iff.mpr fun ht ↦ absurd ht h, Fin.val_castAdd]
      rw [Fin.val_cast] at ihz
      exact ihz

private def aliceDispatchFrom {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) :
    ∀ (k : ℕ), k < n → CommTree (X × (Fin n × A)) (Y × B) Z
  | 0, hk => (T ⟨0, hk⟩).restrict (fun p ↦ (p.1, p.2.2)) id
  | k + 1, hk =>
    CommTree.alice (fun p ↦ decide (p.2.1.1 = k + 1))
      (aliceDispatchFrom hn T k (by omega))
      ((T ⟨k + 1, hk⟩).restrict (fun p ↦ (p.1, p.2.2)) id)

private def aliceDispatchTree {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) :
    CommTree (X × (Fin n × A)) (Y × B) Z :=
  aliceDispatchFrom hn T (n - 1) (Nat.sub_lt hn Nat.one_pos)

private lemma aliceDispatchFrom_reachLabel {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) (k : ℕ) (hk : k < n)
    (x : X) (r : Fin n) (hr : r.1 ≤ k) (a : A) (y : Y) (b : B) :
    (aliceDispatchFrom hn T k hk).reachLabel (x, (r, a)) (y, b) =
      (T r).reachLabel (x, a) (y, b) := by
  induction k with
  | zero =>
    have hr0 : r = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr); subst hr0; simp [aliceDispatchFrom]
  | succ k ih =>
    rw [aliceDispatchFrom, CommTree.reachLabel_alice]
    by_cases heq : r.1 = k + 1
    · have hrk : r = ⟨k + 1, hk⟩ := Fin.ext heq; subst hrk; simp
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih (by omega) (by omega)

private lemma aliceDispatchTree_reachLabel {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z)
    (x : X) (r : Fin n) (a : A) (y : Y) (b : B) :
    (aliceDispatchTree hn T).reachLabel (x, (r, a)) (y, b) =
      (T r).reachLabel (x, a) (y, b) :=
  aliceDispatchFrom_reachLabel hn T (n - 1) (Nat.sub_lt hn Nat.one_pos) x r
    (Nat.le_pred_of_lt r.2) a y b

private def dispatchEmbedFrom {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) :
    ∀ (k : ℕ) (hk : k < n) (r : Fin n), r.1 ≤ k → Fin (T r).numLeaves →
      Fin (aliceDispatchFrom hn T k hk).numLeaves
  | 0, hk, r, hr, idx =>
    let h0 : r = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr)
    Fin.cast ((T ⟨0, hk⟩).numLeaves_restrict _ _).symm
      (Fin.cast (congrArg (fun u ↦ (T u).numLeaves) h0) idx)
  | k + 1, hk, r, hr, idx =>
    if heq : r.1 = k + 1 then
      let hk1 : r = ⟨k + 1, hk⟩ := Fin.ext heq
      Fin.natAdd (aliceDispatchFrom hn T k (by omega)).numLeaves
        (Fin.cast ((T ⟨k + 1, hk⟩).numLeaves_restrict _ _).symm
          (Fin.cast (congrArg (fun u ↦ (T u).numLeaves) hk1) idx))
    else
      Fin.castAdd
        ((T ⟨k + 1, hk⟩).restrict (fun p : X × (Fin n × A) ↦ (p.1, p.2.2)) id).numLeaves
        (dispatchEmbedFrom hn T k (by omega) r (by omega) idx)

private def dispatchEmbed {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z)
    (p : Σ r : Fin n, Fin (T r).numLeaves) :
    Fin (aliceDispatchTree hn T).numLeaves :=
  dispatchEmbedFrom hn T (n - 1) (Nat.sub_lt hn Nat.one_pos) p.1 (Nat.le_pred_of_lt p.1.2) p.2

private lemma dispatchEmbedFrom_leafIndex {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) (k : ℕ) (hk : k < n)
    (x : X) (r : Fin n) (hr : r.1 ≤ k) (a : A) (y : Y) (b : B) :
    (aliceDispatchFrom hn T k hk).leafIndex (x, (r, a)) (y, b) =
      dispatchEmbedFrom hn T k hk r hr ((T r).leafIndex (x, a) (y, b)) := by
  induction k with
  | zero =>
    have hr0 : r = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr); subst hr0
    simp only [aliceDispatchFrom, dispatchEmbedFrom, Fin.cast_refl]
    exact commTree_leafIndex_restrict (T ⟨0, hk⟩) _ _ _ _
  | succ k ih =>
    simp only [aliceDispatchFrom, CommTree.leafIndex_alice, dispatchEmbedFrom]
    by_cases heq : r.1 = k + 1
    · have hrk : r = ⟨k + 1, hk⟩ := Fin.ext heq; subst hrk
      simp only [↓reduceIte, decide_true, ↓reduceDIte, Fin.cast_refl]
      congr 1; exact commTree_leafIndex_restrict (T ⟨k + 1, hk⟩) _ _ _ _
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      congr 1; exact ih (by omega) (by omega)

private lemma dispatchEmbedFrom_inj {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) (k : ℕ) (hk : k < n)
    (r₁ r₂ : Fin n) (hr₁ : r₁.1 ≤ k) (hr₂ : r₂.1 ≤ k)
    (idx₁ : Fin (T r₁).numLeaves) (idx₂ : Fin (T r₂).numLeaves)
    (heq : dispatchEmbedFrom hn T k hk r₁ hr₁ idx₁ =
      dispatchEmbedFrom hn T k hk r₂ hr₂ idx₂) :
    (⟨r₁, idx₁⟩ : Σ r : Fin n, Fin (T r).numLeaves) = ⟨r₂, idx₂⟩ := by
  induction k with
  | zero =>
    have hr1 : r₁ = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr₁)
    have hr2 : r₂ = ⟨0, hk⟩ := Fin.ext (Nat.le_zero.mp hr₂)
    subst hr1 hr2
    have hv := congrArg Fin.val heq
    simp only [dispatchEmbedFrom] at hv
    have hidx : idx₁ = idx₂ := Fin.ext hv; subst hidx; rfl
  | succ k ih =>
    have hv := congrArg Fin.val heq
    by_cases h1 : r₁.1 = k + 1 <;> by_cases h2 : r₂.1 = k + 1
    · have hr1 : r₁ = ⟨k + 1, hk⟩ := Fin.ext h1
      have hr2 : r₂ = ⟨k + 1, hk⟩ := Fin.ext h2
      subst hr1 hr2
      simp only [dispatchEmbedFrom, ↓reduceDIte, Fin.val_natAdd, Fin.val_cast,
        Nat.add_left_cancel_iff] at hv
      have hidx : idx₁ = idx₂ := Fin.ext hv; subst hidx; rfl
    · have hge : (aliceDispatchFrom hn T k (by omega)).numLeaves ≤
          (dispatchEmbedFrom hn T (k + 1) hk r₁ hr₁ idx₁).1 := by
        simp only [dispatchEmbedFrom, h1, ↓reduceDIte, Fin.val_natAdd]; omega
      have hlt : (dispatchEmbedFrom hn T (k + 1) hk r₂ hr₂ idx₂).1 <
          (aliceDispatchFrom hn T k (by omega)).numLeaves := by
        simp only [dispatchEmbedFrom, h2, ↓reduceDIte, Fin.val_castAdd]
        exact (dispatchEmbedFrom hn T k (by omega) r₂ (by omega) idx₂).2
      omega
    · have hlt : (dispatchEmbedFrom hn T (k + 1) hk r₁ hr₁ idx₁).1 <
          (aliceDispatchFrom hn T k (by omega)).numLeaves := by
        simp only [dispatchEmbedFrom, h1, ↓reduceDIte, Fin.val_castAdd]
        exact (dispatchEmbedFrom hn T k (by omega) r₁ (by omega) idx₁).2
      have hge : (aliceDispatchFrom hn T k (by omega)).numLeaves ≤
          (dispatchEmbedFrom hn T (k + 1) hk r₂ hr₂ idx₂).1 := by
        simp only [dispatchEmbedFrom, h2, ↓reduceDIte, Fin.val_natAdd]; omega
      omega
    · simp only [dispatchEmbedFrom, h1, h2, ↓reduceDIte, Fin.val_castAdd] at hv
      exact ih (by omega) (by omega) (by omega) (Fin.ext hv)

private lemma dispatchEmbed_leafIndex {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z)
    (x : X) (r : Fin n) (a : A) (y : Y) (b : B) :
    (aliceDispatchTree hn T).leafIndex (x, (r, a)) (y, b) =
      dispatchEmbed hn T ⟨r, (T r).leafIndex (x, a) (y, b)⟩ :=
  dispatchEmbedFrom_leafIndex hn T (n - 1) (Nat.sub_lt hn Nat.one_pos) x r
    (Nat.le_pred_of_lt r.2) a y b

private lemma dispatchEmbed_inj {X Y A B Z : Type*} {n : ℕ} (hn : 0 < n)
    (T : Fin n → CommTree (X × A) (Y × B) Z) :
    Function.Injective (dispatchEmbed hn T) := by
  rintro ⟨r₁, idx₁⟩ ⟨r₂, idx₂⟩ h
  exact dispatchEmbedFrom_inj hn T (n - 1) (Nat.sub_lt hn Nat.one_pos) r₁ r₂
    (Nat.le_pred_of_lt r₁.2) (Nat.le_pred_of_lt r₂.2) idx₁ idx₂ h

/-! ### Step 1 Embedding and Averaging (§2.1) -/

private lemma window0_fst_ne_snd (w : Fin 6) (b₁ b₂ : Bool) :
    (window0 w b₁).1 ≠ (window0 w b₂).2 := by
  fin_cases w <;> cases b₁ <;> cases b₂ <;> decide

private lemma window0_fst_eq_of_lt {w : Fin 6} (hw : w.1 < 3) (b₁ b₂ : Bool) :
    (window0 w b₁).1 = (window0 w b₂).1 := by
  fin_cases w <;> cases b₁ <;> cases b₂ <;> simp_all [window0]

private lemma window0_snd_eq_of_ge {w : Fin 6} (hw : ¬ w.1 < 3) (b₁ b₂ : Bool) :
    (window0 w b₁).2 = (window0 w b₂).2 := by
  fin_cases w <;> cases b₁ <;> cases b₂ <;> simp_all [window0]

private abbrev PairLT (m : ℕ) : Type := { p : Fin m × Fin m // p.1 < p.2 }

private abbrev OuterChoice (ℓ m : ℕ) : Type :=
  Fin ℓ × PairLT m × (Fin ℓ → Fin m) × (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6)

private abbrev BitsMat (ℓ m : ℕ) : Type := Fin ℓ → Fin m → Bool

private abbrev CoinSpace {X Y Z : Type*} (P : RandCommProtocol X Y Z) : Type :=
  Fin P.nPub × Fin P.nAlice × Fin P.nBob

private def embX {ℓ m : ℕ} (θ : OuterChoice ℓ m)
    (x : Fin 2 → Fin 3) (bitsA : BitsMat ℓ m) : Fin ℓ → Fin m → Fin 3 :=
  fun i' j' ↦
    if i' = θ.1 then
      if j' = θ.2.1.1.1 then x 0
      else if j' = θ.2.1.1.2 then x 1
      else (window0 (θ.2.2.2.2 i' j') (bitsA i' j')).1
    else
      if j' = θ.2.2.1 i' then (window1 (θ.2.2.2.1 i')).1
      else (window0 (θ.2.2.2.2 i' j') (bitsA i' j')).1

private def embY {ℓ m : ℕ} (θ : OuterChoice ℓ m)
    (y : Fin 2 → Fin 3) (bitsB : BitsMat ℓ m) : Fin ℓ → Fin m → Fin 3 :=
  fun i' j' ↦
    if i' = θ.1 then
      if j' = θ.2.1.1.1 then y 0
      else if j' = θ.2.1.1.2 then y 1
      else (window0 (θ.2.2.2.2 i' j') (bitsB i' j')).2
    else
      if j' = θ.2.2.1 i' then (window1 (θ.2.2.2.1 i')).2
      else (window0 (θ.2.2.2.2 i' j') (bitsB i' j')).2

private lemma tribesThreeEq_emb_eval {ℓ m : ℕ} (θ : OuterChoice ℓ m)
    (x y : Fin 2 → Fin 3) (bitsA bitsB : BitsMat ℓ m) :
    (tribesThreeEq ℓ m).eval (embX θ x bitsA, embY θ y bitsB) = orTwoThreeEq.eval (x, y) := by
  rw [tribesThreeEq_eval, orTwoThreeEq_eval, decide_eq_decide]
  constructor
  · intro hall
    obtain ⟨j', hj'⟩ := hall θ.1
    dsimp only [embX, embY] at hj'; simp only [↓reduceIte] at hj'
    by_cases hja : j' = θ.2.1.1.1
    · simp only [hja, ↓reduceIte] at hj'; exact Or.inl hj'
    · by_cases hjb : j' = θ.2.1.1.2
      · have hne : θ.2.1.1.2 ≠ θ.2.1.1.1 := ne_of_gt θ.2.1.2
        rw [hjb] at hj'; simp only [hne, ↓reduceIte] at hj'; exact Or.inr hj'
      · simp only [hja, hjb, ↓reduceIte] at hj'; exact absurd hj' (window0_fst_ne_snd _ _ _)
  · intro hor i'
    by_cases hi : i' = θ.1
    · subst hi
      rcases hor with h0 | h1
      · exact ⟨θ.2.1.1.1, by simp [embX, embY, h0]⟩
      · have hne : θ.2.1.1.2 ≠ θ.2.1.1.1 := ne_of_gt θ.2.1.2
        exact ⟨θ.2.1.1.2, by simp [embX, embY, hne, h1]⟩
    · exact ⟨θ.2.2.1 i', by simp [embX, embY, hi, window1]⟩

private def embProtocol {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) :
    PrivateCoinProtocol (Fin 2 → Fin 3) (Fin 2 → Fin 3) Bool :=
  let eA := Fintype.equivFin (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)
  let eB := Fintype.equivFin (Fin P.nBob × BitsMat ℓ m)
  { nAlice := Fintype.card (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)
    nAlice_pos := by
      have : Nonempty (Fin P.nPub) := ⟨⟨0, P.nPub_pos⟩⟩
      have : Nonempty (Fin P.nAlice) := ⟨⟨0, P.nAlice_pos⟩⟩
      exact Fintype.card_pos
    aliceDist := (pmfProd P.pubDist (pmfProd P.aliceDist (PMF.uniformFintype _))).map eA
    nBob := Fintype.card (Fin P.nBob × BitsMat ℓ m)
    nBob_pos := by
      have : Nonempty (Fin P.nBob) := ⟨⟨0, P.nBob_pos⟩⟩
      exact Fintype.card_pos
    bobDist := (pmfProd P.bobDist (PMF.uniformFintype _)).map eB
    tree := (aliceDispatchTree P.nPub_pos P.tree).restrict
      (fun p ↦ (embX θ p.1 (eA.symm p.2).2.2, ((eA.symm p.2).1, (eA.symm p.2).2.1)))
      (fun q ↦ (embY θ q.1 (eB.symm q.2).2, (eB.symm q.2).1)) }

private lemma embProtocol_aliceDist_apply {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) (u : Fin P.nPub × Fin P.nAlice × BitsMat ℓ m) :
    (embProtocol P θ).aliceDist (Fintype.equivFin _ u) =
      P.pubDist u.1 * (P.aliceDist u.2.1 * PMF.uniformFintype (BitsMat ℓ m) u.2.2) := by
  let D : PMF (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m) :=
    pmfProd P.pubDist (pmfProd P.aliceDist (PMF.uniformFintype _))
  change (D.map (Fintype.equivFin _) (Fintype.equivFin _ u)) = _
  rw [pmf_map_equiv_apply, Equiv.symm_apply_apply]
  dsimp only [D]
  rw [pmfProd_apply, pmfProd_apply]

private lemma embProtocol_bobDist_apply {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) (v : Fin P.nBob × BitsMat ℓ m) :
    (embProtocol P θ).bobDist (Fintype.equivFin _ v) =
      P.bobDist v.1 * PMF.uniformFintype (BitsMat ℓ m) v.2 := by
  let D : PMF (Fin P.nBob × BitsMat ℓ m) := pmfProd P.bobDist (PMF.uniformFintype _)
  change (D.map (Fintype.equivFin _) (Fintype.equivFin _ v)) = _
  rw [pmf_map_equiv_apply, Equiv.symm_apply_apply]
  exact pmfProd_apply P.bobDist (PMF.uniformFintype _) v.1 v.2

private lemma embProtocol_tree_reachLabel {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) (x y : Fin 2 → Fin 3)
    (u : Fin P.nPub × Fin P.nAlice × BitsMat ℓ m) (v : Fin P.nBob × BitsMat ℓ m) :
    (embProtocol P θ).tree.reachLabel (x, Fintype.equivFin _ u) (y, Fintype.equivFin _ v) =
      (P.tree u.1).reachLabel (embX θ x u.2.2, u.2.1) (embY θ y v.2, v.1) := by
  dsimp only [embProtocol]
  rw [CommTree.reachLabel_restrict, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact aliceDispatchTree_reachLabel P.nPub_pos P.tree _ u.1 u.2.1 _ v.1

private lemma embProtocol_tree_leafIndex {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) (x y : Fin 2 → Fin 3)
    (u : Fin P.nPub × Fin P.nAlice × BitsMat ℓ m) (v : Fin P.nBob × BitsMat ℓ m) :
    (embProtocol P θ).tree.leafIndex (x, Fintype.equivFin _ u) (y, Fintype.equivFin _ v) =
      Fin.cast ((aliceDispatchTree P.nPub_pos P.tree).numLeaves_restrict _ _).symm
        (dispatchEmbed P.nPub_pos P.tree
          (P.runTranscript ((embX θ x u.2.2, embY θ y v.2), (u.1, u.2.1, v.1)))) := by
  dsimp only [embProtocol]
  rw [commTree_leafIndex_restrict, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact congrArg (Fin.cast _) (dispatchEmbed_leafIndex P.nPub_pos P.tree _ u.1 u.2.1 _ v.1)

private lemma embProtocol_outputProb {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) (x y : Fin 2 → Fin 3) (z : Bool) :
    (embProtocol P θ).toRandCommProtocol.outputProb x y z =
      ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
        (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
          (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal *
          P.outputProb (embX θ x bitsA) (embY θ y bitsB) z := by
  rw [RandCommProtocol.outputProb_eq_sum]
  change ∑ _ : Fin 1, ∑ rA' : Fin (embProtocol P θ).nAlice, ∑ rB' : Fin (embProtocol P θ).nBob,
      (if (embProtocol P θ).tree.reachLabel (x, rA') (y, rB') = z then
        ((PMF.pure (0 : Fin 1)) 0).toReal *
          ((embProtocol P θ).aliceDist rA').toReal * ((embProtocol P θ).bobDist rB').toReal
      else 0) = _
  simp only [Fin.sum_univ_one, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
  change (∑ rA' : Fin (Fintype.card (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)),
      ∑ rB' : Fin (Fintype.card (Fin P.nBob × BitsMat ℓ m)),
        if (embProtocol P θ).tree.reachLabel (x, rA') (y, rB') = z then
          ((embProtocol P θ).aliceDist rA').toReal *
            ((embProtocol P θ).bobDist rB').toReal else 0) = _
  rw [← Equiv.sum_comp (Fintype.equivFin (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m))]
  simp_rw [← Equiv.sum_comp (Fintype.equivFin (Fin P.nBob × BitsMat ℓ m))]
  have hterm : ∀ (uA : Fin P.nPub × Fin P.nAlice × BitsMat ℓ m) (uB : Fin P.nBob × BitsMat ℓ m),
      (if (embProtocol P θ).tree.reachLabel
          (x, Fintype.equivFin _ uA) (y, Fintype.equivFin _ uB) = z then
        ((embProtocol P θ).aliceDist (Fintype.equivFin _ uA)).toReal *
          ((embProtocol P θ).bobDist (Fintype.equivFin _ uB)).toReal else 0) =
      (PMF.uniformFintype (BitsMat ℓ m) uA.2.2).toReal *
        (PMF.uniformFintype (BitsMat ℓ m) uB.2).toReal *
        (if (P.tree uA.1).reachLabel (embX θ x uA.2.2, uA.2.1) (embY θ y uB.2, uB.1) = z then
          (P.pubDist uA.1).toReal * (P.aliceDist uA.2.1).toReal * (P.bobDist uB.1).toReal
        else 0) := by
    intro ⟨rPub, rA, bitsA⟩ ⟨rB, bitsB⟩
    have hreach := embProtocol_tree_reachLabel P θ x y (rPub, rA, bitsA) (rB, bitsB)
    have hA := congrArg ENNReal.toReal (embProtocol_aliceDist_apply P θ (rPub, rA, bitsA))
    have hB := congrArg ENNReal.toReal (embProtocol_bobDist_apply P θ (rB, bitsB))
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at hA
    rw [ENNReal.toReal_mul] at hB
    rw [hreach, hA, hB]
    split_ifs <;> ring
  simp_rw [hterm, Fintype.sum_prod_type]
  calc ∑ rPub : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ bitsA : BitsMat ℓ m,
          ∑ rB : Fin P.nBob, ∑ bitsB : BitsMat ℓ m,
          (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
            (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal *
            (if (P.tree rPub).reachLabel (embX θ x bitsA, rA) (embY θ y bitsB, rB) = z then
              (P.pubDist rPub).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal else 0)
      = ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
          ∑ rPub : Fin P.nPub, ∑ rA : Fin P.nAlice, ∑ rB : Fin P.nBob,
            (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
              (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal *
              (if (P.tree rPub).reachLabel (embX θ x bitsA, rA) (embY θ y bitsB, rB) = z then
                (P.pubDist rPub).toReal * (P.aliceDist rA).toReal * (P.bobDist rB).toReal
              else 0) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.nAlice)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bitsA _ ↦ ?_
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin P.nBob)))]
        rw [Finset.sum_comm]
    _ = ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
          (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
            (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal *
            P.outputProb (embX θ x bitsA) (embY θ y bitsB) z := by
        refine Finset.sum_congr rfl fun bitsA _ ↦ Finset.sum_congr rfl fun bitsB _ ↦ ?_
        simp_rw [P.outputProb_eq_sum, Finset.mul_sum]

private lemma embProtocol_isCorrect {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    {ε : ℝ} (hP : P.IsCorrect (1 / 2 + ε) (tribesThreeEq ℓ m)) (θ : OuterChoice ℓ m) :
    (embProtocol P θ).toRandCommProtocol.IsCorrect (1 / 2 + ε) orTwoThreeEq := by
  rintro ⟨x, y⟩ _
  rw [embProtocol_outputProb]
  have hle : ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
      (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
        (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal * (1 / 2 + ε) ≤
      ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
        (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
          (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal *
          P.outputProb (embX θ x bitsA) (embY θ y bitsB) (orTwoThreeEq.eval (x, y)) := by
    refine Finset.sum_le_sum fun bitsA _ ↦ Finset.sum_le_sum fun bitsB _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    rw [← tribesThreeEq_emb_eval θ x y bitsA bitsB]
    exact hP (embX θ x bitsA, embY θ y bitsB) (by simp [tribesThreeEq_dom])
  have hsum1 : ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
      (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
        (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal * (1 / 2 + ε) = 1 / 2 + ε := by
    calc ∑ bitsA : BitsMat ℓ m, ∑ bitsB : BitsMat ℓ m,
          (PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
            (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal * (1 / 2 + ε)
        = ∑ bitsA : BitsMat ℓ m,
            ((PMF.uniformFintype (BitsMat ℓ m) bitsA).toReal *
              (∑ bitsB : BitsMat ℓ m, (PMF.uniformFintype (BitsMat ℓ m) bitsB).toReal)) *
              (1 / 2 + ε) := by
          refine Finset.sum_congr rfl fun bitsA _ ↦ ?_
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ = 1 / 2 + ε := by
          simp only [sum_pmf_toReal, mul_one]
          rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  exact hsum1.symm.trans_le hle

private def gadgetVecX (k : Fin 2) (w1 : Fin 3) (w0 : Fin 6) (b : Bool) : Fin 2 → Fin 3 :=
  fun c ↦ if c = k then (window0 w0 b).1 else w1

private def gadgetVecY (k : Fin 2) (w1 : Fin 3) (w0 : Fin 6) (b : Bool) : Fin 2 → Fin 3 :=
  fun c ↦ if c = k then (window0 w0 b).2 else w1

private abbrev InnerSpace (ℓ m : ℕ) {X Y Z : Type*} (P : RandCommProtocol X Y Z) : Type :=
  (Fin 2 × Fin 3 × Fin 6 × Bool) × BitsMat ℓ m × BitsMat ℓ m × CoinSpace P

private def innerPMF {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool) :
    PMF (InnerSpace ℓ m P) :=
  pmfProd (PMF.uniformFintype (Fin 2 × Fin 3 × Fin 6 × Bool))
    (pmfProd (PMF.uniformFintype (BitsMat ℓ m))
      (pmfProd (PMF.uniformFintype (BitsMat ℓ m)) P.coinPMF))

private lemma twoGadgetInfo_embProtocol {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (θ : OuterChoice ℓ m) :
    twoGadgetInfo (embProtocol P θ) =
      condMutualInfoRVBits (innerPMF P)
        (fun ω ↦ P.runTranscript
          ((embX θ (gadgetVecX ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2) ω.2.1,
            embY θ (gadgetVecY ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2) ω.2.2.1),
           ω.2.2.2))
        (fun ω ↦ ω.1.2.2.2)
        (fun ω ↦ (ω.1.1, ω.1.2.1, ω.1.2.2.1)) := by
  let eA := Fintype.equivFin (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)
  let eB := Fintype.equivFin (Fin P.nBob × BitsMat ℓ m)
  let φ : InnerSpace ℓ m P ≃
      (Fin 2 × Fin 3 × Fin 6 × Bool) ×
        (Fin (Fintype.card (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)) ×
         Fin (Fintype.card (Fin P.nBob × BitsMat ℓ m))) :=
    { toFun := fun ω ↦ (ω.1, (eA (ω.2.2.2.1, ω.2.2.2.2.1, ω.2.1), eB (ω.2.2.2.2.2, ω.2.2.1)))
      invFun := fun q ↦
        let a := eA.symm q.2.1; let b := eB.symm q.2.2
        (q.1, a.2.2, b.2, (a.1, a.2.1, b.1))
      left_inv := fun ⟨g, bitsA, bitsB, rPub, rA, rB⟩ ↦ by simp
      right_inv := fun ⟨g, rA', rB'⟩ ↦ by simp }
  have hmap : (innerPMF P).map φ =
      pmfProd (PMF.uniformFintype (Fin 2 × Fin 3 × Fin 6 × Bool))
        (pmfProd
          ((pmfProd P.pubDist (pmfProd P.aliceDist (PMF.uniformFintype (BitsMat ℓ m)))).map eA)
          ((pmfProd P.bobDist (PMF.uniformFintype (BitsMat ℓ m))).map eB)) := by
    ext ⟨g, rA', rB'⟩
    rw [pmf_map_equiv_apply, pmfProd_apply, pmfProd_apply]
    rcases hA_eq : eA.symm rA' with ⟨rPub, rA, bitsA⟩
    rcases hB_eq : eB.symm rB' with ⟨rB, bitsB⟩
    have hrA' : rA' = eA (rPub, rA, bitsA) := by rw [← hA_eq, Equiv.apply_symm_apply]
    have hrB' : rB' = eB (rB, bitsB) := by rw [← hB_eq, Equiv.apply_symm_apply]
    have hφsymm : φ.symm (g, rA', rB') = (g, bitsA, bitsB, (rPub, rA, rB)) := by
      simp [φ, hA_eq, hB_eq]
    rw [hφsymm]
    dsimp only [innerPMF]
    rw [pmfProd_apply, pmfProd_apply, pmfProd_apply, RandCommProtocol.coinPMF_eq,
      pmfProd_apply, pmfProd_apply, hrA', hrB', pmf_map_equiv_apply, Equiv.symm_apply_apply,
      pmf_map_equiv_apply, Equiv.symm_apply_apply, pmfProd_apply, pmfProd_apply, pmfProd_apply]
    ring
  have htwo_eq : twoGadgetInfo (embProtocol P θ) =
      condMutualInfoRVBits ((innerPMF P).map φ)
        (fun ω ↦ ((aliceDispatchTree P.nPub_pos P.tree).restrict
          (fun p ↦ (embX θ p.1 (eA.symm p.2).2.2, ((eA.symm p.2).1, (eA.symm p.2).2.1)))
          (fun q ↦ (embY θ q.1 (eB.symm q.2).2, (eB.symm q.2).1))).leafIndex
            (twoGadgetX ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2, ω.2.1)
            (twoGadgetY ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2, ω.2.2))
        (fun ω ↦ ω.1.2.2.2) (fun ω ↦ (ω.1.1, ω.1.2.1, ω.1.2.2.1)) := by
    rw [hmap]; rfl
  rw [htwo_eq, condMutualInfoRVBits_map]
  let Trest := (aliceDispatchTree P.nPub_pos P.tree).restrict
    (fun p : (Fin 2 → Fin 3) × Fin (Fintype.card (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)) ↦
      (embX θ p.1 (eA.symm p.2).2.2, ((eA.symm p.2).1, (eA.symm p.2).2.1)))
    (fun q : (Fin 2 → Fin 3) × Fin (Fintype.card (Fin P.nBob × BitsMat ℓ m)) ↦
      (embY θ q.1 (eB.symm q.2).2, (eB.symm q.2).1))
  let injLeaf : P.Transcript → Fin Trest.numLeaves :=
    Fin.cast ((aliceDispatchTree P.nPub_pos P.tree).numLeaves_restrict _ _).symm ∘
      dispatchEmbed P.nPub_pos P.tree
  have hinj : Function.Injective injLeaf :=
    (Fin.cast_injective _).comp (dispatchEmbed_inj P.nPub_pos P.tree)
  have hcomp : ((fun ω : (Fin 2 × Fin 3 × Fin 6 × Bool) ×
        (Fin (Fintype.card (Fin P.nPub × Fin P.nAlice × BitsMat ℓ m)) ×
         Fin (Fintype.card (Fin P.nBob × BitsMat ℓ m))) ↦
        Trest.leafIndex
          (twoGadgetX ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2, ω.2.1)
          (twoGadgetY ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2, ω.2.2)) ∘ φ) =
      injLeaf ∘ fun ω ↦ P.runTranscript
        ((embX θ (gadgetVecX ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2) ω.2.1,
          embY θ (gadgetVecY ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2) ω.2.2.1), ω.2.2.2) := by
    ext1 ω; dsimp only [Function.comp_apply, injLeaf, φ, Trest]
    exact embProtocol_tree_leafIndex P θ _ _ (ω.2.2.2.1, ω.2.2.2.2.1, ω.2.1)
      (ω.2.2.2.2.2, ω.2.2.1)
  rw [hcomp, condMutualInfoRVBits_comp_inj_left (innerPMF P) hinj]; rfl

/-! ### Re-indexing Bijection and Direct-Sum Reduction -/

private abbrev JIdx (ℓ m : ℕ) : Type :=
  Σ J : Fin ℓ → Fin m, Σ i : Fin ℓ, { col : Fin m // col ≠ J i }
private abbrev UnusedOuterM (m : ℕ) : Type := Fin m × Fin 3 × Fin 6
private abbrev RemCoins (ℓ m : ℕ) : Type := BitsMat ℓ m × Bool
private abbrev U1 (ℓ m : ℕ) : Type :=
  OuterChoice ℓ m × (Fin 2 × Fin 3 × Fin 6 × Bool) × BitsMat ℓ m × BitsMat ℓ m
private abbrev U2 (ℓ m : ℕ) : Type :=
  (JIdx ℓ m × UnusedOuterM m) × (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) ×
    BitsMat ℓ m × RemCoins ℓ m

private lemma jIdx_ext {ℓ m : ℕ} {J₁ J₂ : Fin ℓ → Fin m} (hJ : J₁ = J₂)
    {i : Fin ℓ} {c₁ : { c : Fin m // c ≠ J₁ i }} {c₂ : { c : Fin m // c ≠ J₂ i }}
    (hc : c₁.1 = c₂.1) : (⟨J₁, i, c₁⟩ : JIdx ℓ m) = ⟨J₂, i, c₂⟩ := by
  subst hJ; exact congrArg (fun c ↦ (⟨J₁, i, c⟩ : JIdx ℓ m)) (Subtype.ext hc)

private def outerEquiv {ℓ m : ℕ} :
    OuterChoice ℓ m × (Fin 2 × Fin 3 × Fin 6) ≃
      (JIdx ℓ m × UnusedOuterM m) × (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) where
  toFun p :=
    let i := p.1.1; let a := p.1.2.1.1.1; let b := p.1.2.1.1.2; let hab := p.1.2.1.2
    let Jother := p.1.2.2.1; let w1other := p.1.2.2.2.1; let w0other := p.1.2.2.2.2
    let k := p.2.1; let w1 := p.2.2.1; let w0 := p.2.2.2
    let col : Fin m := if k = 0 then a else b
    let ji : Fin m := if k = 0 then b else a
    have hcol : col ≠ ji := by
      dsimp only [col, ji]; split_ifs; · exact ne_of_lt hab
      · exact ne_of_gt hab
    let J : Fin ℓ → Fin m := Function.update Jother i ji
    have hcol' : col ≠ J i := by simpa [J] using hcol
    let W1 : Fin ℓ → Fin 3 := Function.update w1other i w1
    let W0 : Fin ℓ → Fin m → Fin 6 :=
      fun i' j' ↦ if (i', j') = (i, col) then w0 else w0other i' j'
    ((⟨J, i, ⟨col, hcol'⟩⟩, (Jother i, w1other i, w0other i col)), (W1, W0))
  invFun q :=
    let J := q.1.1.1; let i := q.1.1.2.1; let col := q.1.1.2.2.1; let hcol : col ≠ J i :=
      q.1.1.2.2.2
    let junused := q.1.2.1; let w1unused := q.1.2.2.1; let w0unused := q.1.2.2.2
    let W1 := q.2.1; let W0 := q.2.2
    let k : Fin 2 := if col < J i then 0 else 1
    let p : PairLT m :=
      if hlt : col < J i then ⟨(col, J i), hlt⟩
      else ⟨(J i, col), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hcol)⟩
    let Jother := Function.update J i junused
    let w1other := Function.update W1 i w1unused
    let w0other := fun i' j' ↦ if (i', j') = (i, col) then w0unused else W0 i' j'
    ((i, p, Jother, w1other, w0other), (k, W1 i, W0 i col))
  left_inv p := by
    rcases p with ⟨⟨i, ⟨⟨a, b⟩, hab⟩, Jother, w1other, w0other⟩, ⟨k, w1, w0⟩⟩
    dsimp only; fin_cases k
    · simp only [↓reduceIte, Function.update_self, Function.update_idem, Function.update_eq_self]
      refine Prod.ext (Prod.ext rfl (Prod.ext (Subtype.ext (by simp [hab]))
        (Prod.ext rfl (Prod.ext rfl ?_)))) (Prod.ext (by simp [hab]) (Prod.ext rfl rfl))
      ext i' j'; by_cases h : (i', j') = (i, a)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · simp [h]
    · have hnba : ¬ (b < a) := not_lt_of_gt hab
      simp only [↓reduceIte, Function.update_self, Function.update_idem, Function.update_eq_self]
      refine Prod.ext (Prod.ext rfl (Prod.ext (Subtype.ext (by simp [hnba]))
        (Prod.ext rfl (Prod.ext rfl ?_)))) (Prod.ext (by simp [hnba]) (Prod.ext rfl rfl))
      ext i' j'; by_cases h : (i', j') = (i, b)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · simp [h]
  right_inv q := by
    rcases q with ⟨⟨⟨J, i, ⟨col, hcol⟩⟩, ⟨junused, w1unused, w0unused⟩⟩, ⟨W1, W0⟩⟩
    dsimp only
    have hupd : Function.update (Function.update J i junused) i (J i) = J := by
      simp [Function.update_idem, Function.update_eq_self]
    have hw1 : Function.update (Function.update W1 i w1unused) i (W1 i) = W1 := by
      simp [Function.update_idem, Function.update_eq_self]
    have hw0 : (fun i' j' ↦ if (i', j') = (i, col) then W0 i col else
        if (i', j') = (i, col) then w0unused else W0 i' j') = W0 := by
      ext i' j'; by_cases h : (i', j') = (i, col)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · simp [h]
    have hbranch : ∀ (c : Fin m) (ji : Fin m), c = col → ji = J i →
        ∀ (hcj : c ≠ Function.update (Function.update J i junused) i ji i),
        (((⟨Function.update (Function.update J i junused) i ji, i, ⟨c, hcj⟩⟩ : JIdx ℓ m),
          (Function.update J i junused i, Function.update W1 i w1unused i,
            if (i, c) = (i, col) then w0unused else W0 i c)),
         (Function.update (Function.update W1 i w1unused) i (W1 i),
          fun i' j' ↦ if (i', j') = (i, c) then W0 i col
            else if (i', j') = (i, col) then w0unused else W0 i' j')) =
          ((⟨J, i, ⟨col, hcol⟩⟩, (junused, w1unused, w0unused)), (W1, W0)) := by
      rintro c ji rfl rfl hcj
      exact Prod.ext (Prod.ext (jIdx_ext hupd rfl) (by simp)) (Prod.ext hw1 hw0)
    by_cases hlt : col < J i
    · refine hbranch _ _ ?_ ?_ _ <;> simp [hlt]
    · refine hbranch _ _ ?_ ?_ _ <;> simp [hlt]

private def bitsEquiv {ℓ m : ℕ} (i : Fin ℓ) (col : Fin m) (W0 : Fin ℓ → Fin m → Fin 6) :
    Bool × BitsMat ℓ m × BitsMat ℓ m ≃ BitsMat ℓ m × RemCoins ℓ m where
  toFun p :=
    let bBit := p.1; let bitsA := p.2.1; let bitsB := p.2.2
    (fun i' j' ↦
        if (i', j') = (i, col) then bBit
        else if (W0 i' j').1 < 3 then bitsB i' j' else bitsA i' j',
     (fun i' j' ↦
        if (i', j') = (i, col) then bitsA i' j'
        else if (W0 i' j').1 < 3 then bitsA i' j' else bitsB i' j',
      bitsB i col))
  invFun q :=
    let B := q.1; let rem := q.2.1; let extra := q.2.2
    (B i col,
     fun i' j' ↦
        if (i', j') = (i, col) then rem i' j'
        else if (W0 i' j').1 < 3 then rem i' j' else B i' j',
     fun i' j' ↦
        if (i', j') = (i, col) then extra
        else if (W0 i' j').1 < 3 then B i' j' else rem i' j')
  left_inv p := by
    rcases p with ⟨bBit, bitsA, bitsB⟩; refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · ext i' j'; by_cases h : (i', j') = (i, col)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · by_cases hw : (W0 i' j').1 < 3 <;> simp [h, hw]
    · ext i' j'; by_cases h : (i', j') = (i, col)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · by_cases hw : (W0 i' j').1 < 3 <;> simp [h, hw]
  right_inv q := by
    rcases q with ⟨B, rem, extra⟩; refine Prod.ext ?_ (Prod.ext ?_ (by simp))
    · ext i' j'; by_cases h : (i', j') = (i, col)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · by_cases hw : (W0 i' j').1 < 3 <;> simp [h, hw]
    · ext i' j'; by_cases h : (i', j') = (i, col)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · by_cases hw : (W0 i' j').1 < 3 <;> simp [h, hw]

private def uEquiv {ℓ m : ℕ} : U1 ℓ m ≃ U2 ℓ m where
  toFun p :=
    let o := outerEquiv (p.1, (p.2.1.1, p.2.1.2.1, p.2.1.2.2.1))
    let b := bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2 (p.2.1.2.2.2, p.2.2.1, p.2.2.2)
    (o.1, o.2.1, o.2.2, b.1, b.2)
  invFun q :=
    let o := outerEquiv.symm (q.1, q.2.1, q.2.2.1)
    let b := (bitsEquiv q.1.1.2.1 q.1.1.2.2.1 q.2.2.1).symm (q.2.2.2.1, q.2.2.2.2)
    (o.1, (o.2.1, o.2.2.1, o.2.2.2, b.1), b.2.1, b.2.2)
  left_inv p := by
    rcases p with ⟨θ, ⟨k, w1, w0, bBit⟩, bitsA, bitsB⟩; dsimp only
    set o := outerEquiv (θ, (k, w1, w0))
    have ho : outerEquiv.symm o = (θ, (k, w1, w0)) := outerEquiv.left_inv (θ, (k, w1, w0))
    have hb : (bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2).symm
        (bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2 (bBit, bitsA, bitsB)) =
        (bBit, bitsA, bitsB) := (bitsEquiv _ _ _).left_inv _
    have hθ : (outerEquiv.symm o).1 = θ := congrArg Prod.fst ho
    have hk : (outerEquiv.symm o).2.1 = k := congrArg (fun x ↦ x.2.1) ho
    have hw1 : (outerEquiv.symm o).2.2.1 = w1 := congrArg (fun x ↦ x.2.2.1) ho
    have hw0 : (outerEquiv.symm o).2.2.2 = w0 := congrArg (fun x ↦ x.2.2.2) ho
    have hb1 : ((bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2).symm
        (bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2 (bBit, bitsA, bitsB))).1 = bBit :=
      congrArg Prod.fst hb
    have hb2 : ((bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2).symm
        (bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2 (bBit, bitsA, bitsB))).2.1 = bitsA :=
      congrArg (fun x ↦ x.2.1) hb
    have hb3 : ((bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2).symm
        (bitsEquiv o.1.1.2.1 o.1.1.2.2.1 o.2.2 (bBit, bitsA, bitsB))).2.2 = bitsB :=
      congrArg (fun x ↦ x.2.2) hb
    exact Prod.ext hθ (Prod.ext (Prod.ext hk (Prod.ext hw1 (Prod.ext hw0 hb1))) (Prod.ext hb2 hb3))
  right_inv q := by
    rcases q with ⟨ju, W1, W0, B, rem⟩; dsimp only
    set o := outerEquiv.symm (ju, W1, W0)
    have ho : outerEquiv o = (ju, W1, W0) := outerEquiv.right_inv (ju, W1, W0)
    have hju : (outerEquiv o).1 = ju := congrArg Prod.fst ho
    have hW1 : (outerEquiv o).2.1 = W1 := congrArg (fun x ↦ x.2.1) ho
    have hW0 : (outerEquiv o).2.2 = W0 := congrArg (fun x ↦ x.2.2) ho
    have hb := (bitsEquiv ju.1.2.1 ju.1.2.2.1 W0).right_inv (B, rem)
    have hb1 : (bitsEquiv (outerEquiv o).1.1.2.1 (outerEquiv o).1.1.2.2.1 (outerEquiv o).2.2
        ((bitsEquiv ju.1.2.1 ju.1.2.2.1 W0).symm (B, rem))).1 = B := by
      rw [hju, hW0]; exact congrArg Prod.fst hb
    have hb2 : (bitsEquiv (outerEquiv o).1.1.2.1 (outerEquiv o).1.1.2.2.1 (outerEquiv o).2.2
        ((bitsEquiv ju.1.2.1 ju.1.2.2.1 W0).symm (B, rem))).2 = rem := by
      rw [hju, hW0]; exact congrArg Prod.snd hb
    exact Prod.ext hju (Prod.ext hW1 (Prod.ext hW0 (Prod.ext hb1 hb2)))

private lemma bitsEquiv_apply_self {ℓ m : ℕ} (i : Fin ℓ) (col : Fin m)
    (W0 : Fin ℓ → Fin m → Fin 6) (x : Bool × BitsMat ℓ m × BitsMat ℓ m) :
    (bitsEquiv i col W0 x).1 i col = x.1 := by
  simp [bitsEquiv]

private lemma uEquiv_bit_at_col {ℓ m : ℕ} (p : U1 ℓ m) :
    (uEquiv p).2.2.2.1 (uEquiv p).1.1.2.1 (uEquiv p).1.1.2.2.1 = p.2.1.2.2.2 :=
  bitsEquiv_apply_self _ _ _ _

private def fullMatX {ℓ m : ℕ} (J : Fin ℓ → Fin m) (W1 : Fin ℓ → Fin 3)
    (W0 : Fin ℓ → Fin m → Fin 6) (B : BitsMat ℓ m) : Fin ℓ → Fin m → Fin 3 :=
  fun i' j' ↦ if j' = J i' then (window1 (W1 i')).1 else (window0 (W0 i' j') (B i' j')).1

private def fullMatY {ℓ m : ℕ} (J : Fin ℓ → Fin m) (W1 : Fin ℓ → Fin 3)
    (W0 : Fin ℓ → Fin m → Fin 6) (B : BitsMat ℓ m) : Fin ℓ → Fin m → Fin 3 :=
  fun i' j' ↦ if j' = J i' then (window1 (W1 i')).2 else (window0 (W0 i' j') (B i' j')).2

private lemma embX_eq_fullMatX {ℓ m : ℕ} (p : U1 ℓ m) :
    embX p.1 (gadgetVecX p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.1 =
      fullMatX (uEquiv p).1.1.1 (uEquiv p).2.1 (uEquiv p).2.2.1 (uEquiv p).2.2.2.1 := by
  rcases p with ⟨⟨i, ⟨⟨a, b⟩, hab⟩, Jother, w1other, w0other⟩, ⟨k, w1, w0, bBit⟩, bitsA, bitsB⟩
  ext i' j'; dsimp only [uEquiv, outerEquiv, bitsEquiv, embX, fullMatX, Equiv.coe_fn_mk]
  have hab' : a ≠ b := ne_of_lt hab
  by_cases hi : i' = i
  · subst hi; fin_cases k
    · by_cases hja : j' = a
      · simp [hja, hab', gadgetVecX]
      · by_cases hjb : j' = b
        · simp [hjb, hab'.symm, gadgetVecX, window1]
        · by_cases hw : (w0other i' j').1 < 3
          · simp [hja, hjb, hw, window0_fst_eq_of_lt hw (bitsA i' j') (bitsB i' j')]
          · simp [hja, hjb, hw]
    · by_cases hja : j' = a
      · simp [hja, gadgetVecX, window1]
      · by_cases hjb : j' = b
        · simp [hjb, hab'.symm, gadgetVecX]
        · by_cases hw : (w0other i' j').1 < 3
          · simp [hja, hjb, hw, window0_fst_eq_of_lt hw (bitsA i' j') (bitsB i' j')]
          · simp [hja, hjb, hw]
  · by_cases hj : j' = Jother i'
    · simp [hi, hj]
    · by_cases hw : (w0other i' j').1 < 3
      · simp [hi, hj, hw, window0_fst_eq_of_lt hw (bitsA i' j') (bitsB i' j')]
      · simp [hi, hj, hw]

private lemma embY_eq_fullMatY {ℓ m : ℕ} (p : U1 ℓ m) :
    embY p.1 (gadgetVecY p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.2 =
      fullMatY (uEquiv p).1.1.1 (uEquiv p).2.1 (uEquiv p).2.2.1 (uEquiv p).2.2.2.1 := by
  rcases p with ⟨⟨i, ⟨⟨a, b⟩, hab⟩, Jother, w1other, w0other⟩, ⟨k, w1, w0, bBit⟩, bitsA, bitsB⟩
  ext i' j'; dsimp only [uEquiv, outerEquiv, bitsEquiv, embY, fullMatY, Equiv.coe_fn_mk]
  have hab' : a ≠ b := ne_of_lt hab
  by_cases hi : i' = i
  · subst hi; fin_cases k
    · by_cases hja : j' = a
      · simp [hja, hab', gadgetVecY]
      · by_cases hjb : j' = b
        · simp [hjb, hab'.symm, gadgetVecY, window1]
        · by_cases hw : (w0other i' j').1 < 3
          · simp [hja, hjb, hw]
          · simp [hja, hjb, hw, window0_snd_eq_of_ge hw (bitsB i' j') (bitsA i' j')]
    · by_cases hja : j' = a
      · simp [hja, gadgetVecY, window1]
      · by_cases hjb : j' = b
        · simp [hjb, hab'.symm, gadgetVecY]
        · by_cases hw : (w0other i' j').1 < 3
          · simp [hja, hjb, hw]
          · simp [hja, hjb, hw, window0_snd_eq_of_ge hw (bitsB i' j') (bitsA i' j')]
  · by_cases hj : j' = Jother i'
    · simp [hi, hj]
    · by_cases hw : (w0other i' j').1 < 3
      · simp [hi, hj, hw]
      · simp [hi, hj, hw, window0_snd_eq_of_ge hw (bitsB i' j') (bitsA i' j')]

private abbrev Space2Main (ℓ m : ℕ) {X Y Z : Type*} (P : RandCommProtocol X Y Z) : Type :=
  (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) × BitsMat ℓ m × CoinSpace P

private def space2MainPMF {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool) :
    PMF (Space2Main ℓ m P) :=
  pmfProd (PMF.uniformFintype (Fin ℓ → Fin 3))
    (pmfProd (PMF.uniformFintype (Fin ℓ → Fin m → Fin 6))
      (pmfProd (PMF.uniformFintype (BitsMat ℓ m)) P.coinPMF))

private lemma avg_twoGadgetInfo_eq {ℓ m : ℕ} (hℓ : 0 < ℓ) (hm : 2 ≤ m)
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    [Nonempty (OuterChoice ℓ m)] [Nonempty (JIdx ℓ m)] :
    ∑ θ : OuterChoice ℓ m,
        (PMF.uniformFintype (OuterChoice ℓ m) θ).toReal * twoGadgetInfo (embProtocol P θ) =
      (Fintype.card (JIdx ℓ m) : ℝ)⁻¹ *
        ∑ x : JIdx ℓ m, condMutualInfoRVBits (space2MainPMF P)
          (fun ω ↦ P.runTranscript
            ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
          (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1)
          (fun ω ↦ (ω.1, ω.2.1)) := by
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (PairLT m) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩⟩
  have hneU1 : Nonempty (U1 ℓ m) := ⟨⟨Classical.arbitrary _, (0, 0, 0, false),
    fun _ _ ↦ false, fun _ _ ↦ false⟩⟩
  have hneU2 : Nonempty (U2 ℓ m) := ⟨uEquiv (Classical.arbitrary (U1 ℓ m))⟩
  let M1 := (PMF.uniformFintype (OuterChoice ℓ m)).bind fun θ ↦ (innerPMF P).map fun ω ↦ (θ, ω)
  let M2 := (PMF.uniformFintype (JIdx ℓ m × UnusedOuterM m)).bind
    fun ju ↦ (space2MainPMF P).map fun ω ↦ (ju, ω)
  have hbind1 : ∑ θ : OuterChoice ℓ m,
      (PMF.uniformFintype (OuterChoice ℓ m) θ).toReal * twoGadgetInfo (embProtocol P θ) =
      condMutualInfoRVBits M1
        (fun p ↦ P.runTranscript
          ((embX p.1 (gadgetVecX p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.1,
            embY p.1 (gadgetVecY p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.2.1),
           p.2.2.2.2))
        (fun p ↦ p.2.1.2.2.2)
        (fun p ↦ (p.1, (p.2.1.1, p.2.1.2.1, p.2.1.2.2.1))) := by
    simp_rw [twoGadgetInfo_embProtocol]
    exact (condMutualInfoRVBits_bind_right_dep (PMF.uniformFintype (OuterChoice ℓ m))
      (fun _ ↦ innerPMF P)
      (fun θ ω ↦ P.runTranscript
        ((embX θ (gadgetVecX ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2) ω.2.1,
          embY θ (gadgetVecY ω.1.1 ω.1.2.1 ω.1.2.2.1 ω.1.2.2.2) ω.2.2.1), ω.2.2.2))
      (fun _ ω ↦ ω.1.2.2.2) (fun _ ω ↦ (ω.1.1, ω.1.2.1, ω.1.2.2.1))).symm
  let assoc1 : OuterChoice ℓ m × InnerSpace ℓ m P ≃ U1 ℓ m × CoinSpace P :=
    { toFun := fun p ↦ ((p.1, p.2.1, p.2.2.1, p.2.2.2.1), p.2.2.2.2),
      invFun := fun q ↦ (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hM1_assoc : M1.map assoc1 = pmfProd (PMF.uniformFintype (U1 ℓ m)) P.coinPMF := by
    ext ⟨⟨θ, g, bitsA, bitsB⟩, c⟩
    rw [pmf_map_equiv_apply, pmfProd_apply]
    change M1 (θ, (g, bitsA, bitsB, c)) = _
    dsimp only [M1]; rw [bind_map_pair_apply]
    simp only [innerPMF, pmfProd_apply, PMF.uniformFintype_apply]
    have hcard : (Fintype.card (U1 ℓ m) : ℝ≥0∞) =
        (Fintype.card (OuterChoice ℓ m) : ℝ≥0∞) *
        ((Fintype.card (Fin 2 × Fin 3 × Fin 6 × Bool) : ℝ≥0∞) *
          ((Fintype.card (BitsMat ℓ m) : ℝ≥0∞) * (Fintype.card (BitsMat ℓ m) : ℝ≥0∞))) := by
      rw [Fintype.card_prod (α := OuterChoice ℓ m),
        Fintype.card_prod (α := Fin 2 × Fin 3 × Fin 6 × Bool),
        Fintype.card_prod (α := BitsMat ℓ m), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [hcard]
    repeat rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  let dropRem : U2 ℓ m × CoinSpace P → (JIdx ℓ m × UnusedOuterM m) × Space2Main ℓ m P :=
    fun q ↦ (q.1.1, (q.1.2.1, q.1.2.2.1, q.1.2.2.2.1, q.2))
  have hdrop : (pmfProd (PMF.uniformFintype (U2 ℓ m)) P.coinPMF).map dropRem = M2 := by
    let sep : U2 ℓ m ≃
        ((JIdx ℓ m × UnusedOuterM m) × (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) × BitsMat ℓ m) ×
          RemCoins ℓ m :=
      { toFun := fun u ↦ ((u.1, u.2.1, u.2.2.1, u.2.2.2.1), u.2.2.2.2),
        invFun := fun v ↦ (v.1.1, v.1.2.1, v.1.2.2.1, v.1.2.2.2, v.2),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let assoc2 :
        ((JIdx ℓ m × UnusedOuterM m) × (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) ×
          BitsMat ℓ m) × CoinSpace P ≃ (JIdx ℓ m × UnusedOuterM m) × Space2Main ℓ m P :=
      { toFun := fun p ↦ (p.1.1, (p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2)),
        invFun := fun q ↦ ((q.1, q.2.1, q.2.2.1, q.2.2.2.1), q.2.2.2.2),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    have hcomp : dropRem = assoc2 ∘ (Prod.map Prod.fst id) ∘ (Equiv.prodCongr sep (Equiv.refl _)) :=
      rfl
    rw [hcomp, ← PMF.map_comp, ← PMF.map_comp, pmfProd_map_prodCongr, Equiv.coe_refl,
      PMF.map_id, uniformFintype_map_equiv, ← pmfProd_uniformFintype, ← pmfProd_map_left,
      pmfProd_map_fst]
    ext ⟨ju, W1, W0, B, c⟩
    rw [pmf_map_equiv_apply, pmfProd_apply]
    dsimp only [M2]; rw [bind_map_pair_apply]
    simp only [space2MainPMF, pmfProd_apply, PMF.uniformFintype_apply]
    have hinv : (assoc2.symm (ju, W1, W0, B, c)).2 = c := rfl
    rw [hinv]
    have hcard : (Fintype.card ((JIdx ℓ m × UnusedOuterM m) × (Fin ℓ → Fin 3) ×
        (Fin ℓ → Fin m → Fin 6) × BitsMat ℓ m) : ℝ≥0∞) =
        (Fintype.card (JIdx ℓ m × UnusedOuterM m) : ℝ≥0∞) *
        ((Fintype.card (Fin ℓ → Fin 3) : ℝ≥0∞) *
          ((Fintype.card (Fin ℓ → Fin m → Fin 6) : ℝ≥0∞) *
            (Fintype.card (BitsMat ℓ m) : ℝ≥0∞))) := by
      rw [Fintype.card_prod (α := JIdx ℓ m × UnusedOuterM m),
        Fintype.card_prod (α := Fin ℓ → Fin 3),
        Fintype.card_prod (α := Fin ℓ → Fin m → Fin 6),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    rw [hcard]
    repeat rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  let collapse : OuterChoice ℓ m × InnerSpace ℓ m P →
      (JIdx ℓ m × UnusedOuterM m) × Space2Main ℓ m P :=
    dropRem ∘ (Equiv.prodCongr uEquiv (Equiv.refl (CoinSpace P))) ∘ assoc1
  have hcollapse : M1.map collapse = M2 := by
    dsimp only [collapse]
    rw [← PMF.map_comp, ← PMF.map_comp, hM1_assoc, pmfProd_map_prodCongr, Equiv.coe_refl,
      PMF.map_id, uniformFintype_map_equiv, hdrop]
  have hpull := condMutualInfoRVBits_map M1 collapse
    (fun q ↦ P.runTranscript
      ((fullMatX q.1.1.1 q.2.1 q.2.2.1 q.2.2.2.1,
        fullMatY q.1.1.1 q.2.1 q.2.2.1 q.2.2.2.1), q.2.2.2.2))
    (fun q ↦ q.2.2.2.1 q.1.1.2.1 q.1.1.2.2.1)
    (fun q ↦ (q.1, (q.2.1, q.2.2.1)))
  rw [hcollapse] at hpull
  have heq_fn : condMutualInfoRVBits M1
      (fun p ↦ P.runTranscript
        ((embX p.1 (gadgetVecX p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.1,
          embY p.1 (gadgetVecY p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.2.1),
         p.2.2.2.2))
      (fun p ↦ p.2.1.2.2.2) (fun p ↦ (p.1, (p.2.1.1, p.2.1.2.1, p.2.1.2.2.1))) =
      condMutualInfoRVBits M2
        (fun q ↦ P.runTranscript
          ((fullMatX q.1.1.1 q.2.1 q.2.2.1 q.2.2.2.1,
            fullMatY q.1.1.1 q.2.1 q.2.2.1 q.2.2.2.1), q.2.2.2.2))
        (fun q ↦ q.2.2.2.1 q.1.1.2.1 q.1.1.2.2.1)
        (fun q ↦ (q.1, (q.2.1, q.2.2.1))) := by
    rw [hpull]
    have he := condMutualInfoRVBits_comp_equiv_right M1 outerEquiv
      (fun p ↦ P.runTranscript
        ((embX p.1 (gadgetVecX p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.1,
          embY p.1 (gadgetVecY p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.2.1),
         p.2.2.2.2))
      (fun p ↦ p.2.1.2.2.2) (fun p ↦ (p.1, (p.2.1.1, p.2.1.2.1, p.2.1.2.2.1)))
    have he2 : outerEquiv ∘ (fun p : OuterChoice ℓ m × InnerSpace ℓ m P ↦
        (p.1, (p.2.1.1, p.2.1.2.1, p.2.1.2.2.1))) =
        (fun q ↦ (q.1, (q.2.1, q.2.2.1))) ∘ collapse := rfl
    have hU : (fun q ↦ P.runTranscript
          ((fullMatX q.1.1.1 q.2.1 q.2.2.1 q.2.2.2.1,
            fullMatY q.1.1.1 q.2.1 q.2.2.1 q.2.2.2.1), q.2.2.2.2)) ∘ collapse =
        fun p ↦ P.runTranscript
          ((embX p.1 (gadgetVecX p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.1,
            embY p.1 (gadgetVecY p.2.1.1 p.2.1.2.1 p.2.1.2.2.1 p.2.1.2.2.2) p.2.2.2.1),
           p.2.2.2.2) := by
      ext1 p
      have hX := embX_eq_fullMatX (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      have hY := embY_eq_fullMatY (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
      change P.runTranscript
        ((fullMatX (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).1.1.1
          (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).2.1
          (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).2.2.1
          (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).2.2.2.1,
          fullMatY (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).1.1.1
          (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).2.1
          (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).2.2.1
          (uEquiv (p.1, p.2.1, p.2.2.1, p.2.2.2.1)).2.2.2.1), p.2.2.2.2) = _
      rw [← hX, ← hY]
    have hV : (fun q ↦ q.2.2.2.1 q.1.1.2.1 q.1.1.2.2.1) ∘ collapse = fun p ↦ p.2.1.2.2.2 := by
      ext1 p
      exact uEquiv_bit_at_col (p.1, p.2.1, p.2.2.1, p.2.2.2.1)
    rw [hU, hV, ← he2, he]
  rw [hbind1, heq_fn]
  have hbind2 := condMutualInfoRVBits_bind_right_dep
    (PMF.uniformFintype (JIdx ℓ m × UnusedOuterM m)) (fun _ ↦ space2MainPMF P)
    (fun ju ω ↦ P.runTranscript
      ((fullMatX ju.1.1 ω.1 ω.2.1 ω.2.2.1, fullMatY ju.1.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
    (fun ju ω ↦ ω.2.2.1 ju.1.2.1 ju.1.2.2.1) (fun _ ω ↦ (ω.1, ω.2.1))
  rw [show condMutualInfoRVBits M2 _ _ _ = _ from hbind2, Fintype.sum_prod_type]
  have hprob : ∀ (x : JIdx ℓ m) (u : UnusedOuterM m),
      (PMF.uniformFintype (JIdx ℓ m × UnusedOuterM m) (x, u)).toReal =
        (Fintype.card (JIdx ℓ m) : ℝ)⁻¹ * (Fintype.card (UnusedOuterM m) : ℝ)⁻¹ := by
    intro x u
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_prod,
      Nat.cast_mul, mul_inv]
  simp_rw [hprob]
  calc ∑ x : JIdx ℓ m, ∑ _u : UnusedOuterM m,
          (Fintype.card (JIdx ℓ m) : ℝ)⁻¹ * (Fintype.card (UnusedOuterM m) : ℝ)⁻¹ *
            condMutualInfoRVBits (space2MainPMF P)
              (fun ω ↦ P.runTranscript
                ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
              (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1) (fun ω ↦ (ω.1, ω.2.1))
      = ∑ x : JIdx ℓ m, (Fintype.card (JIdx ℓ m) : ℝ)⁻¹ *
          condMutualInfoRVBits (space2MainPMF P)
            (fun ω ↦ P.runTranscript
              ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
            (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [mul_comm (Fintype.card (UnusedOuterM m) : ℝ), mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
    _ = (Fintype.card (JIdx ℓ m) : ℝ)⁻¹ * ∑ x : JIdx ℓ m,
          condMutualInfoRVBits (space2MainPMF P)
            (fun ω ↦ P.runTranscript
              ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
            (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) :=
        (Finset.mul_sum ..).symm

private lemma fixedJ_cmi_le_worstCaseCost {ℓ m : ℕ}
    (P : RandCommProtocol (Fin ℓ → Fin m → Fin 3) (Fin ℓ → Fin m → Fin 3) Bool)
    (J : Fin ℓ → Fin m) :
    ∑ i : Fin ℓ, ∑ col : { col : Fin m // col ≠ J i },
      condMutualInfoRVBits (space2MainPMF P)
        (fun ω ↦ P.runTranscript
          ((fullMatX J ω.1 ω.2.1 ω.2.2.1, fullMatY J ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
        (fun ω ↦ ω.2.2.1 i col.1)
        (fun ω ↦ (ω.1, ω.2.1)) ≤ (P.worstCaseCost : ℝ) := by
  let μ := space2MainPMF P
  let τ : Space2Main ℓ m P → P.Transcript := fun ω ↦
    P.runTranscript ((fullMatX J ω.1 ω.2.1 ω.2.2.1, fullMatY J ω.1 ω.2.1 ω.2.2.1), ω.2.2.2)
  have h1 : (∑ i : Fin ℓ, ∑ col : { col : Fin m // col ≠ J i },
      condMutualInfoRVBits μ τ (fun ω ↦ ω.2.2.1 i col.1) (fun ω ↦ (ω.1, ω.2.1))) ≤
      ∑ i : Fin ℓ, ∑ col : Fin m,
        condMutualInfoRVBits μ τ (fun ω ↦ ω.2.2.1 i col) (fun ω ↦ (ω.1, ω.2.1)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_subtype (Finset.univ.filter fun col : Fin m ↦ col ≠ J i) (fun _ ↦ by simp)
      (fun col ↦ condMutualInfoRVBits μ τ (fun ω ↦ ω.2.2.1 i col) (fun ω ↦ (ω.1, ω.2.1)))]
    exact Finset.sum_le_univ_sum_of_nonneg fun col ↦ condMutualInfoRVBits_nonneg _ _ _ _
  let eProd : Fin (ℓ * m) ≃ Fin ℓ × Fin m := finProdFinEquiv.symm
  let Bflat : Space2Main ℓ m P → Fin (ℓ * m) → Bool := fun ω k ↦ ω.2.2.1 (eProd k).1 (eProd k).2
  have hflat_sum : (∑ i : Fin ℓ, ∑ col : Fin m,
        condMutualInfoRVBits μ τ (fun ω ↦ ω.2.2.1 i col) (fun ω ↦ (ω.1, ω.2.1))) =
      ∑ k : Fin (ℓ * m),
        condMutualInfoRVBits μ τ (fun ω ↦ Bflat ω k) (fun ω ↦ (ω.1, ω.2.1)) := by
    rw [← Fintype.sum_prod_type']
    exact (Equiv.sum_comp eProd fun p : Fin ℓ × Fin m ↦
      condMutualInfoRVBits μ τ (fun ω ↦ ω.2.2.1 p.1 p.2) (fun ω ↦ (ω.1, ω.2.1))).symm
  have hind_flat : ∀ k : Fin (ℓ * m),
      condMutualInfoRVBits μ (fun ω ↦ Bflat ω k)
        (fun ω ↦ fun j : Fin k.1 ↦ Bflat ω ⟨j.1, by omega⟩)
        (fun ω ↦ (ω.1, ω.2.1)) = 0 := by
    intro k
    let p₀ := eProd k
    let Rest := { ic : Fin ℓ × Fin m // ic ≠ p₀ } → Bool
    let eSplit : BitsMat ℓ m ≃ Bool × Rest :=
      { toFun := fun B ↦ (B p₀.1 p₀.2, fun ⟨ic, _⟩ ↦ B ic.1 ic.2)
        invFun := fun bg i j ↦ if h : (i, j) = p₀ then bg.1 else bg.2 ⟨(i, j), h⟩
        left_inv := fun B ↦ by
          ext i j; by_cases h : (i, j) = p₀
          · have h1 : i = p₀.1 := congrArg Prod.fst h
            have h2 : j = p₀.2 := congrArg Prod.snd h
            simp [h1, h2]
          · simp [h]
        right_inv := fun ⟨b, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨ic, hic⟩ ↦ by simp [hic]) }
    let SRest := Rest × (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) × CoinSpace P
    let φSplit : Space2Main ℓ m P ≃ Bool × SRest :=
      { toFun := fun ω ↦ ((eSplit ω.2.2.1).1, ((eSplit ω.2.2.1).2, ω.1, ω.2.1, ω.2.2.2)),
        invFun := fun p ↦ (p.2.2.1, p.2.2.2.1, eSplit.symm (p.1, p.2.1), p.2.2.2.2),
        left_inv := fun ⟨W1, W0, B, c⟩ ↦ by simp, right_inv := fun ⟨b, r, W1, W0, c⟩ ↦ by simp }
    let μRest : PMF SRest :=
      pmfProd (PMF.uniformFintype Rest)
        (pmfProd (PMF.uniformFintype (Fin ℓ → Fin 3))
          (pmfProd (PMF.uniformFintype (Fin ℓ → Fin m → Fin 6)) P.coinPMF))
    have hmap : μ.map φSplit = pmfProd (PMF.uniformFintype Bool) μRest := by
      ext ⟨b, r, W1, W0, c⟩; rw [pmf_map_equiv_apply, pmfProd_apply]
      dsimp only [μ, space2MainPMF, φSplit, μRest]
      simp only [pmfProd_apply, Equiv.coe_fn_symm_mk, PMF.uniformFintype_apply]
      have hcard : (Fintype.card (BitsMat ℓ m) : ℝ≥0∞) =
          (Fintype.card Bool : ℝ≥0∞) * (Fintype.card Rest : ℝ≥0∞) := by
        rw [Fintype.card_congr eSplit, Fintype.card_prod, Nat.cast_mul]
      have h1_rhs : μRest (r, W1, W0, c) =
          (Fintype.card Rest : ℝ≥0∞)⁻¹ *
            ((Fintype.card (Fin ℓ → Fin 3) : ℝ≥0∞)⁻¹ *
              ((Fintype.card (Fin ℓ → Fin m → Fin 6) : ℝ≥0∞)⁻¹ * P.coinPMF c)) := by
        dsimp only [μRest]
        rw [pmfProd_apply, pmfProd_apply, pmfProd_apply, PMF.uniformFintype_apply,
          PMF.uniformFintype_apply, PMF.uniformFintype_apply]
      rw [h1_rhs, hcard, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]; ring
    have hpull := condMutualInfoRVBits_map μ φSplit (fun ω : Bool × SRest ↦ ω.1)
      (fun (p : Bool × SRest) (j : Fin k.1) ↦
        p.2.1 ⟨eProd ⟨j.1, by omega⟩, fun h ↦ by
          have := eProd.injective h; have hlt : j.1 < k.1 := j.2
          have : j.1 = k.1 := congrArg Fin.val this; omega⟩)
      (fun p : Bool × SRest ↦ (p.2.2.1, p.2.2.2.1))
    rw [show (fun ω ↦ Bflat ω k) = (fun ω : Bool × SRest ↦ ω.1) ∘ φSplit from rfl,
      show (fun ω ↦ fun j : Fin k.1 ↦ Bflat ω ⟨j.1, by omega⟩) =
        (fun (p : Bool × SRest) (j : Fin k.1) ↦
          p.2.1 ⟨eProd ⟨j.1, by omega⟩, fun h ↦ by
            have := eProd.injective h; have hlt : j.1 < k.1 := j.2
            have : j.1 = k.1 := congrArg Fin.val this; omega⟩) ∘ φSplit from rfl,
      show (fun ω : Space2Main ℓ m P ↦ (ω.1, ω.2.1)) =
        (fun p : Bool × SRest ↦ (p.2.2.1, p.2.2.2.1)) ∘ φSplit from rfl, ← hpull, hmap]
    exact condMutualInfoRVBits_pmfProd_indep_left (PMF.uniformFintype Bool) μRest id
      (fun (s : SRest) (j : Fin k.1) ↦
        s.1 ⟨eProd ⟨j.1, by omega⟩, fun h ↦ by
          have := eProd.injective h; have hlt : j.1 < k.1 := j.2
          have : j.1 = k.1 := congrArg Fin.val this; omega⟩)
      (fun s : SRest ↦ (s.2.1, s.2.2.1))
  have h2 := sum_condMutualInfoRVBits_coord_le μ τ Bflat (fun ω ↦ (ω.1, ω.2.1)) hind_flat
  let eBmat : (Fin (ℓ * m) → Bool) ≃ BitsMat ℓ m :=
    { toFun := fun f i j ↦ f (eProd.symm (i, j)), invFun := fun B k ↦ B (eProd k).1 (eProd k).2,
      left_inv := fun f ↦ by ext k; simp, right_inv := fun B ↦ by ext i j; simp }
  have h3 : condMutualInfoRVBits μ τ Bflat (fun ω ↦ (ω.1, ω.2.1)) =
      condMutualInfoRVBits μ τ (fun ω ↦ ω.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) := by
    have he := condMutualInfoRVBits_comp_equiv_snd μ eBmat τ Bflat (fun ω ↦ (ω.1, ω.2.1))
    have hcomp : (⇑eBmat ∘ Bflat) = fun ω ↦ ω.2.2.1 := by ext ω i j; simp [eBmat, Bflat]
    rw [hcomp] at he; exact he.symm
  let SUnif := (Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6) × BitsMat ℓ m
  let φC : Space2Main ℓ m P ≃ SUnif × CoinSpace P :=
    { toFun := fun ω ↦ ((ω.1, ω.2.1, ω.2.2.1), ω.2.2.2),
      invFun := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hμC : μ.map φC = pmfProd (PMF.uniformFintype SUnif) P.coinPMF := by
    ext ⟨⟨W1, W0, B⟩, c⟩; rw [pmf_map_equiv_apply, pmfProd_apply]
    dsimp only [μ, space2MainPMF, φC, SUnif]
    simp only [pmfProd_apply, Equiv.coe_fn_symm_mk, PMF.uniformFintype_apply, Fintype.card_prod,
      Nat.cast_mul]
    repeat rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
    ring
  have hind_rPub : condMutualInfoRVBits μ (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.2.2.1)
      (fun ω ↦ (ω.1, ω.2.1)) = 0 := by
    let φC' : Space2Main ℓ m P ≃ CoinSpace P × SUnif :=
      φC.trans (Equiv.prodComm SUnif (CoinSpace P))
    have hmap' : μ.map φC' = pmfProd P.coinPMF (PMF.uniformFintype SUnif) := by
      rw [show (⇑φC' : Space2Main ℓ m P → CoinSpace P × SUnif) =
          (⇑(Equiv.prodComm SUnif (CoinSpace P))) ∘ ⇑φC from rfl, ← PMF.map_comp, hμC]
      ext ⟨c, s⟩; rw [pmf_map_equiv_apply, pmfProd_apply, pmfProd_apply]; exact mul_comm _ _
    rw [condMutualInfoRVBits_comm]
    have hpull := condMutualInfoRVBits_map μ φC'
      (fun p ↦ p.1.1) (fun p ↦ p.2.2.2) (fun p ↦ (p.2.1, p.2.2.1))
    change condMutualInfoRVBits μ ((fun p : CoinSpace P × SUnif ↦ p.1.1) ∘ φC')
      ((fun p : CoinSpace P × SUnif ↦ p.2.2.2) ∘ φC')
      ((fun p : CoinSpace P × SUnif ↦ (p.2.1, p.2.2.1)) ∘ φC') = 0
    rw [← hpull, hmap']
    exact condMutualInfoRVBits_pmfProd_indep_left P.coinPMF (PMF.uniformFintype SUnif)
      (fun c ↦ c.1) (fun s ↦ s.2.2) (fun s ↦ (s.1, s.2.1))
  have h4 := condMutualInfoRVBits_le_of_condIndep μ τ (fun ω ↦ ω.2.2.1) (fun ω ↦ ω.2.2.2.1)
    (fun ω ↦ (ω.1, ω.2.1)) hind_rPub
  have h5 := condMutualInfoRVBits_le_condEntropy_left μ τ (fun ω ↦ ω.2.2.1)
    (fun ω ↦ (ω.2.2.2.1, (ω.1, ω.2.1)))
  let DJ : PMF (((Fin ℓ → Fin m → Fin 3) × (Fin ℓ → Fin m → Fin 3)) ×
      ((Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6))) :=
    (PMF.uniformFintype SUnif).map fun s ↦
      ((fullMatX J s.1 s.2.1 s.2.2, fullMatY J s.1 s.2.1 s.2.2), (s.1, s.2.1))
  let φH : Space2Main ℓ m P →
      (((Fin ℓ → Fin m → Fin 3) × (Fin ℓ → Fin m → Fin 3)) ×
        ((Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6))) × CoinSpace P :=
    fun ω ↦ (((fullMatX J ω.1 ω.2.1 ω.2.2.1, fullMatY J ω.1 ω.2.1 ω.2.2.1), (ω.1, ω.2.1)),
      ω.2.2.2)
  have hmapH : μ.map φH = pmfProd DJ P.coinPMF := by
    rw [show φH = (Prod.map (fun s : SUnif ↦
        ((fullMatX J s.1 s.2.1 s.2.2, fullMatY J s.1 s.2.1 s.2.2), (s.1, s.2.1))) id) ∘ φC
      from rfl, ← PMF.map_comp, hμC, ← pmfProd_map_left]
  have h6 : condEntropyRVBits μ τ (fun ω ↦ (ω.2.2.2.1, (ω.1, ω.2.1))) ≤ (P.worstCaseCost : ℝ) := by
    have hce := condEntropy_leafIndex_le_worstCaseCost P DJ
    rw [← hmapH, condEntropyRVBits_map] at hce
    let eH : Fin P.nPub × ((Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6)) ≃
        ((Fin ℓ → Fin 3) × (Fin ℓ → Fin m → Fin 6)) × Fin P.nPub := Equiv.prodComm _ _
    have he := condEntropyRVBits_equiv_right μ eH τ
      (fun ω ↦ (ω.2.2.2.1, (ω.1, ω.2.1))) ((fun ω ↦ (ω.1.2, ω.2.1)) ∘ φH) (fun _ ↦ rfl)
    rw [he]; exact hce
  linarith [h1, hflat_sum, h2, h3, h4, h5, h6]

/-! ### Main Theorems (§2.1, §1.1, §2) -/

/-- Step 1 lower bound (§2.1): $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}'_{\ell, m}) \ge
\frac{1}{256} \varepsilon \ell m$ whenever $m \ge 2$ and $0 \le \varepsilon \le 1/2$. -/
theorem theorem_1_tribesThreeEq_lower (ℓ m : ℕ) (hm : 2 ≤ m) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (1 / 256 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤
      (randCC (1 / 2 + ε) (tribesThreeEq ℓ m) : ℝ) := by
  by_cases hℓ0 : ℓ = 0; · subst hℓ0; simp
  by_cases hε_zero : ε = 0; · subst hε_zero; simp
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
  refine le_randCC_of_forall (by linarith) fun P hP ↦ ?_
  have : Nonempty (OuterChoice ℓ m) :=
    ⟨⟨⟨0, hℓ⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩,
      fun _ ↦ ⟨0, by omega⟩, fun _ ↦ 0, fun _ _ ↦ 0⟩⟩
  have : Nonempty (JIdx ℓ m) :=
    ⟨⟨fun _ ↦ ⟨0, by omega⟩, ⟨0, hℓ⟩, ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩⟩
  have h4 : ∀ θ : OuterChoice ℓ m, ε / 128 ≤ twoGadgetInfo (embProtocol P θ) := fun θ ↦ by
    by_contra hlt; push Not at hlt
    exact lemma_4 (embProtocol P θ) hε_pos hlt (embProtocol_isCorrect P hP θ)
  have havg_ge : ε / 128 ≤ ∑ θ : OuterChoice ℓ m,
      (PMF.uniformFintype (OuterChoice ℓ m) θ).toReal * twoGadgetInfo (embProtocol P θ) := by
    calc ε / 128
        = (∑ θ : OuterChoice ℓ m, (PMF.uniformFintype (OuterChoice ℓ m) θ).toReal) * (ε / 128) := by
          rw [sum_pmf_toReal, one_mul]
      _ = ∑ θ : OuterChoice ℓ m, (PMF.uniformFintype (OuterChoice ℓ m) θ).toReal * (ε / 128) :=
          Finset.sum_mul ..
      _ ≤ ∑ θ : OuterChoice ℓ m,
            (PMF.uniformFintype (OuterChoice ℓ m) θ).toReal * twoGadgetInfo (embProtocol P θ) :=
          Finset.sum_le_sum fun θ _ ↦ mul_le_mul_of_nonneg_left (h4 θ) ENNReal.toReal_nonneg
  rw [avg_twoGadgetInfo_eq hℓ hm P] at havg_ge
  have hsumJ : ∑ x : JIdx ℓ m, condMutualInfoRVBits (space2MainPMF P)
        (fun ω ↦ P.runTranscript
          ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
        (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) =
      ∑ J : Fin ℓ → Fin m, ∑ i : Fin ℓ, ∑ col : { col : Fin m // col ≠ J i },
        condMutualInfoRVBits (space2MainPMF P)
          (fun ω ↦ P.runTranscript
            ((fullMatX J ω.1 ω.2.1 ω.2.2.1, fullMatY J ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
          (fun ω ↦ ω.2.2.1 i col.1) (fun ω ↦ (ω.1, ω.2.1)) := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun J _ ↦ Fintype.sum_sigma _
  have hsum_le : ∑ x : JIdx ℓ m, condMutualInfoRVBits (space2MainPMF P)
        (fun ω ↦ P.runTranscript
          ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
        (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) ≤
      (Fintype.card (Fin ℓ → Fin m) : ℝ) * (P.worstCaseCost : ℝ) := by
    rw [hsumJ]
    calc ∑ J : Fin ℓ → Fin m, ∑ i : Fin ℓ, ∑ col : { col : Fin m // col ≠ J i },
            condMutualInfoRVBits (space2MainPMF P)
              (fun ω ↦ P.runTranscript
                ((fullMatX J ω.1 ω.2.1 ω.2.2.1, fullMatY J ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
              (fun ω ↦ ω.2.2.1 i col.1) (fun ω ↦ (ω.1, ω.2.1))
        ≤ ∑ _J : Fin ℓ → Fin m, (P.worstCaseCost : ℝ) :=
          Finset.sum_le_sum fun J _ ↦ fixedJ_cmi_le_worstCaseCost P J
      _ = (Fintype.card (Fin ℓ → Fin m) : ℝ) * (P.worstCaseCost : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardJ : Fintype.card (JIdx ℓ m) = Fintype.card (Fin ℓ → Fin m) * (ℓ * (m - 1)) := by
    rw [Fintype.card_sigma]
    have hinner : ∀ J : Fin ℓ → Fin m,
        Fintype.card (Σ i : Fin ℓ, { col : Fin m // col ≠ J i }) = ℓ * (m - 1) := by
      intro J; rw [Fintype.card_sigma]
      have hcol_card : ∀ i : Fin ℓ, Fintype.card { col : Fin m // col ≠ J i } = m - 1 := fun i ↦ by
        rw [Fintype.card_subtype, show (Finset.univ.filter fun col : Fin m ↦ col ≠ J i) =
          Finset.univ.erase (J i) by ext col; simp [Finset.mem_erase],
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp_rw [hcol_card]; simp
    simp_rw [hinner]; simp
  have havg_le : (Fintype.card (JIdx ℓ m) : ℝ)⁻¹ *
      ∑ x : JIdx ℓ m, condMutualInfoRVBits (space2MainPMF P)
        (fun ω ↦ P.runTranscript
          ((fullMatX x.1 ω.1 ω.2.1 ω.2.2.1, fullMatY x.1 ω.1 ω.2.1 ω.2.2.1), ω.2.2.2))
        (fun ω ↦ ω.2.2.1 x.2.1 x.2.2.1) (fun ω ↦ (ω.1, ω.2.1)) ≤
      (P.worstCaseCost : ℝ) / ((ℓ : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
    have : Nonempty (Fin ℓ → Fin m) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    have h1 := mul_le_mul_of_nonneg_left hsum_le
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (JIdx ℓ m))))
    refine h1.trans_eq ?_
    rw [hcardJ, Nat.cast_mul, Nat.cast_mul, mul_inv, mul_assoc,
      mul_left_comm ((ℓ : ℝ) * ((m - 1 : ℕ) : ℝ))⁻¹ (Fintype.card (Fin ℓ → Fin m) : ℝ),
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul,
      mul_comm, div_eq_mul_inv]
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hle_m1' : (1 / 128 : ℝ) * ε * (ℓ : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ (P.worstCaseCost : ℝ) := by
    have hmul := (le_div_iff₀ (mul_pos hℓ_pos hm1_pos)).mp (havg_ge.trans havg_le); linarith
  have hm_le : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - 1))
  calc (1 / 256 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ)
      ≤ (1 / 256 : ℝ) * ε * (ℓ : ℝ) * (2 * ((m - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hm_le (by positivity)
    _ = (1 / 128 : ℝ) * ε * (ℓ : ℝ) * ((m - 1 : ℕ) : ℝ) := by ring
    _ ≤ (P.worstCaseCost : ℝ) := hle_m1'

/-- Lower bound of Theorem 1 (§1.1, §2): $\mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{\ell, m})
\ge \frac{1}{1024} \varepsilon \ell m$ whenever $m \ge 2$ and $0 \le \varepsilon \le 1/2$. -/
theorem theorem_1_lower (ℓ m : ℕ) (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    (1 / 1024 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤ (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := by
  by_cases hℓ0 : ℓ = 0; · subst hℓ0; simp
  by_cases hε_zero : ε = 0; · subst hε_zero; simp
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  have hε_pos : 0 < ε := lt_of_le_of_ne hε0 (Ne.symm hε_zero)
  by_cases hm6 : 6 ≤ m
  · have hm_le : (m : ℝ) ≤ 4 * ((m / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * (m / 3))
    have hstep1 := theorem_1_tribesThreeEq_lower ℓ (m / 3) (by omega) hε0 hε
    have hred : (randCC (1 / 2 + ε) (tribesThreeEq ℓ (m / 3)) : ℝ) ≤
        (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := by
      exact_mod_cast randCC_tribesThreeEq_le_tribes ℓ m (p := 1 / 2 + ε)
    calc (1 / 1024 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ)
        ≤ (1 / 1024 : ℝ) * ε * (ℓ : ℝ) * (4 * ((m / 3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = (1 / 256 : ℝ) * ε * (ℓ : ℝ) * ((m / 3 : ℕ) : ℝ) := by ring
      _ ≤ (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := hstep1.trans hred
  · by_cases hℓ3 : 3 ≤ ℓ
    · have hℓ_le : (ℓ : ℝ) ≤ 5 * ((ℓ / 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : ℓ ≤ 5 * (ℓ / 3))
      have hm_le5 : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
      have hic := randCC_unambigThreeEq_lower (ℓ / 3) hε0 hε
      have hred1 : (randCC (1 / 2 + ε) (unambigThreeEq (ℓ / 3)) : ℝ) ≤
          (randCC (1 / 2 + ε) (unambigInter ℓ) : ℝ) := by
        exact_mod_cast randCC_unambigThreeEq_le_unambigInter ℓ (p := 1 / 2 + ε)
      have hred2 : (randCC (1 / 2 + ε) (unambigInter ℓ) : ℝ) ≤
          (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := by
        exact_mod_cast randCC_unambigInter_le_tribes ℓ m hm (p := 1 / 2 + ε)
      have hmul_lm : (ℓ : ℝ) * (m : ℝ) ≤ 25 * ((ℓ / 3 : ℕ) : ℝ) := by
        calc (ℓ : ℝ) * (m : ℝ) ≤ (ℓ : ℝ) * 5 := mul_le_mul_of_nonneg_left hm_le5 (Nat.cast_nonneg _)
          _ ≤ (5 * ((ℓ / 3 : ℕ) : ℝ)) * 5 := by gcongr
          _ = 25 * ((ℓ / 3 : ℕ) : ℝ) := by ring
      calc (1 / 1024 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ)
          = (1 / 1024 : ℝ) * ε * ((ℓ : ℝ) * (m : ℝ)) := by ring
        _ ≤ (1 / 1024 : ℝ) * ε * (25 * ((ℓ / 3 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul_lm (by positivity)
        _ ≤ (1 / 4 : ℝ) * (ε * ((ℓ / 3 : ℕ) : ℝ)) := by
            rw [show (1 / 1024 : ℝ) * ε * (25 * ((ℓ / 3 : ℕ) : ℝ)) =
              (25 / 1024 : ℝ) * (ε * ((ℓ / 3 : ℕ) : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (1 / 4 : ℝ) * ε * ((ℓ / 3 : ℕ) : ℝ) := by ring
        _ ≤ (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := hic.trans (hred1.trans hred2)
    · have hm_le5 : (m : ℝ) ≤ 5 := by exact_mod_cast (by omega : m ≤ 5)
      have hℓ_le2 : (ℓ : ℝ) ≤ 2 := by exact_mod_cast (by omega : ℓ ≤ 2)
      have hpos : (1 : ℝ) ≤ (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) := by
        exact_mod_cast randCC_tribes_pos ℓ m hℓ (by omega) hε_pos hε
      have hprod_le : ε * (ℓ : ℝ) * (m : ℝ) ≤ 5 := by
        have h1 : ε * (ℓ : ℝ) ≤ (1 / 2) * 2 :=
          mul_le_mul hε hℓ_le2 (Nat.cast_nonneg _) (by norm_num)
        have h2 : ε * (ℓ : ℝ) * (m : ℝ) ≤ 1 * 5 :=
          mul_le_mul (by linarith) hm_le5 (Nat.cast_nonneg _) (by norm_num)
        linarith
      exact (by linarith : (1 / 1024 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤ 1).trans hpos

/-- **Theorem 1** of Watson (CCC 2018) (§1.1, §2): for $m \ge 2$, $0 \le \varepsilon \le 1/2$,
and $\varepsilon \ell \ge 1$,
$\frac{1}{1024} \varepsilon \ell m \le \mathrm{R}_{1/2+\varepsilon}(\mathrm{TRIBES}_{\ell, m})
\le 10 \varepsilon \ell m$. -/
theorem theorem_1 (ℓ m : ℕ) (hm : 2 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hℓε : 1 ≤ ε * (ℓ : ℝ)) :
    (1 / 1024 : ℝ) * ε * (ℓ : ℝ) * (m : ℝ) ≤ (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) ∧
      (randCC (1 / 2 + ε) (tribes ℓ m) : ℝ) ≤ 10 * ε * (ℓ : ℝ) * (m : ℝ) :=
  ⟨theorem_1_lower ℓ m hm hε0 hε, theorem_1_upper ℓ m hε0 hε hℓε⟩

/-- Concrete non-degenerate instantiation of `theorem_1` at `ℓ = 4, m = 6, ε = 1 / 4`. -/
theorem theorem_1_nonvacuity_witness :
    (1 / 1024 : ℝ) * (1 / 4 : ℝ) * (4 : ℝ) * (6 : ℝ) ≤
        (randCC (3 / 4 : ℝ) (tribes 4 6) : ℝ) ∧
      (randCC (3 / 4 : ℝ) (tribes 4 6) : ℝ) ≤
        10 * (1 / 4 : ℝ) * (4 : ℝ) * (6 : ℝ) := by
  have h := theorem_1 4 6 (by decide) (ε := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 + (1 / 4 : ℝ) : ℝ) = 3 / 4 by norm_num] at h; exact h

end Papers.lipics_ccc_2018_9
end
end
