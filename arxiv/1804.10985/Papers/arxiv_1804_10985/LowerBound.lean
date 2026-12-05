module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Brázdil, Krishnendu Chatterjee,
   Antonín Kučera, Petr Novotný, Dominik Velan, Florian Zuleger, "Efficient Algorithms for
   Asymptotic Bounds on Termination Time in VASS", arXiv:1804.10985,
   https://arxiv.org/abs/1804.10985. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1804_10985.Algorithm
public import Papers.arxiv_1804_10985.CompensatingPath
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Lower Bounds and Non-Strongly Connected VASSs

Formalizes Theorem `thm:omega-bound` (`main.tex:1074-1080`) and the non-strongly connected VASS
lemma (`main.tex:1385-1398`) from `arXiv:1804.10985`:
*Efficient Algorithms for Asymptotic Bounds on Termination Time in VASS*.

## Main definitions

* `Papers.arxiv_1804_10985.maxSCCComplexity`: `max_{R ∈ sccs(A)} termComplexity_R(n)`
  (`main.tex:1388-1389`).

## Main results

* `Papers.arxiv_1804_10985.omega_of_decompose_eq_nat`,
  `Papers.arxiv_1804_10985.omega_of_classify_bound`: Theorem `thm:omega-bound`
  (`main.tex:1074-1080`), proving `termComplexity_A ∈ Ω(n^k)` whenever Algorithm 1 outputs
  `(k, tight)` on a strongly connected VASS `A`.
* `Papers.arxiv_1804_10985.nonSC_omega_max_sccs`,
  `Papers.arxiv_1804_10985.nonSC_bigO_max_sccs_of_positive_qrf`: non-strongly connected VASS
  lemma (`main.tex:1385-1398`).
-/

public section

namespace Papers.arxiv_1804_10985

open Finset VASS

variable {d : ℕ} {Q : Type*}

/-! ### Theorem `thm:omega-bound` (`main.tex:1074-1080`) -/

private theorem isValidComp_repeatCycle_threshold {A : VASS d Q} {C : VPath A} (hcyc : C.IsCycle)
    {thr a : ℕ}
    (hValidOne : ∀ v : Fin d → ℕ, (∀ i : Fin d, thr ≤ v i) → A.IsValidComp v C)
    (ha : ∀ i : Fin d, -(a : ℤ) ≤ C.effect i)
    {r : ℕ} {v₀ : Fin d → ℕ} (hv₀ : ∀ i : Fin d, thr + r * a ≤ v₀ i) :
    A.IsValidComp v₀ (C.repeatCycle hcyc r) := by
  induction r generalizing v₀ with
  | zero =>
    rw [C.repeatCycle_zero hcyc]
    exact A.isValidComp_nil C.start C.start_mem v₀
  | succ r ih =>
    rw [C.repeatCycle_succ hcyc r, isValidComp_append_iff]
    have hCvalid : A.IsValidComp v₀ C := hValidOne v₀ fun i =>
      le_trans (Nat.le_add_right thr _) (hv₀ i)
    refine ⟨hCvalid, ih fun i => ?_⟩
    have hcast := A.compEndVec_cast hCvalid i
    have hbound : ((thr + (r + 1) * a : ℕ) : ℤ) ≤ (v₀ i : ℤ) := Int.ofNat_le.mpr (hv₀ i)
    have heff := ha i
    have hgoal : ((thr + r * a : ℕ) : ℤ) ≤ (A.compEndVec v₀ C i : ℤ) := by
      rw [hcast]; push_cast at hbound ⊢; linarith
    exact Int.ofNat_le.mp hgoal

private theorem exists_validComp_of_lt_termComplexity [NeZero d] {A : VASS d Q} {n L : ℕ}
    (hlt : (L : ℕ∞) < A.termComplexity n) :
    ∃ π : VPath A, A.IsValidComp (fun _ => n) π ∧ L < π.length := by
  rw [A.termComplexity_eq_iSup_const n, lt_iSup_iff] at hlt
  rcases hlt with ⟨p, hlt⟩
  rw [lt_iSup_iff] at hlt
  rcases hlt with ⟨_, hlt⟩
  rw [VASS.lt_pathLen_iff] at hlt
  rcases hlt with ⟨π, _, hvalid, hlen⟩
  exact ⟨π, hvalid, by exact_mod_cast hlen⟩

/-- Polynomial lower bound `termComplexity(n) ∈ Ω(n^k)` whenever `decompose A = k` on a strongly
connected VASS `A` (`thm:omega-bound`, `main.tex:1074-1080`). -/
theorem omega_of_decompose_eq_nat [NeZero d] {A : VASS d Q} (hSC : A.StronglyConnected)
    {k : ℕ} (hk : decompose A = k) :
    IsOmega A.termComplexity (fun n => n ^ k) := by
  classical
  suffices h : ∀ n (A : VASS d Q) (k : ℕ), A.transitions.card ≤ n →
      A.StronglyConnected → decompose A = k → IsOmega A.termComplexity (fun m => m ^ k) from
    h A.transitions.card A k le_rfl hSC hk
  intro n
  induction n with
  | zero =>
    intro A _ hcard _ _
    have := A.transitions_nonempty.card_pos; omega
  | succ n ih =>
    intro A k hcard hSC hk
    by_cases hAll : neutralTransitions A = A.transitions
    · rw [decompose_eq_top_of_all_neutral hAll] at hk
      exact absurd hk.symm (ENat.natCast_ne_top k)
    · by_cases hEmpty : neutralTransitions A = ∅
      · rw [decompose_eq_one_of_neutral_empty hEmpty] at hk
        have hk1 : k = 1 := (Nat.cast_injective hk).symm
        subst hk1
        obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
        have hfQRF : f.IsQRF A := ((isMaxRankedQRF_iff_ranked_eq A f).mp hfMax).1
        have hfRF : f.IsRF A := ⟨hfQRF.1, fun t ht => by
          rcases hfQRF.2 t ht with hr | hn
          · exact hr
          · have hnt := (isMaxRankedQRF_neutral_iff hfMax ht).mp hn
            rw [hEmpty] at hnt; simp at hnt⟩
        obtain ⟨c, hopt⟩ := (lpRBounded_iff_exists_lpROptimal A).mp
          ((lpRBounded_iff_exists_rf A).mpr ⟨f, hfRF⟩)
        obtain ⟨b, hb, N, hN⟩ := (precise_complexity_bounded hSC hopt).2.2.2.2
        refine ⟨b, hb, N, fun m hm r hr => ?_⟩
        simpa [pow_one] using hN m hm r hr
      · rw [decompose_eq_one_add_sup hAll hEmpty] at hk
        have hNonempty : (sccsOf A.states (neutralTransitions A)).Nonempty :=
          sccsOf_neutralTransitions_nonempty (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        have hSupNe : (sccsOf A.states (neutralTransitions A)).sup decompose ≠ ⊤ := fun htop => by
          rw [htop] at hk; simp at hk
        let k' : ℕ := ((sccsOf A.states (neutralTransitions A)).sup decompose).toNat
        have hkEq : k = k' + 1 := by
          rw [← ENat.natCast_toNat hSupNe] at hk
          have : (1 + k' : ℕ) = k := Nat.cast_injective (by simpa [Nat.cast_add] using hk)
          omega
        obtain ⟨A', hA'mem, hA'eq⟩ := Finset.exists_mem_eq_sup' hNonempty decompose
        have hA'dec : decompose A' = k' := by
          rw [← hA'eq, Finset.sup'_eq_sup hNonempty, ENat.natCast_toNat hSupNe]
        have hA'SC : A'.StronglyConnected := (mem_sccsOf_iff.mp hA'mem).2.1
        have hA'Sub : A'.IsSubVASS A :=
          ⟨(mem_sccsOf_iff.mp hA'mem).1.1,
            (mem_sccsOf_iff.mp hA'mem).1.2.trans (neutralTransitions_subset A)⟩
        have hA'card : A'.transitions.card < A.transitions.card :=
          lt_of_le_of_lt (Finset.card_le_card (mem_sccsOf_iff.mp hA'mem).1.2)
            (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨neutralTransitions_subset A, hAll⟩))
        have hIH : IsOmega A'.termComplexity (fun m => m ^ k') :=
          ih A' k' (by omega) hA'SC hA'dec
        have hA'Term : A'.IsTerminating := terminating_of_decompose_ne_top hA'SC
          (by rw [hA'dec]; exact ENat.natCast_ne_top k')
        obtain ⟨b', hb'Pos, M₀, hM₀⟩ := hIH
        obtain ⟨f, hfMax⟩ := exists_maxRankedQRF A
        obtain ⟨δ, hδPos, hCompens⟩ := exists_compensating_path hSC hfMax
        obtain ⟨p₀, hp₀⟩ := A.states_nonempty
        let Qmax : ℕ := A.states.card * A.maxUpdate
        let Estep : ℕ := (d + 4) * Qmax + 1
        let Kthr : ℕ := Nat.ceil δ + 2
        let Cthr : ℕ := Kthr * Qmax + Estep + 4 * Qmax
        have hEstepPos : 0 < Estep := Nat.succ_pos _
        have hKthrPos : 0 < Kthr := by dsimp [Kthr]; omega
        let M₁ : ℕ := max (max M₀ 1) (Nat.ceil (4 / b') + 1)
        let N₀ : ℕ := max (max (4 * Cthr) (4 * Estep)) (8 * Kthr * M₁)
        let b : ℝ := (b' / 2) / ((4 * (Estep : ℝ)) * ((8 * (Kthr : ℝ)) ^ k'))
        have hbPos : 0 < b := by positivity
        refine ⟨b, hbPos, N₀, fun m hm r hr => ?_⟩
        have hmCthr : 4 * Cthr ≤ m :=
          le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
        have hmEstep : 4 * Estep ≤ m :=
          le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
        have hmKthr : 8 * Kthr * M₁ ≤ m := le_trans (le_max_right _ _) hm
        let mSub : ℕ := m / (4 * Kthr)
        let R : ℕ := m / (2 * Estep)
        have hmSubGe : M₁ ≤ mSub := by
          have h1 : (4 * Kthr) * M₁ ≤ m := by nlinarith
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
        have hmSubM₀ : M₀ ≤ mSub := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmSubGe
        have hmSub1 : 1 ≤ mSub := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmSubGe
        have hmSub4 : 4 / b' ≤ (mSub : ℝ) := by
          have h1 : Nat.ceil (4 / b') + 1 ≤ mSub := le_trans (le_max_right _ _) hmSubGe
          have h2 : 4 / b' ≤ (Nat.ceil (4 / b') : ℝ) := Nat.le_ceil _
          have h3 : ((Nat.ceil (4 / b') + 1 : ℕ) : ℝ) ≤ (mSub : ℝ) := by exact_mod_cast h1
          push_cast at h3; linarith
        have hTermSub := hM₀ mSub hmSubM₀ (A'.termComplexity mSub).toNat
          (ENat.natCast_toNat (hA'Term mSub)).symm
        have hk'Pos : 1 ≤ k' := (decompose_range_of_eq_nat hA'SC hA'dec).1
        have hPowGe1 : (mSub : ℝ) ≤ ((mSub ^ k' : ℕ) : ℝ) := by
          have h1 : mSub ^ 1 ≤ mSub ^ k' := Nat.pow_le_pow_right hmSub1 hk'Pos
          simpa using (Nat.cast_le (α := ℝ)).mpr h1
        have hB'Ge2 : 2 ≤ b' * ((mSub ^ k' : ℕ) : ℝ) := by
          have h1 : 4 ≤ b' * (mSub : ℝ) := by
            have := (div_le_iff₀ hb'Pos).mp hmSub4; linarith
          have h2 : b' * (mSub : ℝ) ≤ b' * ((mSub ^ k' : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hPowGe1 hb'Pos.le
          linarith
        let Ltarget : ℕ := Nat.floor ((b' / 2) * ((mSub ^ k' : ℕ) : ℝ))
        have hLlt : (Ltarget : ℕ∞) < A'.termComplexity mSub := by
          rw [← ENat.natCast_toNat (hA'Term mSub)]
          have hNat : Ltarget < (A'.termComplexity mSub).toNat := by
            have h1 : (Ltarget : ℝ) ≤ (b' / 2) * ((mSub ^ k' : ℕ) : ℝ) :=
              Nat.floor_le (by positivity)
            have h2 : (Ltarget : ℝ) < ((A'.termComplexity mSub).toNat : ℝ) := by linarith
            exact_mod_cast h2
          exact_mod_cast hNat
        obtain ⟨β, hβValid, hβLen⟩ := exists_validComp_of_lt_termComplexity hLlt
        -- Close `β` inside `A'` into a cycle `πSubA'` via a simple path `τ` of length `< |Q|`.
        obtain ⟨τ₀, hτ₀s, hτ₀e, _⟩ := hA'SC β.endState β.endState_mem β.start β.start_mem
        obtain ⟨τ, hτs, hτe, _, hτLen⟩ := exists_simple_path_of_path τ₀
        rw [hτ₀s] at hτs; rw [hτ₀e] at hτe
        let πSubA' := β.append τ hτs.symm
        let πm : VPath A := πSubA'.mapSub hA'Sub.1 hA'Sub.2
        have hπmCyc : πm.IsCycle := by
          refine ⟨?_, by simp [πm, πSubA', hτe]⟩
          simp only [πm, πSubA', VPath.mapSub_length, VPath.append_length]
          omega
        have hπmZero : ∑ i : Fin d, f.normal i * (πm.effect i : ℚ) = 0 := by
          rw [← LinearMapVASS.sum_delta_cycle f hπmCyc]
          refine List.sum_eq_zero fun x hx => ?_
          rcases List.mem_map.mp hx with ⟨e, he, rfl⟩
          have heNeut : e ∈ neutralTransitions A :=
            (mem_sccsOf_iff.mp hA'mem).1.2 (πSubA'.edges_mem e he)
          exact (isMaxRankedQRF_neutral_iff hfMax (neutralTransitions_subset A heNeut)).mpr heNeut
        have hτLenQ : τ.length ≤ A.states.card :=
          hτLen.le.trans (Finset.card_le_card hA'Sub.1)
        have hA'maxLe : A'.maxUpdate ≤ A.maxUpdate := Finset.sup_mono hA'Sub.2
        let m' : ℕ := mSub + Qmax
        have hπmGe : ∀ i : Fin d, -(m' : ℤ) ≤ πm.effect i := by
          intro i
          have hβEff : -(mSub : ℤ) ≤ β.effect i := by
            have hk1 := hβValid β.length le_rfl i
            have htk : (β.take β.length).effect = β.effect := by
              rw [VPath.take_length_self]
            rw [htk] at hk1; linarith
          have hτEff : -(Qmax : ℤ) ≤ τ.effect i := by
            have h1 := τ.neg_length_mul_maxUpdate_le_effect i
            have h2 : (τ.length : ℤ) * (A'.maxUpdate : ℤ) ≤ (Qmax : ℤ) := by
              exact_mod_cast Nat.mul_le_mul hτLenQ hA'maxLe
            linarith
          have heq : πm.effect i = β.effect i + τ.effect i := by simp [πm, πSubA']
          dsimp [m']; linarith
        obtain ⟨ϱ, hϱComp, hϱPref⟩ := hCompens m' πm hπmCyc hπmZero hπmGe
        -- Connect `p₀ → πm.start`, `πm.endState → ϱ.start`, `ϱ.endState → p₀` by simple paths.
        obtain ⟨σ₁₀, hσ₁s, hσ₁e, _⟩ := hSC p₀ hp₀ πm.start πm.start_mem
        obtain ⟨σ₁, hσ₁s', hσ₁e', _, hσ₁Len⟩ := exists_simple_path_of_path σ₁₀
        rw [hσ₁s] at hσ₁s'; rw [hσ₁e] at hσ₁e'
        obtain ⟨σ₂₀, hσ₂s, hσ₂e, _⟩ := hSC πm.endState πm.endState_mem ϱ.start ϱ.start_mem
        obtain ⟨σ₂, hσ₂s', hσ₂e', _, hσ₂Len⟩ := exists_simple_path_of_path σ₂₀
        rw [hσ₂s] at hσ₂s'; rw [hσ₂e] at hσ₂e'
        obtain ⟨σ₃₀, hσ₃s, hσ₃e, _⟩ := hSC ϱ.endState ϱ.endState_mem p₀ hp₀
        obtain ⟨σ₃, hσ₃s', hσ₃e', _, hσ₃Len⟩ := exists_simple_path_of_path σ₃₀
        rw [hσ₃s] at hσ₃s'; rw [hσ₃e] at hσ₃e'
        let P1 := σ₁.append πm hσ₁e'
        let P2 := P1.append σ₂ (by simpa [P1] using hσ₂s'.symm)
        let P3 := P2.append ϱ (by simpa [P2] using hσ₂e')
        let Θ := P3.append σ₃ (by simpa [P3] using hσ₃s'.symm)
        have hΘCyc : Θ.IsCycle := by
          refine ⟨?_, by simp [Θ, P3, P2, P1, hσ₁s', hσ₃e']⟩
          have := hπmCyc.1
          simp only [Θ, P3, P2, P1, VPath.append_length]; omega
        have hσ₁Eff : ∀ i : Fin d, -(Qmax : ℤ) ≤ σ₁.effect i := fun i => by
          have h1 := σ₁.neg_length_mul_maxUpdate_le_effect i
          have h2 : (σ₁.length : ℤ) * (A.maxUpdate : ℤ) ≤ (Qmax : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hσ₁Len.le
          linarith
        have hσ₂Eff : ∀ i : Fin d, -(Qmax : ℤ) ≤ σ₂.effect i := fun i => by
          have h1 := σ₂.neg_length_mul_maxUpdate_le_effect i
          have h2 : (σ₂.length : ℤ) * (A.maxUpdate : ℤ) ≤ (Qmax : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hσ₂Len.le
          linarith
        have hσ₃Eff : ∀ i : Fin d, -(Qmax : ℤ) ≤ σ₃.effect i := fun i => by
          have h1 := σ₃.neg_length_mul_maxUpdate_le_effect i
          have h2 : (σ₃.length : ℤ) * (A.maxUpdate : ℤ) ≤ (Qmax : ℤ) := by
            exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hσ₃Len.le
          linarith
        have hCompZ : ∀ i : Fin d, -(((d + 1) * Qmax : ℕ) : ℤ) ≤ πm.effect i + ϱ.effect i := by
          intro i
          have h1 := hϱComp i
          have hEqMul : (d + 1) * A.states.card * A.maxUpdate = (d + 1) * Qmax := by
            dsimp [Qmax]; ring
          rwa [hEqMul] at h1
        have hEstepEq : (Estep : ℤ) = (((d + 1) * Qmax : ℕ) : ℤ) + 3 * (Qmax : ℤ) + 1 := by
          dsimp [Estep]; ring
        have hΘEff : ∀ i : Fin d, -(Estep : ℤ) ≤ Θ.effect i := by
          intro i
          have hEq : Θ.effect i =
              σ₁.effect i + (πm.effect i + ϱ.effect i) + σ₂.effect i + σ₃.effect i := by
            simp [Θ, P3, P2, P1]; ring
          have h1 := hσ₁Eff i; have h2 := hσ₂Eff i; have h3 := hσ₃Eff i; have h4 := hCompZ i
          linarith
        have hKm2 : 2 * mSub ≤ Kthr * mSub :=
          Nat.mul_le_mul_right mSub (by dsimp [Kthr]; omega)
        have hΘValid : ∀ v : Fin d → ℕ, (∀ i : Fin d, Kthr * mSub + Cthr ≤ v i) →
            A.IsValidComp v Θ := by
          intro v hv
          have hσ₁V : A.IsValidComp v σ₁ := A.isValidComp_of_ge_length_mul_maxUpdate fun i => by
            have h1 : σ₁.length * A.maxUpdate ≤ Qmax := Nat.mul_le_mul_right _ hσ₁Len.le
            have h2 := hv i; dsimp [Cthr] at h2; omega
          let v1 := A.compEndVec v σ₁
          have hv1Ge : ∀ i : Fin d, v i - Qmax ≤ v1 i := fun i => by
            have hc : (v1 i : ℤ) = (v i : ℤ) + σ₁.effect i := A.compEndVec_cast hσ₁V i
            have h1 := hσ₁Eff i
            omega
          have hπmV : A.IsValidComp v1 πm := by
            rw [show πm = πSubA'.mapSub hA'Sub.1 hA'Sub.2 from rfl, isValidComp_sub hA'Sub,
              show πSubA' = β.append τ hτs.symm from rfl, isValidComp_append_iff]
            have hβV : A'.IsValidComp v1 β :=
              isValidComp_mono (fun i => by
                have h2 := hv i; have h3 := hv1Ge i; dsimp [Cthr] at h2; omega) hβValid
            refine ⟨hβV, A'.isValidComp_of_ge_length_mul_maxUpdate fun i => ?_⟩
            have hc := A'.compEndVec_cast hβV i
            have hβE : -(mSub : ℤ) ≤ β.effect i := by
              have hk1 := hβValid β.length le_rfl i
              have htk : (β.take β.length).effect = β.effect := by
                rw [VPath.take_length_self]
              rw [htk] at hk1; linarith
            have hτB : τ.length * A'.maxUpdate ≤ Qmax := Nat.mul_le_mul hτLenQ hA'maxLe
            have h2 := hv i; have h3 := hv1Ge i; dsimp [Cthr] at h2
            omega
          have hP1V : A.IsValidComp v P1 := (isValidComp_append_iff hσ₁e').mpr ⟨hσ₁V, hπmV⟩
          let v2 := A.compEndVec v P1
          have hσ₂V : A.IsValidComp v2 σ₂ := A.isValidComp_of_ge_length_mul_maxUpdate fun i => by
            have hc : (v2 i : ℤ) = (v i : ℤ) + P1.effect i := A.compEndVec_cast hP1V i
            have hP1e : P1.effect i = σ₁.effect i + πm.effect i := by simp [P1]
            have h1 := hσ₁Eff i
            have hπe : -((mSub + Qmax : ℕ) : ℤ) ≤ πm.effect i := hπmGe i
            have hσ2B : σ₂.length * A.maxUpdate ≤ Qmax := Nat.mul_le_mul_right _ hσ₂Len.le
            have h2 := hv i; dsimp [Cthr] at h2
            omega
          have hP2V : A.IsValidComp v P2 := (isValidComp_append_iff _).mpr ⟨hP1V, hσ₂V⟩
          let v3 := A.compEndVec v P2
          have hϱV : A.IsValidComp v3 ϱ := by
            intro p hp i
            have hc : (v3 i : ℤ) = (v i : ℤ) + P2.effect i := A.compEndVec_cast hP2V i
            have hP2e : P2.effect i = σ₁.effect i + πm.effect i + σ₂.effect i := by simp [P2, P1]
            have h1 := hσ₁Eff i; have h2s := hσ₂Eff i
            have hπe := hπmGe i
            have hPrefR := hϱPref p hp i
            have hδLe : δ * (m' : ℝ) ≤ ((Nat.ceil δ * m' : ℕ) : ℝ) := by
              push_cast; exact mul_le_mul_of_nonneg_right (Nat.le_ceil δ) (Nat.cast_nonneg _)
            have hPrefZ : -((Nat.ceil δ * m' : ℕ) : ℤ) ≤ (ϱ.take p).effect i := by
              have hR : -((Nat.ceil δ * m' : ℕ) : ℝ) ≤ ((ϱ.take p).effect i : ℝ) := by linarith
              exact_mod_cast hR
            have h2Z : ((Kthr * mSub + Cthr : ℕ) : ℤ) ≤ (v i : ℤ) := Int.ofNat_le.mpr (hv i)
            dsimp [Kthr, Cthr, m'] at h2Z hπe hPrefZ
            linarith
          have hP3V : A.IsValidComp v P3 := (isValidComp_append_iff _).mpr ⟨hP2V, hϱV⟩
          let v4 := A.compEndVec v P3
          have hσ₃V : A.IsValidComp v4 σ₃ := A.isValidComp_of_ge_length_mul_maxUpdate fun i => by
            have hc : (v4 i : ℤ) = (v i : ℤ) + P3.effect i := A.compEndVec_cast hP3V i
            have hP3e : P3.effect i = σ₁.effect i + (πm.effect i + ϱ.effect i) + σ₂.effect i := by
              simp [P3, P2, P1]; ring
            have h1 := hσ₁Eff i; have h2s := hσ₂Eff i; have h4 := hCompZ i
            have hσ3B : (σ₃.length * A.maxUpdate : ℤ) ≤ (Qmax : ℤ) := by
              exact_mod_cast Nat.mul_le_mul_right A.maxUpdate hσ₃Len.le
            have h2Z : ((Kthr * mSub + Cthr : ℕ) : ℤ) ≤ (v i : ℤ) := Int.ofNat_le.mpr (hv i)
            have hCthrZ : (Cthr : ℤ) = (Kthr * Qmax : ℕ) + (Estep : ℤ) + 4 * (Qmax : ℤ) := rfl
            have hgoalZ : ((σ₃.length * A.maxUpdate : ℕ) : ℤ) ≤ (v4 i : ℤ) := by
              push_cast at h2Z hσ3B ⊢
              linarith
            exact_mod_cast hgoalZ
          exact (isValidComp_append_iff _).mpr ⟨hP3V, hσ₃V⟩
        have hStartLe : ∀ i : Fin d, Kthr * mSub + Cthr + R * Estep ≤ m := fun _ => by
          have hKm : Kthr * mSub ≤ m / 4 := by
            have h1 : mSub * (4 * Kthr) ≤ m := Nat.div_mul_le_self m (4 * Kthr)
            have h2 : 4 * (Kthr * mSub) = mSub * (4 * Kthr) := by ring
            omega
          have hRe : R * Estep ≤ m / 2 := by
            have h1 : R * (2 * Estep) ≤ m := Nat.div_mul_le_self m (2 * Estep)
            have h2 : 2 * (R * Estep) = R * (2 * Estep) := by ring
            omega
          omega
        have hRepV := isValidComp_repeatCycle_threshold hΘCyc hΘValid hΘEff hStartLe
        have hLenLe := A.length_le_termComplexity hRepV
        rw [vecSize_const m, hr, VPath.repeatCycle_length] at hLenLe
        have hNat : R * Θ.length ≤ r := by exact_mod_cast hLenLe
        have hΘLenGe : Ltarget + 1 ≤ Θ.length := by
          have h1 : β.length ≤ Θ.length := by
            simp only [Θ, P3, P2, P1, πm, πSubA', VPath.append_length, VPath.mapSub_length]
            omega
          omega
        have hRR : (m : ℝ) / (4 * (Estep : ℝ)) ≤ (R : ℝ) := by
          have h1 : m < (R + 1) * (2 * Estep) := by
            have hdiv : (2 * Estep) * R + m % (2 * Estep) = m := Nat.div_add_mod m (2 * Estep)
            have hmod : m % (2 * Estep) < 2 * Estep := Nat.mod_lt m (by positivity)
            nlinarith only [hdiv, hmod]
          have h1R : (m : ℝ) < ((R : ℝ) + 1) * (2 * (Estep : ℝ)) := by exact_mod_cast h1
          have hmR : 4 * (Estep : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmEstep
          have h4E : 0 < 4 * (Estep : ℝ) := by
            exact mul_pos (by norm_num) (Nat.cast_pos.mpr hEstepPos)
          rw [div_le_iff₀ h4E]
          linarith only [h1R, hmR]
        have hmSubR : (m : ℝ) / (8 * (Kthr : ℝ)) ≤ (mSub : ℝ) := by
          have h1 : m < (mSub + 1) * (4 * Kthr) := by
            have hdiv : (4 * Kthr) * mSub + m % (4 * Kthr) = m := Nat.div_add_mod m (4 * Kthr)
            have hmod : m % (4 * Kthr) < 4 * Kthr := Nat.mod_lt m (by positivity)
            nlinarith only [hdiv, hmod]
          have h1R : (m : ℝ) < ((mSub : ℝ) + 1) * (4 * (Kthr : ℝ)) := by exact_mod_cast h1
          have hmR : 8 * (Kthr : ℝ) ≤ (m : ℝ) := by
            have hM1 : 1 ≤ M₁ := le_trans (le_max_right _ _) (le_max_left _ _)
            have : 8 * Kthr ≤ m := by nlinarith only [hmKthr, hM1]
            exact_mod_cast this
          have h8K : 0 < 8 * (Kthr : ℝ) :=
            mul_pos (by norm_num) (Nat.cast_pos.mpr hKthrPos)
          rw [div_le_iff₀ h8K]
          linarith only [h1R, hmR]
        have hΘR : (b' / 2) * ((m : ℝ) / (8 * (Kthr : ℝ))) ^ k' ≤ (Θ.length : ℝ) := by
          have h1 : (b' / 2) * ((mSub ^ k' : ℕ) : ℝ) < ((Ltarget + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
          have h2 : ((Ltarget + 1 : ℕ) : ℝ) ≤ (Θ.length : ℝ) := by exact_mod_cast hΘLenGe
          have h3 : ((m : ℝ) / (8 * (Kthr : ℝ))) ^ k' ≤ ((mSub ^ k' : ℕ) : ℝ) := by
            push_cast
            exact pow_le_pow_left₀
              (div_nonneg (Nat.cast_nonneg m) (by positivity)) hmSubR k'
          have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ b' / 2 by linarith only [hb'Pos])
          linarith only [h1, h2, h4]
        have hProdR : ((m : ℝ) / (4 * (Estep : ℝ))) *
            ((b' / 2) * ((m : ℝ) / (8 * (Kthr : ℝ))) ^ k') ≤ (r : ℝ) := by
          have h1 : ((R : ℝ) * (Θ.length : ℝ)) ≤ (r : ℝ) := by exact_mod_cast hNat
          exact (mul_le_mul hRR hΘR (by positivity) (Nat.cast_nonneg R)).trans h1
        have hEq : b * ((m ^ k : ℕ) : ℝ) =
            ((m : ℝ) / (4 * (Estep : ℝ))) * ((b' / 2) * ((m : ℝ) / (8 * (Kthr : ℝ))) ^ k') := by
          rw [hkEq, Nat.cast_pow, pow_succ', div_pow]
          dsimp [b]
          ring
        rw [hEq]
        exact hProdR

/-- **Theorem `thm:omega-bound`** (`main.tex:1074-1080`):
If Algorithm 1 returns `(k, tight)` on a strongly connected VASS `A`, then `1 ≤ k ≤ d` and
`termComplexity(n) ∈ Ω(n^k)`. -/
theorem omega_of_classify_bound [NeZero d] {A : VASS d Q} (hSC : A.StronglyConnected)
    {k : ℕ} {tight : Bool} (h : classifyVASS A = .bound k tight) :
    (1 ≤ k ∧ k ≤ d) ∧ IsOmega A.termComplexity (fun n => n ^ k) := by
  obtain ⟨hk, _⟩ := (classifyVASS_eq_bound_iff A k tight).mp h
  exact ⟨decompose_range_of_eq_nat hSC hk, omega_of_decompose_eq_nat hSC hk⟩

/-! ### Non-Strongly Connected VASS Lemma (`main.tex:1385-1398`) -/

/-- Maximum termination complexity over all SCCs of `A`:
`max_{R ∈ sccs(A)} termComplexity_R(n)` (`main.tex:1388-1389`). -/
noncomputable def maxSCCComplexity (A : VASS d Q) (n : ℕ) : ℕ∞ :=
  A.sccs.sup fun R => R.termComplexity n

/-- **Non-strongly connected VASS Lemma, Part 1** (`main.tex:1385-1388`):
`term_A ∈ Ω(max_{R ∈ sccs(A)} term_R)`. -/
theorem nonSC_omega_max_sccs (A : VASS d Q) :
    IsOmegaENat A.termComplexity (maxSCCComplexity A) := by
  refine ⟨1, zero_lt_one, 0, fun n _ m hm => ?_⟩
  have hle : maxSCCComplexity A n ≤ A.termComplexity n := by
    rw [maxSCCComplexity, Finset.sup_le_iff]
    intro R hR
    exact termComplexity_le_of_sub (mem_sccs_iff.mp hR).isSubVASS n
  rw [hm] at hle
  have hne : maxSCCComplexity A n ≠ ⊤ := fun htop => by
    rw [htop, top_le_iff] at hle
    exact ENat.natCast_ne_top m hle
  refine ⟨(maxSCCComplexity A n).toNat, (ENat.natCast_toNat hne).symm, ?_⟩
  rw [← ENat.natCast_toNat hne] at hle
  have hNat : (maxSCCComplexity A n).toNat ≤ m := by exact_mod_cast hle
  simpa using (Nat.cast_le (α := ℝ)).mpr hNat

/-- **Non-strongly connected VASS Lemma, Part 2** (`main.tex:1389-1398`):
If every SCC `R` of `A` admits a positive QRF, then `term_A ∈ O(max_{R ∈ sccs(A)} term_R)`. -/
theorem nonSC_bigO_max_sccs_of_positive_qrf [NeZero d] (A : VASS d Q)
    (hPos : ∀ R ∈ A.sccs, ∃ g : LinearMapVASS d Q, g.IsQRF R ∧ g.IsPositive) :
    IsBigOENat A.termComplexity (maxSCCComplexity A) := by
  classical
  by_cases hAllTerm : ∀ R ∈ A.sccs, decompose R ≠ ⊤
  · let kmax : ℕ := A.sccs.sup' A.sccs_nonempty fun R => (decompose R).toNat
    obtain ⟨R₀, hR₀, hkmaxEq⟩ := Finset.exists_mem_eq_sup' A.sccs_nonempty
      fun R => (decompose R).toNat
    have hR₀Dec : decompose R₀ = kmax := by
      have h1 : kmax = (decompose R₀).toNat := hkmaxEq
      rw [h1, ENat.natCast_toNat (hAllTerm R₀ hR₀)]
    have hR₀Omega : IsOmega R₀.termComplexity (fun n => n ^ kmax) :=
      omega_of_decompose_eq_nat (mem_sccs_iff.mp hR₀).stronglyConnected hR₀Dec
    have hEx : ∀ R : A.sccs, ∃ P : ℕ × ℕ × ℕ, 1 ≤ P.2.1 ∧
        ∀ (v : Fin d → ℕ) (π : VPath R.1), R.1.IsValidComp v π →
          π.length ≤ P.1 * (vecSize v + 1) ^ kmax ∧
          vecSize (R.1.compEndVec v π) ≤ P.2.1 * vecSize v + P.2.2 := fun R => by
      obtain ⟨g, hg, hgPos⟩ := hPos R.1 R.2
      have hkR : decompose R.1 = (decompose R.1).toNat :=
        (ENat.natCast_toNat (hAllTerm R.1 R.2)).symm
      have hkRle : (decompose R.1).toNat ≤ kmax :=
        Finset.le_sup' (f := fun X : VASS d Q => (decompose X).toNat) R.2
      obtain ⟨CR, hCR⟩ := poly_length_bound_of_decompose_and_posQRF hkR hg hgPos
      obtain ⟨αR, βR, hα1, hαβ⟩ := vecSize_le_of_positive_isQRF hg hgPos
      refine ⟨(CR, αR, βR), hα1, fun v π hv =>
        ⟨(hCR v π hv).trans (Nat.mul_le_mul_left CR
          (Nat.pow_le_pow_right (Nat.succ_pos _) hkRle)), hαβ v π hv⟩⟩
    choose P hPα hP using hEx
    let Cmax : ℕ := Finset.univ.sup fun R : A.sccs => (P R).1
    let α : ℕ := max 1 (Finset.univ.sup fun R : A.sccs => (P R).2.1)
    let β : ℕ := Finset.univ.sup fun R : A.sccs => (P R).2.2
    have hα1 : 1 ≤ α := le_max_left _ _
    let B_len : ℕ → ℕ := fun s => Cmax * (s + 1) ^ kmax
    let B_size : ℕ → ℕ := fun s => α * s + β
    have hLenMono : Monotone B_len := fun x y hxy =>
      Nat.mul_le_mul_left Cmax (Nat.pow_le_pow_left (Nat.add_le_add_right hxy 1) kmax)
    have hSizeMono : Monotone B_size := fun x y hxy =>
      Nat.add_le_add_right (Nat.mul_le_mul_left α hxy) β
    have hSizeGe : ∀ s, s ≤ B_size s := fun s => by
      dsimp [B_size]; have : 1 * s ≤ α * s := Nat.mul_le_mul_right s hα1; omega
    have hSCCB : ∀ R ∈ sccsOf A.states A.transitions,
        ∀ (v : Fin d → ℕ) (π : VPath R), R.IsValidComp v π →
          π.length ≤ B_len (vecSize v) ∧ vecSize (R.compEndVec v π) ≤ B_size (vecSize v) := by
      intro R hR v π hv
      have hRscc : R ∈ A.sccs := mem_sccs_iff.mpr (mem_sccsOf_iff.mp hR)
      have h1 := hP ⟨R, hRscc⟩ v π hv
      have hC1 : (P ⟨R, hRscc⟩).1 ≤ Cmax :=
        Finset.le_sup (f := fun X : A.sccs => (P X).1) (Finset.mem_univ (⟨R, hRscc⟩ : A.sccs))
      have hαLe : (P ⟨R, hRscc⟩).2.1 ≤ α :=
        (Finset.le_sup (f := fun X : A.sccs => (P X).2.1)
          (Finset.mem_univ (⟨R, hRscc⟩ : A.sccs))).trans (le_max_right _ _)
      have hβLe : (P ⟨R, hRscc⟩).2.2 ≤ β :=
        Finset.le_sup (f := fun X : A.sccs => (P X).2.2) (Finset.mem_univ (⟨R, hRscc⟩ : A.sccs))
      refine ⟨h1.1.trans (Nat.mul_le_mul_right _ hC1), h1.2.trans ?_⟩
      exact Nat.add_le_add (Nat.mul_le_mul_right _ hαLe) hβLe
    let Qcard : ℕ := A.states.card
    let γ : ℕ := α ^ Qcard
    let δ : ℕ := Qcard * α ^ Qcard * (β + A.maxUpdate)
    let K : ℕ := γ + δ + 1
    let Cglob : ℕ := Qcard * (Cmax * K ^ kmax + 1)
    have hGlob : ∀ (v₀ : Fin d → ℕ) (π : VPath A), A.IsValidComp v₀ π →
        π.length ≤ Cglob * (vecSize v₀ + 1) ^ kmax := by
      intro v₀ π hv
      have h1 := (scc_path_bound hLenMono hSizeMono hSizeGe hSCCB v₀ π
        (fun t ht => π.edges_mem t ht) hv).1
      have hiter : (fun s => B_size s + A.maxUpdate)^[Qcard] (vecSize v₀) ≤ γ * vecSize v₀ + δ := by
        have hfun : (fun s => B_size s + A.maxUpdate) = fun s => α * s + (β + A.maxUpdate) := by
          funext s; dsimp [B_size]; ring
        rw [hfun]
        have haff : ∀ k s, (fun x => α * x + (β + A.maxUpdate))^[k] s ≤
            α ^ k * s + k * α ^ k * (β + A.maxUpdate) := fun k s => by
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Function.iterate_succ_apply']
            have hmul := Nat.mul_le_mul_left α ihk
            have hpow : 1 ≤ α ^ (k + 1) := Nat.one_le_pow (k + 1) α hα1
            have h2 : β + A.maxUpdate ≤ α ^ (k + 1) * (β + A.maxUpdate) :=
              Nat.le_mul_of_pos_left _ hpow
            have h3 : α * (α ^ k * s + k * α ^ k * (β + A.maxUpdate)) + (β + A.maxUpdate) =
                α ^ (k + 1) * s + k * α ^ (k + 1) * (β + A.maxUpdate) + (β + A.maxUpdate) := by
              ring
            have h4 : α ^ (k + 1) * s + (k + 1) * α ^ (k + 1) * (β + A.maxUpdate) =
                α ^ (k + 1) * s + k * α ^ (k + 1) * (β + A.maxUpdate) +
                  α ^ (k + 1) * (β + A.maxUpdate) := by ring
            omega
        exact haff Qcard (vecSize v₀)
      have hLin : γ * vecSize v₀ + δ + 1 ≤ K * (vecSize v₀ + 1) := by
        have h2 : K * (vecSize v₀ + 1) = γ * vecSize v₀ + (δ + 1) * vecSize v₀ + γ + δ + 1 := by
          dsimp [K]; ring
        omega
      have hPow : (γ * vecSize v₀ + δ + 1) ^ kmax ≤ K ^ kmax * (vecSize v₀ + 1) ^ kmax := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hLin kmax
      have hB := hLenMono hiter
      have hPos1 : 1 ≤ (vecSize v₀ + 1) ^ kmax := Nat.one_le_pow kmax _ (Nat.succ_pos _)
      have hmul1 : Cmax * (γ * vecSize v₀ + δ + 1) ^ kmax ≤
          Cmax * K ^ kmax * (vecSize v₀ + 1) ^ kmax := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left Cmax hPow
      have h2 : Qcard * (Cmax * (γ * vecSize v₀ + δ + 1) ^ kmax + 1) ≤
          Qcard * (Cmax * K ^ kmax * (vecSize v₀ + 1) ^ kmax + (vecSize v₀ + 1) ^ kmax) :=
        Nat.mul_le_mul_left Qcard (Nat.add_le_add hmul1 hPos1)
      have h3 : Qcard * (Cmax * K ^ kmax * (vecSize v₀ + 1) ^ kmax + (vecSize v₀ + 1) ^ kmax) =
          Cglob * (vecSize v₀ + 1) ^ kmax := by dsimp [Cglob]; ring
      exact h1.trans
        ((Nat.mul_le_mul_left Qcard (Nat.add_le_add_right hB 1)).trans (h2.trans_eq h3))
    obtain ⟨b, hbPos, N, hN⟩ := hR₀Omega
    let a : ℝ := ((Cglob * 2 ^ kmax + 1 : ℕ) : ℝ) / b
    have haPos : 0 < a := div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hbPos
    refine ⟨a, haPos, max N 1, fun n hn k hk => ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hAle : A.termComplexity n ≤ ((Cglob * (n + 1) ^ kmax : ℕ) : ℕ∞) := by
      rw [VASS.termComplexity_le_iff]
      intro p _ v hv π _ hvalid
      have h1 := hGlob v π hvalid
      rw [hv] at h1
      exact_mod_cast h1
    have hAne : A.termComplexity n ≠ ⊤ := fun htop => by
      rw [htop, top_le_iff] at hAle; exact ENat.natCast_ne_top _ hAle
    refine ⟨(A.termComplexity n).toNat, (ENat.natCast_toNat hAne).symm, ?_⟩
    rw [← ENat.natCast_toNat hAne] at hAle
    have hNatA : (A.termComplexity n).toNat ≤ Cglob * (n + 1) ^ kmax := by exact_mod_cast hAle
    have hn2 : n + 1 ≤ 2 * n := by omega
    have hPow2 : (n + 1) ^ kmax ≤ 2 ^ kmax * n ^ kmax := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hn2 kmax
    have hAup : ((A.termComplexity n).toNat : ℝ) ≤
        ((Cglob * 2 ^ kmax + 1 : ℕ) : ℝ) * ((n ^ kmax : ℕ) : ℝ) := by
      have h1 := Nat.mul_le_mul_left Cglob hPow2
      have h2 : Cglob * (2 ^ kmax * n ^ kmax) = (Cglob * 2 ^ kmax) * n ^ kmax := by ring
      have h3 : (Cglob * 2 ^ kmax) * n ^ kmax ≤ (Cglob * 2 ^ kmax + 1) * n ^ kmax :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h4 : (A.termComplexity n).toNat ≤ (Cglob * 2 ^ kmax + 1) * n ^ kmax := by omega
      exact_mod_cast h4
    have hR₀Le : R₀.termComplexity n ≤ (k : ℕ∞) :=
      hk ▸ Finset.le_sup (f := fun R : VASS d Q => R.termComplexity n) hR₀
    have hR₀Ne : R₀.termComplexity n ≠ ⊤ := fun htop => by
      rw [htop, top_le_iff] at hR₀Le; exact ENat.natCast_ne_top k hR₀Le
    have hR₀Low := hN n hnN (R₀.termComplexity n).toNat (ENat.natCast_toNat hR₀Ne).symm
    rw [← ENat.natCast_toNat hR₀Ne] at hR₀Le
    have hR₀Nat : (R₀.termComplexity n).toNat ≤ k := by exact_mod_cast hR₀Le
    have hkLow : b * ((n ^ kmax : ℕ) : ℝ) ≤ (k : ℝ) :=
      hR₀Low.trans (by exact_mod_cast hR₀Nat)
    have hMul := mul_le_mul_of_nonneg_left hkLow haPos.le
    have hCancel : a * (b * ((n ^ kmax : ℕ) : ℝ)) =
        ((Cglob * 2 ^ kmax + 1 : ℕ) : ℝ) * ((n ^ kmax : ℕ) : ℝ) := by
      dsimp [a]; field_simp [hbPos.ne']
    linarith
  · push Not at hAllTerm
    obtain ⟨R, hR, hRtop⟩ := hAllTerm
    have hRnt : ¬ R.IsTerminating :=
      nonterm_of_decompose_eq_top (mem_sccs_iff.mp hR).stronglyConnected hRtop
    rw [VASS.isTerminating_iff] at hRnt
    push Not at hRnt
    obtain ⟨n₀, hn₀⟩ := hRnt
    refine ⟨1, zero_lt_one, n₀, fun n hn k hk => ?_⟩
    exfalso
    have htopR : R.termComplexity n = ⊤ := top_unique (hn₀ ▸ R.termComplexity_mono hn)
    have hle : (⊤ : ℕ∞) ≤ maxSCCComplexity A n :=
      htopR ▸ Finset.le_sup (f := fun X : VASS d Q => X.termComplexity n) hR
    rw [hk, top_le_iff] at hle
    exact ENat.natCast_ne_top k hle

end Papers.arxiv_1804_10985
