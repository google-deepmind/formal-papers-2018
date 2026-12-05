module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Ivo Hedtke, Tilo Wiedera,
   "Exact Algorithms for the Maximum Planar Subgraph Problem: New Models and Experiments",
   arXiv:1804.07143, https://arxiv.org/abs/1804.07143. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Combinatorics.SimpleGraph.Basic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1804_07143.SchnyderTheory

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PaperLib.Combinatorics.StructuralDecomposition.KuratowskiSeparators
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
import PaperLib.Combinatorics.StructuralDecomposition.PlanarTwoSum
import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap
import Papers.arxiv_1804_07143.SchnyderSplice

/-!
# Section 4 (Necessity & Schnyder's Theorem): Planar Graphs Have Dimension at Most 3

Completes the proof of Schnyder's Theorem (`thm:Sch`, `main.tex:478–480`) in Section 4 of
Markus Chimani, Ivo Hedtke, and Tilo Wiedera (`arXiv:1804.07143`):

* `graphDim_le_three_of_isTopologicallyPlanar` (Schnyder Theorem 4.1): strong induction on
  `2`-connected near-triangulations combining `PlanarMap.splitAlongChord` and
  `deleteVertex_outer_char` with the splicing lemmas in `SchnyderSplice`.
* `schnyder_theorem`: `G.IsTopologicallyPlanar ↔ graphDim G ≤ 3`.
-/

public section

open SimpleGraph Equiv Equiv.Perm

namespace Papers.arxiv_1804_07143

section SchnyderNecessity

variable {V : Type*}

private theorem exists_isOuterSchnyder_nearTriangulation :
    ∀ (n : ℕ) {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → G.IsVertexConnected 2 → ∀ (M : PlanarMap G) (d_out : G.Dart),
      (∀ d : G.Dart, ¬ M.SameFace d d_out → (M.facePerm ^ 3) d = d) →
      ∃ (m : ℕ) (hm : 3 ≤ m) (u : Fin m → V) (R : Fin 3 → V → V → Prop),
        (M.facePerm ^ m) d_out = d_out ∧
        (∀ i : Fin m, u i = ((M.facePerm ^ ((i.1 + 1) % m)) d_out).fst) ∧
        IsOuterSchnyder G hm u R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G hn h2 M d_out htri
    classical
    obtain ⟨m, hm3, hper, hinj_dart, hc_inj, hc_adj, hsame⟩ := M.exists_faceCycle_enum h2 d_out
    let c : Fin m → V := fun i ↦ ((M.facePerm ^ i.1) d_out).fst
    let u : Fin m → V := fun i ↦ c ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
    have hu_inj : Function.Injective u := fun i j hij ↦ by
      have h1 := hc_inj hij
      have hval : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val h1
      apply Fin.ext
      by_cases hi : i.1 + 1 < m <;> by_cases hj : j.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval; omega
      · have hj' : j.1 + 1 = m := by omega
        rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at hval; omega
      · have hi' : i.1 + 1 = m := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at hval; omega
      · omega
    have hcard_ge3 : 3 ≤ Nat.card V := by
      cases nonempty_fintype V
      rw [Nat.card_eq_fintype_card]
      have hle := Fintype.card_le_of_injective u hu_inj
      rw [Fintype.card_fin] at hle; omega
    by_cases hn3 : n = 3
    · have hm_eq3 : m = 3 := by
        cases nonempty_fintype V
        have hle := Fintype.card_le_of_injective u hu_inj
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn, hn3] at hle
        omega
      subst hm_eq3
      obtain ⟨R, hOS⟩ := isOuterSchnyder_card_three (hn.trans hn3) u hu_inj
      exact ⟨3, le_rfl, u, R, hper, fun _ ↦ rfl, hOS⟩
    · have hn4 : 4 ≤ n := by omega
      -- Helper: powers of `M.facePerm` modulo `m`.
      have hpow_mod : ∀ k : ℕ, (M.facePerm ^ k) d_out = (M.facePerm ^ (k % m)) d_out := by
        intro k
        have hdiv : ∀ q r : ℕ, (M.facePerm ^ (m * q + r)) d_out = (M.facePerm ^ r) d_out := by
          intro q r
          induction q with
          | zero => simp
          | succ q ihq =>
            rw [show m * (q + 1) + r = m + (m * q + r) by ring, pow_add, Perm.mul_apply, ihq,
              ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
        simpa [Nat.div_add_mod] using hdiv (k / m) (k % m)
      have houter_snd : ∀ i : Fin m,
          ((M.facePerm ^ i.1) d_out).snd = ((M.facePerm ^ ((i.1 + 1) % m)) d_out).fst := fun i ↦ by
        rw [← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ', hpow_mod]
      -- Case split on whether the outer face has an internal chord.
      by_cases hchord : ∃ (a b : Fin m), a.1 + 2 ≤ b.1 ∧ ¬(a.1 = 0 ∧ b.1 = m - 1) ∧
        G.Adj (u a) (u b)
      · obtain ⟨a, b, hab_ge, hnot_base, hadj⟩ := hchord
        let b_u : G.Dart := (M.facePerm ^ ((b.1 + 1) % m)) d_out
        let b_w : G.Dart := (M.facePerm ^ ((a.1 + 1) % m)) d_out
        let e : G.Dart := ⟨(u b, u a), hadj.symm⟩
        have hsf_bu : M.SameFace d_out b_u := ⟨(((b.1 + 1) % m : ℕ) : ℤ), by rw [zpow_natCast]⟩
        have hsf_bw : M.SameFace d_out b_w := ⟨(((a.1 + 1) % m : ℕ) : ℤ), by rw [zpow_natCast]⟩
        have hface : M.SameFace b_u b_w := (M.sameFace_symm hsf_bu).trans hsf_bw
        have hnot_e : ¬ M.SameFace b_u e := by
          intro hsf
          obtain ⟨k, hk⟩ := (hsame e).mp (hsf_bu.trans hsf)
          have hk_eq : k = ⟨(b.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
            hc_inj (by change ((M.facePerm ^ k.1) d_out).fst = u b; rw [hk])
          have he_eq : e = b_u := by rw [← hk, hk_eq]
          have hsnd : u a = u ⟨(b.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
            have h1 := congrArg (fun d : G.Dart ↦ d.snd) he_eq
            change u a = b_u.snd at h1
            rw [h1]
            have h2 := houter_snd ⟨(b.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
            dsimp only [u, c]; rw [h2]
          have hval : a.1 = (b.1 + 1) % m := congrArg Fin.val (hu_inj hsnd)
          by_cases hbm : b.1 + 1 < m
          · rw [Nat.mod_eq_of_lt hbm] at hval; omega
          · have hbm' : b.1 = m - 1 := by omega
            rw [show b.1 + 1 = m by omega, Nat.mod_self] at hval
            exact hnot_base ⟨hval, hbm'⟩
        have hnot_es : ¬ M.SameFace b_u e.symm := by
          intro hsf
          obtain ⟨k, hk⟩ := (hsame e.symm).mp (hsf_bu.trans hsf)
          have hk_eq : k = ⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
            hc_inj (by change ((M.facePerm ^ k.1) d_out).fst = u a; rw [hk]; rfl)
          have he_eq : e.symm = b_w := by rw [← hk, hk_eq]
          have hsnd : u b = u ⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
            have h1 := congrArg (fun d : G.Dart ↦ d.snd) he_eq
            change u b = b_w.snd at h1
            rw [h1]
            have h2 := houter_snd ⟨(a.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
            dsimp only [u, c]; rw [h2]
          have hval : b.1 = (a.1 + 1) % m := congrArg Fin.val (hu_inj hsnd)
          have ham : a.1 + 1 < m := by omega
          rw [Nat.mod_eq_of_lt ham] at hval; omega
        obtain ⟨cs⟩ := PlanarMap.splitAlongChord h2 M (e := e) hface rfl rfl hnot_e hnot_es
        have hcard1_lt : Nat.card cs.V₁ < n := by
          rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard
            (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦
              cs.bw_snd_mem.2 (heq.symm ▸ Set.mem_univ _)⟩) (Set.toFinite _)
        have hcard2_lt : Nat.card cs.V₂ < n := by
          rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard
            (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦
              cs.bu_snd_mem.2 (heq.symm ▸ Set.mem_univ _)⟩) (Set.toFinite _)
        let e₁ : (G.induce cs.V₁).Dart :=
          ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
        let e₂ : (G.induce cs.V₂).Dart :=
          ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
        -- Trace the outer face of `cs.M₁` starting at `e₁`.
        have hlen1_pos : 1 ≤ m - (b.1 - a.1) := by
          by_contra hlt; have : b.1 - a.1 = m - 1 := by omega
          exact hnot_base ⟨by omega, by omega⟩
        let m₁ := m - (b.1 - a.1) + 1
        have hm₁3 : 3 ≤ m₁ := by dsimp only [m₁]; omega
        have htrace1 : ∀ k : ℕ, k ≤ m₁ - 2 →
            dartIncl G cs.V₁ ((cs.M₁.facePerm ^ (k + 1)) e₁) = (M.facePerm ^ k) b_u := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [zero_add, pow_one, pow_zero, Perm.one_apply]
            have hbu_lift : ∃ d₁ : (G.induce cs.V₁).Dart,
                dartIncl G cs.V₁ d₁ = b_u ∧ cs.M₁.SameFace d₁ e₁ := by
              rcases cs.outer_mem_or b_u (M.sameFace_refl b_u) with h1 | ⟨d₂, hd₂, _⟩
              · exact h1
              · exact (cs.bu_snd_mem.2
                  ((congrArg (fun d : G.Dart ↦ d.snd) hd₂.symm) ▸ d₂.snd.2)).elim
            obtain ⟨d₁, hd₁_eq, hd₁_sf⟩ := hbu_lift
            have hfst : (cs.M₁.facePerm e₁).fst = d₁.fst := by
              apply Subtype.ext
              rw [cs.M₁.facePerm_fst]
              change e.fst = (dartIncl G cs.V₁ d₁).fst
              rw [hd₁_eq]
            have hsf1 : cs.M₁.SameFace (cs.M₁.facePerm e₁) d₁ :=
              (cs.M₁.sameFace_symm ⟨1, by simp⟩).trans hd₁_sf.symm
            rw [cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hsf1 hfst, hd₁_eq]
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            set dk := (cs.M₁.facePerm ^ (k + 1)) e₁
            set d₀ := (M.facePerm ^ k) b_u
            set d₀' := M.facePerm d₀
            have hd₀'_eq : d₀' = (M.facePerm ^ (k + 1)) b_u := by rw [pow_succ', Perm.mul_apply]
            have hd₀'_sf : M.SameFace d₀' b_u := by
              rw [hd₀'_eq]; exact M.sameFace_symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
            have hd₀'_fst_mem1 : d₀'.fst ∈ cs.V₁ := by
              rw [M.facePerm_fst, ← hprev]; exact dk.snd.2
            have hd₀'_fst_val : d₀'.fst = u ⟨(b.1 + k + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
              rw [hd₀'_eq]
              dsimp only [b_u, u, c]
              rw [← Perm.mul_apply, ← pow_add, hpow_mod]
              refine congrArg (fun r ↦ ((M.facePerm ^ r) d_out).fst) ?_
              rw [Nat.add_mod (k + 1), Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod ((b.1 + k + 1) % m), Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
            have hnot_ab : d₀'.fst ≠ u a ∧ d₀'.fst ≠ u b := by
              rw [hd₀'_fst_val]
              constructor <;> intro heq <;>
                (have hval := congrArg Fin.val (hu_inj heq); dsimp at hval)
              · by_cases hlt : b.1 + k + 1 < m
                · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                · have hmod : (b.1 + k + 1) % m = b.1 + k + 1 - m := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmod] at hval; omega
              · by_cases hlt : b.1 + k + 1 < m
                · rw [Nat.mod_eq_of_lt hlt] at hval; omega
                · have hmod : (b.1 + k + 1) % m = b.1 + k + 1 - m := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hmod] at hval; omega
            have hd₀'_lift : ∃ d₁ : (G.induce cs.V₁).Dart,
                dartIncl G cs.V₁ d₁ = d₀' ∧ cs.M₁.SameFace d₁ e₁ := by
              rcases cs.outer_mem_or d₀' hd₀'_sf with h1 | ⟨d₂, hd₂, _⟩
              · exact h1
              · exfalso
                have hm2 : d₀'.fst ∈ cs.V₂ :=
                  (congrArg (fun d : G.Dart ↦ d.fst) hd₂.symm) ▸ d₂.fst.2
                have hinter : d₀'.fst ∈ cs.V₁ ∩ cs.V₂ := ⟨hd₀'_fst_mem1, hm2⟩
                rw [cs.inter_eq] at hinter
                rcases hinter with h | h
                · exact hnot_ab.2 h
                · exact hnot_ab.1 h
            obtain ⟨d₁, hd₁_eq, hd₁_sf⟩ := hd₀'_lift
            have hfst : (cs.M₁.facePerm dk).fst = d₁.fst := by
              apply Subtype.ext
              rw [cs.M₁.facePerm_fst]
              change dk.snd.1 = (dartIncl G cs.V₁ d₁).fst
              rw [hd₁_eq, M.facePerm_fst, ← hprev]; rfl
            have hsf_dk : cs.M₁.SameFace (cs.M₁.facePerm dk) d₁ := by
              have h1 : cs.M₁.SameFace e₁ (cs.M₁.facePerm dk) :=
                ⟨((k + 2 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
              exact h1.symm.trans hd₁_sf.symm
            rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ', Perm.mul_apply]
            change dartIncl G cs.V₁ (cs.M₁.facePerm dk) = (M.facePerm ^ (k + 1)) b_u
            rw [cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ hsf_dk hfst, hd₁_eq, hd₀'_eq]
        -- `d_out₁` is the lift of `d_out` in `cs.M₁`.
        let k_out : ℕ := m - 1 - b.1
        have hk_out_le : k_out ≤ m₁ - 2 := by dsimp only [k_out, m₁]; omega
        let d_out₁ : (G.induce cs.V₁).Dart := (cs.M₁.facePerm ^ (k_out + 1)) e₁
        have hd_out₁_sf : cs.M₁.SameFace d_out₁ e₁ :=
          (cs.M₁.sameFace_symm ⟨((k_out + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩)
        have hd_out₁_incl : dartIncl G cs.V₁ d_out₁ = d_out := by
          rw [htrace1 k_out hk_out_le]
          dsimp only [b_u, k_out]
          rw [← Perm.mul_apply, ← pow_add, hpow_mod]
          have hmod : (m - 1 - b.1 + (b.1 + 1) % m) % m = 0 := by
            by_cases hlt : b.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hlt, show m - 1 - b.1 + (b.1 + 1) = m by omega, Nat.mod_self]
            · have hb1 : b.1 = m - 1 := by omega
              rw [hb1, show m - 1 - (m - 1) = 0 by omega, show m - 1 + 1 = m by omega,
                Nat.mod_self, zero_add, Nat.zero_mod]
          rw [hmod, pow_zero, Perm.one_apply]
        have hper₁ : (cs.M₁.facePerm ^ m₁) e₁ = e₁ := by
          have hlast := htrace1 (m₁ - 2) le_rfl
          have hfst : (cs.M₁.facePerm ((cs.M₁.facePerm ^ (m₁ - 1)) e₁)).fst = e₁.fst := by
            apply Subtype.ext
            rw [cs.M₁.facePerm_fst, show m₁ - 1 = (m₁ - 2) + 1 by omega]
            change (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ (m₁ - 2 + 1)) e₁)).snd = u a
            rw [hlast]
            dsimp only [b_u]
            rw [← Perm.mul_apply, ← pow_add, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ',
              hpow_mod]
            have hmod : (m₁ - 2 + (b.1 + 1) % m + 1) % m = (a.1 + 1) % m := by
              by_cases hlt : b.1 + 1 < m
              · rw [Nat.mod_eq_of_lt hlt]
                have hEq : m₁ - 2 + (b.1 + 1) + 1 = m + (a.1 + 1) := by dsimp only [m₁]; omega
                rw [hEq, Nat.add_mod_left]
              · have hb1 : b.1 = m - 1 := by omega
                rw [show b.1 + 1 = m by omega, Nat.mod_self]
                have hEq : m₁ - 2 + 0 + 1 = a.1 + 1 := by dsimp only [m₁]; omega
                rw [hEq]
            rw [hmod]
          have hsf : cs.M₁.SameFace ((cs.M₁.facePerm ^ m₁) e₁) e₁ :=
            cs.M₁.sameFace_symm ⟨(m₁ : ℤ), by rw [zpow_natCast]⟩
          have hpow_eq : (cs.M₁.facePerm ^ m₁) e₁ =
            cs.M₁.facePerm ((cs.M₁.facePerm ^ (m₁ - 1)) e₁) := by
            rw [← Perm.mul_apply, ← pow_succ', show m₁ - 1 + 1 = m₁ by omega]
          rw [hpow_eq]
          exact cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ (hpow_eq ▸ hsf) hfst
        have htri₁ : ∀ d : (G.induce cs.V₁).Dart,
            ¬ cs.M₁.SameFace d d_out₁ → (cs.M₁.facePerm ^ 3) d = d := by
          intro d hnot
          have hnot_e1 : ¬ cs.M₁.SameFace d e₁ := fun h ↦ hnot (h.trans hd_out₁_sf.symm)
          obtain ⟨hnot_M, hpow_eq⟩ := cs.inner₁_pow_eq d hnot_e1
          have hnot_out : ¬ M.SameFace (dartIncl G cs.V₁ d) d_out :=
            fun h ↦ hnot_M (h.trans hsf_bu)
          apply dartIncl_injective G cs.V₁
          rw [hpow_eq 3, htri _ hnot_out]
        -- Trace the outer face of `cs.M₂` starting at `e₂`.
        let m₂ := b.1 - a.1 + 1
        have hm₂3 : 3 ≤ m₂ := by dsimp only [m₂]; omega
        have htrace2 : ∀ k : ℕ, k ≤ m₂ - 2 →
            dartIncl G cs.V₂ ((cs.M₂.facePerm ^ (k + 1)) e₂) = (M.facePerm ^ k) b_w := by
          intro k
          induction k with
          | zero =>
            intro _
            rw [zero_add, pow_one, pow_zero, Perm.one_apply]
            have hbw_lift : ∃ d₂ : (G.induce cs.V₂).Dart,
                dartIncl G cs.V₂ d₂ = b_w ∧ cs.M₂.SameFace d₂ e₂ := by
              rcases cs.outer_mem_or b_w hface.symm with ⟨d₁, hd₁, _⟩ | h2
              · exact (cs.bw_snd_mem.2
                  ((congrArg (fun d : G.Dart ↦ d.snd) hd₁.symm) ▸ d₁.snd.2)).elim
              · exact h2
            obtain ⟨d₂, hd₂_eq, hd₂_sf⟩ := hbw_lift
            have hfst : (cs.M₂.facePerm e₂).fst = d₂.fst := by
              apply Subtype.ext
              rw [cs.M₂.facePerm_fst]
              change e.snd = (dartIncl G cs.V₂ d₂).fst
              rw [hd₂_eq]
            have hsf2 : cs.M₂.SameFace (cs.M₂.facePerm e₂) d₂ :=
              (cs.M₂.sameFace_symm ⟨1, by simp⟩).trans hd₂_sf.symm
            rw [cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hsf2 hfst, hd₂_eq]
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            set dk := (cs.M₂.facePerm ^ (k + 1)) e₂
            set d₀ := (M.facePerm ^ k) b_w
            set d₀' := M.facePerm d₀
            have hd₀'_eq : d₀' = (M.facePerm ^ (k + 1)) b_w := by rw [pow_succ', Perm.mul_apply]
            have hd₀'_sf : M.SameFace d₀' b_u := by
              rw [hd₀'_eq]
              exact (M.sameFace_symm ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩).trans hface.symm
            have hd₀'_fst_mem2 : d₀'.fst ∈ cs.V₂ := by
              rw [M.facePerm_fst, ← hprev]; exact dk.snd.2
            have hd₀'_fst_val : d₀'.fst = u ⟨a.1 + k + 1, by omega⟩ := by
              rw [hd₀'_eq]
              dsimp only [b_w, u, c]
              rw [← Perm.mul_apply, ← pow_add, hpow_mod]
              refine congrArg (fun r ↦ ((M.facePerm ^ r) d_out).fst) ?_
              have ha1 : a.1 + 1 < m := by omega
              rw [Nat.mod_eq_of_lt ha1]
              congr 1; omega
            have hnot_ab : d₀'.fst ≠ u a ∧ d₀'.fst ≠ u b := by
              rw [hd₀'_fst_val]
              constructor <;> intro heq <;>
                (have hval := congrArg Fin.val (hu_inj heq); dsimp at hval; omega)
            have hd₀'_lift : ∃ d₂ : (G.induce cs.V₂).Dart,
                dartIncl G cs.V₂ d₂ = d₀' ∧ cs.M₂.SameFace d₂ e₂ := by
              rcases cs.outer_mem_or d₀' hd₀'_sf with ⟨d₁, hd₁, _⟩ | h2
              · exfalso
                have hm1 : d₀'.fst ∈ cs.V₁ :=
                  (congrArg (fun d : G.Dart ↦ d.fst) hd₁.symm) ▸ d₁.fst.2
                have hinter : d₀'.fst ∈ cs.V₁ ∩ cs.V₂ := ⟨hm1, hd₀'_fst_mem2⟩
                rw [cs.inter_eq] at hinter
                rcases hinter with h | h
                · exact hnot_ab.2 h
                · exact hnot_ab.1 h
              · exact h2
            obtain ⟨d₂, hd₂_eq, hd₂_sf⟩ := hd₀'_lift
            have hfst : (cs.M₂.facePerm dk).fst = d₂.fst := by
              apply Subtype.ext
              rw [cs.M₂.facePerm_fst]
              change dk.snd.1 = (dartIncl G cs.V₂ d₂).fst
              rw [hd₂_eq, M.facePerm_fst, ← hprev]; rfl
            have hsf_dk : cs.M₂.SameFace (cs.M₂.facePerm dk) d₂ := by
              have h1 : cs.M₂.SameFace e₂ (cs.M₂.facePerm dk) :=
                ⟨((k + 2 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
              exact h1.symm.trans hd₂_sf.symm
            rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ', Perm.mul_apply]
            change dartIncl G cs.V₂ (cs.M₂.facePerm dk) = (M.facePerm ^ (k + 1)) b_w
            rw [cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ hsf_dk hfst, hd₂_eq, hd₀'_eq]
        have hper₂ : (cs.M₂.facePerm ^ m₂) e₂ = e₂ := by
          have hlast := htrace2 (m₂ - 2) le_rfl
          have hfst : (cs.M₂.facePerm ((cs.M₂.facePerm ^ (m₂ - 1)) e₂)).fst = e₂.fst := by
            apply Subtype.ext
            rw [cs.M₂.facePerm_fst, show m₂ - 1 = (m₂ - 2) + 1 by omega]
            change (dartIncl G cs.V₂ ((cs.M₂.facePerm ^ (m₂ - 2 + 1)) e₂)).snd = u b
            rw [hlast]
            dsimp only [b_w]
            rw [← Perm.mul_apply, ← pow_add, ← M.facePerm_fst, ← Perm.mul_apply, ← pow_succ',
              hpow_mod]
            have ha1 : a.1 + 1 < m := by omega
            rw [Nat.mod_eq_of_lt ha1]
            have hEq : m₂ - 2 + (a.1 + 1) + 1 = b.1 + 1 := by dsimp only [m₂]; omega
            rw [hEq]
          have hsf : cs.M₂.SameFace ((cs.M₂.facePerm ^ m₂) e₂) e₂ :=
            cs.M₂.sameFace_symm ⟨(m₂ : ℤ), by rw [zpow_natCast]⟩
          have hpow_eq : (cs.M₂.facePerm ^ m₂) e₂ =
            cs.M₂.facePerm ((cs.M₂.facePerm ^ (m₂ - 1)) e₂) := by
            rw [← Perm.mul_apply, ← pow_succ', show m₂ - 1 + 1 = m₂ by omega]
          rw [hpow_eq]
          exact cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂ (hpow_eq ▸ hsf) hfst
        have htri₂ : ∀ d : (G.induce cs.V₂).Dart,
            ¬ cs.M₂.SameFace d e₂ → (cs.M₂.facePerm ^ 3) d = d := by
          intro d hnot
          obtain ⟨hnot_M, hpow_eq⟩ := cs.inner₂_pow_eq d hnot
          have hnot_out : ¬ M.SameFace (dartIncl G cs.V₂ d) d_out :=
            fun h ↦ hnot_M (h.trans hsf_bu)
          apply dartIncl_injective G cs.V₂
          rw [hpow_eq 3, htri _ hnot_out]
        -- Apply strong IH to both pieces.
        obtain ⟨m₁', hm₁'3, u₁', R₁, hper₁', hu₁'_def, hOS₁'⟩ :=
          ih (Nat.card cs.V₁) hcard1_lt rfl cs.conn₁ cs.M₁ d_out₁ htri₁
        obtain ⟨m₂', hm₂'3, u₂', R₂, hper₂', hu₂'_def, hOS₂'⟩ :=
          ih (Nat.card cs.V₂) hcard2_lt rfl cs.conn₂ cs.M₂ e₂ htri₂
        -- Identify `m₁' = m₁`, `m₂' = m₂` and the outer vertex sequences.
        obtain ⟨m₁_e, _, hper₁_e, hinj₁_e, _, _, _⟩ := cs.M₁.exists_faceCycle_enum cs.conn₁ d_out₁
        obtain ⟨m₂_e, _, hper₂_e, hinj₂_e, _, _, _⟩ := cs.M₂.exists_faceCycle_enum cs.conn₂ e₂
        have hper₁_dout : (cs.M₁.facePerm ^ m₁) d_out₁ = d_out₁ := by
          dsimp only [d_out₁]
          rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper₁]
        have hm₁_eq : m₁' = m₁ := by
          -- Both `m₁'` and `m₁` are the exact period of `d_out₁` (all `m₁` vertices are distinct).
          have hdist1 : ∀ j : ℕ, j < m₁ →
              ((cs.M₁.facePerm ^ j) e₁).fst.1 =
                if j = 0 then u a else u ⟨(b.1 + j - 1) % m, Nat.mod_lt _ (by omega)⟩ := by
            intro j hj
            cases j with
            | zero => simp [e₁, e]
            | succ j' =>
              have htr := htrace1 j' (by omega)
              change (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ (j' + 1)) e₁)).fst = _
              rw [htr]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              dsimp only [b_u, u, c]
              rw [← Perm.mul_apply, ← pow_add, hpow_mod]
              refine congrArg (fun r ↦ ((M.facePerm ^ r) d_out).fst) ?_
              rw [show b.1 + (j' + 1) - 1 = b.1 + j' by omega]
              rw [Nat.add_mod j', Nat.mod_mod, ← Nat.add_mod,
                Nat.add_mod ((b.1 + j') % m), Nat.mod_mod, ← Nat.add_mod]
              congr 1; omega
          have hne_lt : ∀ k : ℕ, 0 < k → k < m₁ → (cs.M₁.facePerm ^ k) e₁ ≠ e₁ := by
            intro k hk0 hkm heq
            have hfst := congrArg (fun d : (G.induce cs.V₁).Dart ↦ d.fst.1) heq
            have hk0' : k ≠ 0 := by omega
            rw [hdist1 k hkm] at hfst; simp only [hk0', ↓reduceIte] at hfst
            change u ⟨(b.1 + k - 1) % m, _⟩ = u a at hfst
            have hval := congrArg Fin.val (hu_inj hfst); dsimp at hval
            by_cases hlt : b.1 + k - 1 < m
            · rw [Nat.mod_eq_of_lt hlt] at hval; omega
            · have hmod : (b.1 + k - 1) % m = b.1 + k - 1 - m := by
                have : b.1 + k - 1 < 2 * m := by dsimp only [m₁] at hkm; omega
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at hval; dsimp only [m₁] at hkm; omega
          have hne_lt' : ∀ k : ℕ, 0 < k → k < m₁ → (cs.M₁.facePerm ^ k) d_out₁ ≠ d_out₁ := by
            intro k hk0 hkm heq
            apply hne_lt k hk0 hkm
            apply (cs.M₁.facePerm ^ (k_out + 1)).injective
            rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply]
            exact heq
          have hle1 : m₁ ≤ m₁' := by
            by_contra hlt
            exact hne_lt' m₁' (by omega) (by omega) hper₁'
          have hle2 : m₁' ≤ m₁ := by
            by_contra hlt
            have hu1_inj := hOS₁'.outer_injective
            have heq_u : u₁' ⟨m₁ - 1, by omega⟩ = u₁' ⟨m₁' - 1, by omega⟩ := by
              rw [hu₁'_def, hu₁'_def, show m₁ - 1 + 1 = m₁ by omega,
                Nat.mod_eq_of_lt (by omega), hper₁_dout, show m₁' - 1 + 1 = m₁' by omega,
                Nat.mod_self, pow_zero, Perm.one_apply]
            have hval := congrArg Fin.val (hu1_inj heq_u); dsimp at hval; omega
          omega
        have hm₂_eq : m₂' = m₂ := by
          have hdist2 : ∀ (j : ℕ) (hj : j < m₂),
              ((cs.M₂.facePerm ^ j) e₂).fst.1 =
                if j = 0 then u b else u ⟨a.1 + j - 1, by
                  have := b.2; dsimp only [m₂] at hj; omega⟩ := by
            intro j hj
            cases j with
            | zero => simp [e₂, e]
            | succ j' =>
              have htr := htrace2 j' (by omega)
              change (dartIncl G cs.V₂ ((cs.M₂.facePerm ^ (j' + 1)) e₂)).fst = _
              rw [htr]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              dsimp only [b_w, u, c]
              rw [← Perm.mul_apply, ← pow_add, hpow_mod]
              refine congrArg (fun r ↦ ((M.facePerm ^ r) d_out).fst) ?_
              have ha1 : a.1 + 1 < m := by omega
              rw [Nat.mod_eq_of_lt ha1]
              congr 1; omega
          have hne_lt : ∀ k : ℕ, 0 < k → k < m₂ → (cs.M₂.facePerm ^ k) e₂ ≠ e₂ := by
            intro k hk0 hkm heq
            have hfst := congrArg (fun d : (G.induce cs.V₂).Dart ↦ d.fst.1) heq
            have hk0' : k ≠ 0 := by omega
            rw [hdist2 k hkm] at hfst; simp only [hk0', ↓reduceIte] at hfst
            change u ⟨a.1 + k - 1, _⟩ = u b at hfst
            have hval := congrArg Fin.val (hu_inj hfst); dsimp at hval
            dsimp only [m₂] at hkm; omega
          have hle1 : m₂ ≤ m₂' := by
            by_contra hlt; exact hne_lt m₂' (by omega) (by omega) hper₂'
          have hle2 : m₂' ≤ m₂ := by
            by_contra hlt
            have hu2_inj := hOS₂'.outer_injective
            have heq_u : u₂' ⟨m₂ - 1, by omega⟩ = u₂' ⟨m₂' - 1, by omega⟩ := by
              rw [hu₂'_def, hu₂'_def, show m₂ - 1 + 1 = m₂ by omega,
                Nat.mod_eq_of_lt (by omega), hper₂, show m₂' - 1 + 1 = m₂' by omega,
                Nat.mod_self, pow_zero, Perm.one_apply]
            have hval := congrArg Fin.val (hu2_inj heq_u); dsimp at hval; omega
          omega
        subst hm₁_eq; subst hm₂_eq
        -- Match `u₁'` and `u₂'` to `u`.
        have hu₁'_le : ∀ t : Fin m₁, t.1 ≤ a.1 → (u₁' t).1 = u ⟨t.1, by omega⟩ := by
          intro t ht
          rw [hu₁'_def t]
          have ht1 : t.1 + 1 < m₁ := by dsimp only [m₁] at *; omega
          rw [Nat.mod_eq_of_lt ht1]
          dsimp only [d_out₁]
          rw [← Perm.mul_apply, ← pow_add]
          by_cases hta : t.1 = a.1
          · have hsum : t.1 + 1 + (k_out + 1) = m₁ := by dsimp only [k_out, m₁] at *; omega
            rw [hsum, hper₁]
            change u a = u ⟨t.1, by omega⟩
            congr 1; exact Fin.ext hta.symm
          · have hsum : t.1 + 1 + (k_out + 1) = (t.1 + k_out + 1) + 1 := by omega
            rw [hsum]
            have htr := htrace1 (t.1 + k_out + 1) (by dsimp only [k_out, m₁] at *; omega)
            change (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ (t.1 + k_out + 1 + 1)) e₁)).fst = _
            rw [htr]
            dsimp only [b_u, k_out, u, c]
            rw [← Perm.mul_apply, ← pow_add, hpow_mod]
            refine congrArg (fun r ↦ ((M.facePerm ^ r) d_out).fst) ?_
            by_cases hbm : b.1 + 1 < m
            · rw [Nat.mod_eq_of_lt hbm]
              have hEq : t.1 + (m - 1 - b.1) + 1 + (b.1 + 1) = m + (t.1 + 1) := by omega
              rw [hEq, Nat.add_mod_left]
            · have hb1 : b.1 = m - 1 := by omega
              rw [show b.1 + 1 = m by omega, Nat.mod_self, add_zero,
                show t.1 + (m - 1 - b.1) + 1 = t.1 + 1 by omega]
        have hu₁'_gt : ∀ t : Fin m₁, a.1 < t.1 →
            (u₁' t).1 = u ⟨t.1 + (b.1 - a.1) - 1, by dsimp only [m₁] at *; omega⟩ := by
          intro t ht
          rw [hu₁'_def t]
          dsimp only [d_out₁]
          by_cases hlast : t.1 + 1 = m₁
          · rw [hlast, Nat.mod_self, pow_zero, Perm.one_apply]
            change (dartIncl G cs.V₁ d_out₁).fst = _
            rw [hd_out₁_incl]
            dsimp only [u, c]
            have hmod : (t.1 + (b.1 - a.1) - 1 + 1) % m = 0 := by
              have hEq : t.1 + (b.1 - a.1) - 1 + 1 = m := by dsimp only [m₁] at *; omega
              rw [hEq, Nat.mod_self]
            rw [hmod, pow_zero, Perm.one_apply]
          · have ht1 : t.1 + 1 < m₁ := by omega
            rw [Nat.mod_eq_of_lt ht1, ← Perm.mul_apply, ← pow_add]
            have hge : m₁ ≤ t.1 + 1 + (k_out + 1) := by dsimp only [k_out, m₁] at *; omega
            have hred : (cs.M₁.facePerm ^ (t.1 + 1 + (k_out + 1))) e₁ =
                (cs.M₁.facePerm ^ (t.1 + 1 + (k_out + 1) - m₁)) e₁ := by
              have hsplit : t.1 + 1 + (k_out + 1) =
                  (t.1 + 1 + (k_out + 1) - m₁) + m₁ := by omega
              conv_lhs => rw [hsplit]
              rw [pow_add, Perm.mul_apply, hper₁]
            rw [hred]
            have hrem_pos : 1 ≤ t.1 + 1 + (k_out + 1) - m₁ := by
              dsimp only [k_out, m₁] at *; omega
            let r := t.1 + 1 + (k_out + 1) - m₁ - 1
            have hr_eq : t.1 + 1 + (k_out + 1) - m₁ = r + 1 := by omega
            rw [hr_eq]
            have htr := htrace1 r (by dsimp only [r, k_out, m₁] at *; omega)
            change (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ (r + 1)) e₁)).fst = _
            rw [htr]
            dsimp only [b_u, u, c]
            rw [← Perm.mul_apply, ← pow_add, hpow_mod]
            refine congrArg (fun r' ↦ ((M.facePerm ^ r') d_out).fst) ?_
            have hbm : b.1 + 1 < m := by dsimp only [m₁] at *; omega
            rw [Nat.mod_eq_of_lt hbm]
            have hEq : r + (b.1 + 1) = t.1 + (b.1 - a.1) - 1 + 1 := by
              dsimp only [r, k_out, m₁] at *; omega
            rw [hEq]
        have hu₂'_eq : ∀ t : Fin m₂, (u₂' t).1 =
          u ⟨a.1 + t.1, by dsimp only [m₂] at *; omega⟩ := by
          intro t
          rw [hu₂'_def t]
          by_cases hlast : t.1 + 1 = m₂
          · rw [hlast, Nat.mod_self, pow_zero, Perm.one_apply]
            change u b = u ⟨a.1 + t.1, by dsimp only [m₂] at *; omega⟩
            congr 1; apply Fin.ext; dsimp only [m₂] at *; omega
          · have ht1 : t.1 + 1 < m₂ := by omega
            rw [Nat.mod_eq_of_lt ht1]
            have htr := htrace2 t.1 (by omega)
            change (dartIncl G cs.V₂ ((cs.M₂.facePerm ^ (t.1 + 1)) e₂)).fst = _
            rw [htr]
            dsimp only [b_w, u, c]
            rw [← Perm.mul_apply, ← pow_add, hpow_mod]
            refine congrArg (fun r ↦ ((M.facePerm ^ r) d_out).fst) ?_
            have ha1 : a.1 + 1 < m := by omega
            rw [Nat.mod_eq_of_lt ha1]
            congr 1; omega
        have hinter' : cs.V₁ ∩ cs.V₂ = {u ⟨a.1, a.2⟩, u ⟨b.1, b.2⟩} := by
          rw [cs.inter_eq]; exact Set.pair_comm (u b) (u a)
        obtain ⟨R, hOS⟩ := isOuterSchnyder_of_chordSplit hm3 hm₁'3 hm₂'3 u hu_inj a.1 b.1 hab_ge b.2
          rfl rfl cs.V₁ cs.V₂ cs.union_eq hinter' cs.adj_subset u₁' u₂' hu₁'_le hu₁'_gt hu₂'_eq
          hOS₁' hOS₂'
        exact ⟨m, hm3, u, R, hper, fun _ ↦ rfl, hOS⟩
      · -- Case 2: No outer chord! Delete `v₂ = (M.facePerm⁻¹ d_out).fst = u (m - 2)`.
        have hnochord : ∀ x y : G.Dart, M.SameFace d_out x → M.SameFace d_out y →
            ∀ e : G.Dart, e.fst = x.fst → e.snd = y.fst →
              M.SameFace d_out e ∨ M.SameFace d_out e.symm := by
          intro x y hsx hsy e hfx hsy'
          obtain ⟨ix, hix⟩ := (hsame x).mp hsx
          obtain ⟨iy, hiy⟩ := (hsame y).mp hsy
          -- Express `x.fst` and `y.fst` as `u a` and `u b`.
          let ax : Fin m := ⟨(ix.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          let ay : Fin m := ⟨(iy.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
          have hux : u ax = e.fst := by
            rw [hfx, ← hix]; dsimp only [u, c, ax]
            congr 2
            by_cases h0 : ix.1 = 0
            · rw [h0]
              simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
            · have : (ix.1 + m - 1) % m = ix.1 - 1 := by
                have h1 : ix.1 + m - 1 = m + (ix.1 - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show ix.1 - 1 + 1 = ix.1 by omega, Nat.mod_eq_of_lt ix.2]
          have huy : u ay = e.snd := by
            rw [hsy', ← hiy]; dsimp only [u, c, ay]
            congr 2
            by_cases h0 : iy.1 = 0
            · rw [h0]
              simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
            · have : (iy.1 + m - 1) % m = iy.1 - 1 := by
                have h1 : iy.1 + m - 1 = m + (iy.1 - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [this, show iy.1 - 1 + 1 = iy.1 by omega, Nat.mod_eq_of_lt iy.2]
          have hadj_xy : G.Adj (u ax) (u ay) := by rw [hux, huy]; exact e.adj
          have hne_xy : ax ≠ ay := fun h ↦ e.adj.ne (hux.symm.trans ((congrArg u h).trans huy))
          have hstep_mem : ∀ p q : Fin m, q.1 = (p.1 + 1) % m → G.Adj (u p) (u q) →
              ∀ d : G.Dart, d.fst = u p → d.snd = u q → M.SameFace d_out d := by
            intro p q hqp _ d hd1 hd2
            let d' := (M.facePerm ^ ((p.1 + 1) % m)) d_out
            have hd_eq : d = d' := by
              apply Dart.ext; apply Prod.ext
              · exact hd1
              · rw [hd2]
                have hs := houter_snd ⟨(p.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
                dsimp only [d', u, c]; rw [hs]
                congr 2; rw [hqp]
            rw [hd_eq]; exact ⟨(((p.1 + 1) % m : ℕ) : ℤ), by rw [zpow_natCast]⟩
          by_cases hlt : ax.1 < ay.1
          · by_cases hadj1 : ay.1 = ax.1 + 1
            · exact Or.inl (hstep_mem ax ay (by rw [hadj1, Nat.mod_eq_of_lt (by omega)])
                hadj_xy e hux.symm huy.symm)
            · by_cases hbase : ax.1 = 0 ∧ ay.1 = m - 1
              · exact Or.inr (hstep_mem ay ax (by rw [hbase.1, hbase.2, show m - 1 + 1 = m by omega,
                  Nat.mod_self]) hadj_xy.symm e.symm huy.symm hux.symm)
              · exact (hchord ⟨ax, ay, by omega, hbase, hadj_xy⟩).elim
          · have hgt : ay.1 < ax.1 := by
              have : ax.1 ≠ ay.1 := fun h ↦ hne_xy (Fin.ext h); omega
            by_cases hadj1 : ax.1 = ay.1 + 1
            · exact Or.inr (hstep_mem ay ax (by rw [hadj1, Nat.mod_eq_of_lt (by omega)])
                hadj_xy.symm e.symm huy.symm hux.symm)
            · by_cases hbase : ay.1 = 0 ∧ ax.1 = m - 1
              · exact Or.inl (hstep_mem ax ay (by rw [hbase.1, hbase.2, show m - 1 + 1 = m by omega,
                  Nat.mod_self]) hadj_xy e hux.symm huy.symm)
              · exact (hchord ⟨ay, ax, by omega, hbase, hadj_xy.symm⟩).elim
        let d_prev := M.facePerm⁻¹ d_out
        let v₂ := d_prev.fst
        have hd_prev_eq : d_prev = (M.facePerm ^ (m - 1)) d_out := by
          apply M.facePerm.injective
          dsimp only [d_prev]
          rw [Perm.inv_def, M.facePerm.apply_symm_apply, ← Perm.mul_apply, ← pow_succ',
            show m - 1 + 1 = m by omega, hper]
        have hv₂_eq : v₂ = u ⟨m - 2, by omega⟩ := by
          dsimp only [v₂, u, c]; rw [hd_prev_eq]
          congr 2; rw [show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        have h2' : (G.induce ({v₂}ᶜ : Set V)).IsVertexConnected 2 :=
          deleteVertex_outer_isVertexConnected_two h2 (hn.symm ▸ hn4) M d_out htri hnochord
        let M' := M.deleteVertex h2 v₂
        have hdisj := M.facePerm_disjoint_of_fst_eq h2 (e := d_prev) rfl
        let d_out' := dartLiftCompl v₂ (M.facePerm d_prev) hdisj.1 hdisj.2
        obtain ⟨hfst', hsnd', houter', htri'⟩ := deleteVertex_outer_char h2 M d_out htri
        have hcard'_lt : Nat.card ({v₂}ᶜ : Set V) < n := by
          rw [← hn, Nat.card_coe_set_eq, ← Set.ncard_univ]
          exact Set.ncard_lt_ncard
            (Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, fun heq ↦
              (by simpa using (heq.symm ▸ Set.mem_univ v₂ : v₂ ∈ ({v₂}ᶜ : Set V)))⟩)
                (Set.toFinite _)
        obtain ⟨m', hm'3, u', R', hper', hu'_def, hOS'⟩ :=
          ih (Nat.card ({v₂}ᶜ : Set V)) hcard'_lt rfl h2' M' d_out' htri'
        -- Show `dartInclCompl v₂ ((M'.facePerm ^ k) d_out') = (M.facePerm ^ k) d_out` for `k ≤ m -
        -- 3`.
        have hd_out'_incl : dartInclCompl v₂ d_out' = d_out := by
          dsimp only [d_out', d_prev]
          rw [dartInclCompl_dartLiftCompl, Perm.inv_def, M.facePerm.apply_symm_apply]
        have hfst_out : d_out'.fst.1 = d_out.fst := congrArg (fun d : G.Dart ↦ d.fst) hd_out'_incl
        have hpref_dart : ∀ k : ℕ, k ≤ m - 3 →
            dartInclCompl v₂ ((M'.facePerm ^ k) d_out') = (M.facePerm ^ k) d_out := by
          intro k
          induction k with
          | zero => intro _; simpa using hd_out'_incl
          | succ k ihk =>
            intro hk
            rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
            have hsnd_ne : (M.facePerm (dartInclCompl v₂ ((M'.facePerm ^ k) d_out'))).snd ≠ v₂ := by
              rw [ihk (by omega)]
              have hf1 : (M.facePerm ((M.facePerm ^ k) d_out)).snd =
                  ((M.facePerm ^ (k + 2)) d_out).fst := by
                rw [← M.facePerm_fst]
                congr 1
                rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
              rw [hf1]
              intro heq
              have hval : k + 2 = m - 1 := by
                have := hc_inj (a₁ := ⟨k + 2, by omega⟩) (a₂ := ⟨m - 1, by omega⟩) (by
                  change ((M.facePerm ^ (k + 2)) d_out).fst = ((M.facePerm ^ (m - 1)) d_out).fst
                  rw [← hd_prev_eq]; exact heq)
                exact congrArg Fin.val this
              omega
            rw [M.deleteVertex_facePerm_of_snd_ne h2 hsnd_ne, ihk (by omega)]
        have hpref_fst : ∀ k : ℕ, k ≤ m - 2 →
            ((M'.facePerm ^ k) d_out').fst.1 = ((M.facePerm ^ k) d_out).fst := by
          intro k hk
          by_cases hk0 : k = 0
          · subst hk0; exact hfst_out
          · have hprev := hpref_dart (k - 1) (by omega)
            rw [show k = (k - 1) + 1 by omega, pow_succ', Perm.mul_apply, M'.facePerm_fst,
              pow_succ', Perm.mul_apply, M.facePerm_fst]
            exact congrArg (fun d : G.Dart ↦ d.snd) hprev
        -- All `m - 1` vertices `c 0, …, c (m - 2)` appear consecutively in `M'`'s outer cycle, so
        -- `m - 1 ≤ m'`.
        have hm_le' : m - 2 < m' := by
          obtain ⟨m'_e, _, hper'_e, _, hc'_inj, _, hsame'⟩ := M'.exists_faceCycle_enum h2' d_out'
          have hm'_eq : m' = m'_e := by
            have hle1 : m'_e ≤ m' := by
              by_contra hlt
              have h1 : (⟨m', by omega⟩ : Fin m'_e) = ⟨0, by omega⟩ :=
                hc'_inj (by change ((M'.facePerm ^ m') d_out').fst = d_out'.fst; rw [hper'])
              have := congrArg Fin.val h1; dsimp at this; omega
            have hle2 : m' ≤ m'_e := by
              by_contra hlt
              have hu_inj' : Function.Injective u' := hOS'.outer_injective
              have heq_u : u' ⟨m'_e - 1, by omega⟩ = u' ⟨m' - 1, by omega⟩ := by
                rw [hu'_def, hu'_def, show m'_e - 1 + 1 = m'_e by omega,
                  Nat.mod_eq_of_lt (by omega), hper'_e, show m' - 1 + 1 = m' by omega,
                  Nat.mod_self, pow_zero, Perm.one_apply]
              have := congrArg Fin.val (hu_inj' heq_u); dsimp at this; omega
            omega
          subst hm'_eq
          by_contra hle
          have hm'_lt : m' ≤ m - 2 := by omega
          have hEq : ((M'.facePerm ^ m') d_out').fst.1 = ((M.facePerm ^ m') d_out).fst :=
            hpref_fst m' hm'_lt
          rw [hper', hfst_out] at hEq
          have hEq' : ((M.facePerm ^ 0) d_out).fst = ((M.facePerm ^ m') d_out).fst := by
            simpa using hEq
          have := congrArg Fin.val (hc_inj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨m', by omega⟩) hEq')
          dsimp at this; omega
        have hu'_pref : ∀ t : ℕ, (ht : t ≤ m - 3) → (u' ⟨t, by omega⟩).1 = u ⟨t, by omega⟩ := by
          intro t ht
          rw [hu'_def ⟨t, by omega⟩, Nat.mod_eq_of_lt (by dsimp; omega),
            hpref_fst (t + 1) (by omega)]
          dsimp only [u, c]; rw [Nat.mod_eq_of_lt (by omega)]
        have hu'_end : (u' ⟨m' - 1, by omega⟩).1 = u ⟨m - 1, by omega⟩ := by
          rw [hu'_def ⟨m' - 1, by omega⟩, show m' - 1 + 1 = m' by omega, Nat.mod_self,
            pow_zero, Perm.one_apply, hfst_out]
          dsimp only [u, c]; rw [show m - 1 + 1 =
            m by omega, Nat.mod_self, pow_zero, Perm.one_apply]
        have hv₂_nbr : ∀ w : ({v₂}ᶜ : Set V), G.Adj v₂ w.1 →
            ∃ k : Fin m', m - 3 ≤ k.1 ∧ u' k = w := by
          intro w hw
          have hon : onOuter M' d_out' w := (houter' w).mpr (Or.inr hw)
          obtain ⟨d, hsf, rfl⟩ := hon
          obtain ⟨m'_e, _, hper'_e, _, hc'_inj, _, hsame'⟩ := M'.exists_faceCycle_enum h2' d_out'
          have hm'_eq : m' = m'_e := by
            have hle1 : m'_e ≤ m' := by
              by_contra hlt
              have h1 : (⟨m', by omega⟩ : Fin m'_e) = ⟨0, by omega⟩ :=
                hc'_inj (by change ((M'.facePerm ^ m') d_out').fst = d_out'.fst; rw [hper'])
              have := congrArg Fin.val h1; dsimp at this; omega
            have hle2 : m' ≤ m'_e := by
              by_contra hlt
              have hu_inj' : Function.Injective u' := hOS'.outer_injective
              have heq_u : u' ⟨m'_e - 1, by omega⟩ = u' ⟨m' - 1, by omega⟩ := by
                rw [hu'_def, hu'_def, show m'_e - 1 + 1 = m'_e by omega,
                  Nat.mod_eq_of_lt (by omega), hper'_e, show m' - 1 + 1 = m' by omega,
                  Nat.mod_self, pow_zero, Perm.one_apply]
              have := congrArg Fin.val (hu_inj' heq_u); dsimp at this; omega
            omega
          subst hm'_eq
          obtain ⟨i, hi⟩ := (hsame' d).mp hsf
          let k : Fin m' := ⟨(i.1 + m' - 1) % m', Nat.mod_lt _ (by omega)⟩
          have huk : u' k = d.fst := by
            rw [hu'_def k, ← hi]
            congr 2
            by_cases h0 : i.1 = 0
            · rw [show k.1 =
              m' - 1 by dsimp only [k]; rw [h0]; simp [Nat.mod_eq_of_lt (show m' -
                1 < m' by omega)],
                show m' - 1 + 1 = m' by omega, Nat.mod_self, h0]
            · have hk_val : k.1 = i.1 - 1 := by
                dsimp only [k]
                have h1 : i.1 + m' - 1 = m' + (i.1 - 1) := by omega
                rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hk_val, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
          refine ⟨k, ?_, huk⟩
          by_contra hlt
          have hkm : k.1 < m - 3 := by omega
          have hval : d.fst.1 = u ⟨k.1, by omega⟩ := by rw [← huk, hu'_pref k.1 (by omega)]
          have hadj_ch : G.Adj (u ⟨k.1, by omega⟩) (u ⟨m - 2, by omega⟩) := by
            rw [← hval, ← hv₂_eq]; exact hw.symm
          exact hchord
            ⟨⟨k.1, by omega⟩, ⟨m - 2, by omega⟩, by dsimp; omega, by dsimp; omega, hadj_ch⟩
        obtain ⟨R, hOS⟩ := isOuterSchnyder_of_deleteVertex hm3 hm'3 hm_le' u hu_inj v₂ hv₂_eq
          u' hu'_pref hu'_end hv₂_nbr hOS'
        exact ⟨m, hm3, u, R, hper, fun _ ↦ rfl, hOS⟩

/-- **Schnyder's Theorem (Necessity, Theorem 4.1 of Schnyder 1989)**: every finite topologically
planar simple graph has incidence-poset dimension at most `3`. -/
theorem graphDim_le_three_of_isTopologicallyPlanar [Finite V] {G : SimpleGraph V}
    (hpl : G.IsTopologicallyPlanar) : graphDim G ≤ 3 := by
  rw [schnyder_lemma_2_1]
  by_cases hcard3 : Nat.card V ≤ 3
  · cases nonempty_fintype V
    have hcardF : Fintype.card V ≤ 3 := by rwa [← Nat.card_eq_fintype_card]
    let e : V ↪ Fin 3 :=
      (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hcardF)
    obtain ⟨R3, hOS3⟩ := isOuterSchnyder_card_three (G := (⊤ : SimpleGraph (Fin 3)))
      (by simp) id Function.injective_id
    exact ⟨fun i x y ↦ R3 i (e x) (e y),
      hOS3.isSchnyderOrders.comap e e.injective (fun _ _ h ↦ e.injective.ne h.ne)⟩
  · have h4 : 4 ≤ Nat.card V := by omega
    have hkp : G.IsKuratowskiPlanar :=
      (SimpleGraph.isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hpl
    obtain ⟨M₁, hGM₁, hM₁K, hmax⟩ := SimpleGraph.exists_maximal_isKuratowskiPlanar hkp
    have h2₁ : M₁.IsVertexConnected 2 :=
      SimpleGraph.isVertexConnected_two_of_maximal_isKuratowskiPlanar hM₁K h4 hmax
    obtain ⟨M₂, hM₁M₂, _, h2₂, ⟨PM₂⟩⟩ :=
      SimpleGraph.exists_planarMap_supergraph_of_isWagnerPlanar_twoConnected h2₁ hM₁K.isWagnerPlanar
    -- Pick any dart `d₀ : M₂.Dart` (exists since `M₂` is `2`-vertex-connected).
    have hd₀_ex : Nonempty M₂.Dart := by
      cases nonempty_fintype V
      classical
      have hpos : 0 < Fintype.card V := by rw [← Nat.card_eq_fintype_card]; omega
      obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp hpos
      have hdeg := h2₂.two_le_degree_of_two v₀
      have hne : (M₂.neighborFinset v₀).Nonempty := by
        rw [← Finset.card_pos, M₂.card_neighborFinset_eq_degree]; omega
      obtain ⟨w₀, hw₀⟩ := hne
      exact ⟨⟨(v₀, w₀), (M₂.mem_neighborFinset v₀ w₀).mp hw₀⟩⟩
    obtain ⟨d₀⟩ := hd₀_ex
    obtain ⟨H, MH, d_out, hM₂H, h2H, _, _, _, htri⟩ :=
      SimpleGraph.exists_nearTriangulation h2₂ PM₂ d₀
    obtain ⟨_, _, _, R, _, _, hOS⟩ :=
      exists_isOuterSchnyder_nearTriangulation (Nat.card V) rfl h2H MH d_out htri
    exact ⟨R, hOS.isSchnyderOrders.mono (hGM₁.trans (hM₁M₂.trans hM₂H))⟩

/-- **Schnyder's Theorem** (`thm:Sch`, Theorems 4.1 and 6.2 of Schnyder 1989, `main.tex:478–480`):
a finite simple graph is topologically planar if and only if its incidence-poset dimension is at
most `3`. -/
theorem schnyder_theorem [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ graphDim G ≤ 3 :=
  ⟨graphDim_le_three_of_isTopologicallyPlanar, isTopologicallyPlanar_of_graphDim_le_three⟩

end SchnyderNecessity

end Papers.arxiv_1804_07143
