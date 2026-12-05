module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v2 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.Lattice

import Mathlib.Data.List.Basic

/-!
# Self-Contained Recursive Formula & Context Joins and Fixed-Frontier Lattices

This module constructs binary joins `formulaJoin` (`A ⊔ B`) in `FormulaFrontier Ω` and
`contextJoin` (`Γ ⊔ Θ`) in `ContextFrontier Ω` by self-contained well-founded recursion on the
frontier length `Ω.length`, using maximal decompositions (`ψ`), the adjoint triple (`ψ ⊣ φ ⊣ i`),
atom-peeling, and composition pushouts, and establishes their least-upper-bound properties, the
context join laws, and the resulting bounded lattice structures on `FormulaFrontier Ω` (`Y_Ω`) and
`TamariTree n` (`Y_n`).

## Main declarations

* `ofContextFrontier`, `ofContextFrontier_mono`: composition map on `ContextFrontier Ω` and its
  monotonicity.
* `listBlockJoinWith`, `pushoutJoinWith`, `formulaJoin`, `contextJoin`: mutual well-founded
  recursive construction of formula and context joins along composition pushouts and maximal
  decompositions.
* `formulaJoin_isLUB`, `instSemilatticeSupFormulaFrontier`, `formulaMeet`,
  `instLatticeFormulaFrontier`, `topFormulaFrontier`, `instBoundedOrderFormulaFrontier`,
  `instLatticeTamariTree`, `instBoundedOrderTamariTree`: least-upper-bound proof and bounded
  lattice structures on `FormulaFrontier Ω` and `TamariTree n`.
* `contextJoin_isLUB`, `contextJoin_eq_of_pushout`, `instSemilatticeSupContextFrontier`:
  least-upper-bound property and pushout uniqueness for `contextJoin`.
* `toFormula_contextJoin_eq`: preservation of binary joins under `φ` (`φ[Γ ⊔ Θ] = φ[Γ] ⊔ φ[Θ]`).
* `isLUB_cons_of_isLUB`, `cons_sup_cons`: `(A, Γ) ⊔ (B, Θ) = (A ⊔ B, Γ ⊔ Θ)`.
* `isLUB_relPrime_of_isLUB`, `sup_eq_singleton_of_relPrime`: relative-primality singleton join law
  `Γ ⊔ Θ = [φ[Γ] ⊔ φ[Θ]]`.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v2`):
* Lemma 2.14 (equation (2.4)): `contextJoin`,
  `contextJoin_isLUB`, `contextJoin_eq_of_pushout`, `toFormula_contextJoin_eq`.
* Lemma 2.15: `isLUB_cons_of_isLUB`, `cons_sup_cons`.
* Lemma 2.16: `isLUB_relPrime_of_isLUB`,
  `sup_eq_singleton_of_relPrime`.
* Theorem 2.17 (Section 2, equations (2.1) and (2.4)): `formulaJoin`, `formulaJoin_cons_eq`,
  `formulaJoin_isLUB`, `instLatticeFormulaFrontier`, `instBoundedOrderFormulaFrontier`,
  `instLatticeTamariTree`, `instBoundedOrderTamariTree`.

## Formalization notes

* Proof of Lemma 2.15 (`tamari-lmcs.tex` lines 1035–1037) uses an
  intermediate splitting claim on `ψ[C]` that fails on concrete inputs; see
  `erratum_lem_join_pair_proof_counterexample` in `Variations.lean`. The statement itself holds and
  is proved in `isLUB_cons_of_isLUB` via atom-peeling (`ContextLE.atom_cons_iff` and
  `derivable_append_iff_tail_le_maxDecomp_tail`).
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

/-! ### Helper transport, boundary, and composition-splitting lemmas -/

section Helpers

variable {α : Type*}

private theorem flatten_map_frontier_eq :
    ∀ (Γs : List (Context α)), (Γs.map Context.frontier).flatten = Context.frontier Γs.flatten
  | [] => rfl
  | g :: gs => by
    simp only [List.map_cons, List.flatten_cons, Context.frontier_append,
      flatten_map_frontier_eq gs]

private theorem context_flatten_frontier_eq {Γs Θs : List (Context α)}
    (h : Γs.map Context.frontier = Θs.map Context.frontier) :
    Context.frontier Γs.flatten = Context.frontier Θs.flatten := by
  rw [← flatten_map_frontier_eq, ← flatten_map_frontier_eq, h]

private theorem boundaries_cast_eq {Ω₁ Ω₂ : List α} (h : Ω₁ = Ω₂) (c : ListComp Ω₁)
    (k : Fin (Ω₂.length + 1)) :
    k ∈ (ListComp.cast h c).boundaries ↔
      ∃ i ≤ c.blocks.length, (c.blocks.take i).flatten.length = k.1 := by
  subst h
  exact ListComp.mem_boundaries_iff_exists_prefix c k

private theorem blocks_cast_eq {Ω₁ Ω₂ : List α} (h : Ω₁ = Ω₂) (c : ListComp Ω₁) :
    (ListComp.cast h c).blocks = c.blocks := by
  subst h; rfl

/-- Underlying composition `α_Γ : ListComp Ω` of a fixed-frontier context
`Γ : ContextFrontier Ω`. -/
def ofContextFrontier {Ω : List α} (Γ : ContextFrontier Ω) : ListComp Ω where
  blocks := List.map Formula.frontier Γ.ctx
  blocks_ne_nil := fun b hb ↦ by
    rcases List.mem_map.mp hb with ⟨A, _, rfl⟩
    exact A.frontier_ne_nil
  flatten_blocks := Γ.frontier_eq

theorem blocks_ofContextFrontier {Ω : List α} (Γ : ContextFrontier Ω) :
    (ofContextFrontier Γ).blocks = (ListComp.ofContext Γ.ctx).blocks := rfl

theorem ofContextFrontier_eq_cast {Ω : List α} (Γ : ContextFrontier Ω) :
    ofContextFrontier Γ = ListComp.cast Γ.frontier_eq (ListComp.ofContext Γ.ctx) := by
  ext1
  rw [blocks_ofContextFrontier, blocks_cast_eq]

theorem ofContextFrontier_mono {Ω : List α} {Γ Θ : ContextFrontier Ω} (h : Γ ≤ Θ) :
    ofContextFrontier Γ ≤ ofContextFrontier Θ := by
  rw [ofContextFrontier_eq_cast, ofContextFrontier_eq_cast]
  have hm := ListComp.ofContext_mono h
  change ListComp.Refines _ _
  rw [ListComp.refines_iff_boundaries_subset] at hm ⊢
  intro k hk
  rw [boundaries_cast_eq] at hk ⊢
  rcases hk with ⟨i, hi, hik⟩
  have hlen : (Context.frontier Γ.ctx).length = Ω.length := congrArg List.length Γ.frontier_eq
  let k' : Fin ((Context.frontier Γ.ctx).length + 1) := ⟨k.1, by omega⟩
  have hk' : k' ∈ (ListComp.cast h.frontier_eq.symm (ListComp.ofContext Θ.ctx)).boundaries := by
    rw [boundaries_cast_eq]
    exact ⟨i, hi, hik⟩
  have hmem := hm hk'
  exact (ListComp.mem_boundaries_iff_exists_prefix (ListComp.ofContext Γ.ctx) k').mp hmem

private def RelPrimeBlocks (Xs Ys : List (Context α)) : Prop :=
  ∀ (k : ℕ) (hk : k < Xs.length) (hkY : k < Ys.length) (m : ℕ),
    0 < m → m < (Context.frontier (Xs[k]'hk)).length →
    ¬ ((∃ p ≤ (Xs[k]'hk).length, (Context.frontier ((Xs[k]'hk).take p)).length = m) ∧
       (∃ q ≤ (Ys[k]'hkY).length, (Context.frontier ((Ys[k]'hkY).take q)).length = m))

private theorem relPrime_of_pushout_split {Ω : List α} (Γ Θ : ContextFrontier Ω)
    {Γs Θs : List (Context α)}
    (hΓ_fl : Γs.flatten = Γ.ctx) (hΘ_fl : Θs.flatten = Θ.ctx)
    (hfr_Γ : Γs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks)
    (hfr_Θ : Θs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks) :
    RelPrimeBlocks Γs Θs := by
  intro k hk hkΘ m hm_pos hm_lt ⟨⟨p, hp, hpm⟩, ⟨q, hq, hqm⟩⟩
  have hfr_blocks : Γs.map Context.frontier = Θs.map Context.frontier := hfr_Γ.trans hfr_Θ.symm
  let prefΓ : Context α := (Γs.take k).flatten ++ (Γs[k]'hk).take p
  let prefΘ : Context α := (Θs.take k).flatten ++ (Θs[k]'hkΘ).take q
  have hΓ_pref : Γ.ctx.take prefΓ.length = prefΓ := by
    have hsplit : Γ.ctx = (Γs.take k).flatten ++ (Γs[k]'hk ++ (Γs.drop (k + 1)).flatten) := by
      have h1 : Γs = Γs.take k ++ [Γs[k]'hk] ++ Γs.drop (k + 1) := by
        rw [List.take_append_getElem, List.take_append_drop]
      have h2 := congrArg List.flatten h1
      rw [hΓ_fl, List.flatten_append, List.flatten_append, List.flatten_singleton,
        List.append_assoc] at h2
      exact h2
    have hfull : Γ.ctx = prefΓ ++ ((Γs[k]'hk).drop p ++ (Γs.drop (k + 1)).flatten) := by
      rw [hsplit]
      simp only [prefΓ, List.append_assoc]
      congr 1
      rw [← List.append_assoc ((Γs[k]'hk).take p), List.take_append_drop]
    rw [hfull, List.take_left]
  have hΘ_pref : Θ.ctx.take prefΘ.length = prefΘ := by
    have hsplit : Θ.ctx = (Θs.take k).flatten ++ (Θs[k]'hkΘ ++ (Θs.drop (k + 1)).flatten) := by
      have h1 : Θs = Θs.take k ++ [Θs[k]'hkΘ] ++ Θs.drop (k + 1) := by
        rw [List.take_append_getElem, List.take_append_drop]
      have h2 := congrArg List.flatten h1
      rw [hΘ_fl, List.flatten_append, List.flatten_append, List.flatten_singleton,
        List.append_assoc] at h2
      exact h2
    have hfull : Θ.ctx = prefΘ ++ ((Θs[k]'hkΘ).drop q ++ (Θs.drop (k + 1)).flatten) := by
      rw [hsplit]
      simp only [prefΘ, List.append_assoc]
      congr 1
      rw [← List.append_assoc ((Θs[k]'hkΘ).take q), List.take_append_drop]
    rw [hfull, List.take_left]
  have hpref_len_Γ : prefΓ.length ≤ Γ.ctx.length := by
    have := congrArg List.length hΓ_pref
    rw [List.length_take] at this
    omega
  have hpref_len_Θ : prefΘ.length ≤ Θ.ctx.length := by
    have := congrArg List.length hΘ_pref
    rw [List.length_take] at this
    omega
  have htake_fr : (Context.frontier (Γs.take k).flatten).length =
      (Context.frontier (Θs.take k).flatten).length := by
    have htake : (Γs.take k).map Context.frontier = (Θs.take k).map Context.frontier := by
      rw [List.map_take, List.map_take, hfr_blocks]
    rw [context_flatten_frontier_eq htake]
  have hlen_eq : (Context.frontier prefΓ).length = (Context.frontier prefΘ).length := by
    simp only [prefΓ, prefΘ, Context.frontier_append, List.length_append, htake_fr, hpm, hqm]
  have hbd_len : (Context.frontier prefΓ).length ≤ Ω.length := by
    have h1 : Context.frontier Γ.ctx =
        Context.frontier (Γ.ctx.take prefΓ.length) ++
          Context.frontier (Γ.ctx.drop prefΓ.length) := by
      rw [← Context.frontier_append, List.take_append_drop]
    have hlen := congrArg List.length h1
    rw [List.length_append, hΓ_pref, Γ.frontier_eq] at hlen
    omega
  let bdy : Fin (Ω.length + 1) := ⟨(Context.frontier prefΓ).length, by omega⟩
  have hbdyΓ : bdy ∈ (ofContextFrontier Γ).boundaries := by
    rw [ListComp.mem_boundaries_iff_exists_prefix]
    refine ⟨prefΓ.length, by simp [ofContextFrontier, hpref_len_Γ], ?_⟩
    change ((List.map Formula.frontier Γ.ctx).take prefΓ.length).flatten.length =
      (Context.frontier prefΓ).length
    rw [← List.map_take, hΓ_pref]
    rfl
  have hbdyΘ : bdy ∈ (ofContextFrontier Θ).boundaries := by
    rw [ListComp.mem_boundaries_iff_exists_prefix]
    refine ⟨prefΘ.length, by simp [ofContextFrontier, hpref_len_Θ], ?_⟩
    change ((List.map Formula.frontier Θ.ctx).take prefΘ.length).flatten.length =
      (Context.frontier prefΓ).length
    rw [← List.map_take, hΘ_pref]
    exact hlen_eq.symm
  have hbdy_join : bdy ∈ (ofContextFrontier Γ ⊔ ofContextFrontier Θ).boundaries := by
    change bdy ∈ (ListComp.supComp (ofContextFrontier Γ) (ofContextFrontier Θ)).boundaries
    rw [ListComp.boundaries_supComp]
    exact Finset.mem_inter.mpr ⟨hbdyΓ, hbdyΘ⟩
  rw [ListComp.mem_boundaries_iff_exists_prefix] at hbdy_join
  rcases hbdy_join with ⟨j, hj, hjk⟩
  rw [← hfr_Γ, List.length_map] at hj
  rw [← hfr_Γ, ← List.map_take, flatten_map_frontier_eq] at hjk
  have hjk' : (Context.frontier (Γs.take j).flatten).length =
      (Context.frontier (Γs.take k).flatten).length + m := by
    simpa [bdy, prefΓ, Context.frontier_append, List.length_append, hpm] using hjk
  have hmono : ∀ a b : ℕ, a ≤ b →
      (Context.frontier (Γs.take a).flatten).length ≤
        (Context.frontier (Γs.take b).flatten).length := by
    intro a b hab
    have htake : Γs.take b = Γs.take a ++ (Γs.drop a).take (b - a) := by
      rw [← List.take_append_drop a (Γs.take b), List.take_take, Nat.min_eq_left hab,
        List.drop_take]
    rw [htake, List.flatten_append, Context.frontier_append, List.length_append]
    omega
  have hk_lt_j : k < j := by
    by_contra hle
    have h1 := hmono j k (by omega)
    omega
  have hj_lt : j < k + 1 := by
    by_contra hge
    have h1 := hmono (k + 1) j (by omega)
    have htk1 : Γs.take (k + 1) = Γs.take k ++ [Γs[k]'hk] :=
      List.take_succ_eq_append_getElem hk
    rw [htk1, List.flatten_append, List.flatten_singleton, Context.frontier_append,
      List.length_append] at h1
    omega
  omega

private theorem split_blocks_at_frontier_prefix {Xs : List (Context α)}
    {j : ℕ} {C : Formula α} {D' : Context α}
    (hXD : ContextLE Xs.flatten (C :: D'))
    (hj_len : (Context.frontier (Xs.take j).flatten).length = C.frontier.length) :
    Context.frontier (Xs.take j).flatten = C.frontier ∧
      ContextLE (Xs.take j).flatten [C] ∧ ContextLE (Xs.drop j).flatten D' := by
  rcases ContextLE.iff_cons_right.mp hXD with ⟨Γ₁, Γ₂, hΓeq, hdC, hΓ₂⟩
  have hfr1 : Context.frontier Γ₁ = C.frontier := hdC.frontier_eq
  have htake_eq : (Xs.take j).flatten ++ (Xs.drop j).flatten = Γ₁ ++ Γ₂ := by
    rw [← List.flatten_append, List.take_append_drop, hΓeq]
  have hfr_eq : Context.frontier (Xs.take j).flatten ++
      Context.frontier (Xs.drop j).flatten =
      Context.frontier Γ₁ ++ Context.frontier Γ₂ := by
    rw [← Context.frontier_append, htake_eq, Context.frontier_append]
  have hlen1 : (Context.frontier (Xs.take j).flatten).length =
      (Context.frontier Γ₁).length := by rw [hj_len, hfr1]
  have hfr_pair := List.append_inj hfr_eq hlen1
  have hlen_take : (Xs.take j).flatten.length = Γ₁.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : ∃ M, Γ₁ = (Xs.take j).flatten ++ M ∧ M ≠ [] := by
        rcases List.append_eq_append_iff.mp htake_eq with ⟨M, h1, _⟩ | ⟨M, h1, _⟩
        · have hMl : 0 < M.length := by
            have := congrArg List.length h1; rw [List.length_append] at this; omega
          exact ⟨M, h1, List.ne_nil_of_length_pos hMl⟩
        · exfalso; have := congrArg List.length h1; rw [List.length_append] at this; omega
      rcases this with ⟨M, hΓ₁eq, hMne⟩
      have hfrM := hΓ₁eq ▸ hfr_pair.1
      rw [Context.frontier_append] at hfrM
      have hMnil : Context.frontier M = [] := by
        have := congrArg List.length hfrM
        rw [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact hMne (Context.frontier_eq_nil_iff.mp hMnil)
    · have : ∃ M, (Xs.take j).flatten = Γ₁ ++ M ∧ M ≠ [] := by
        rcases List.append_eq_append_iff.mp htake_eq with ⟨M, h1, _⟩ | ⟨M, h1, _⟩
        · exfalso; have := congrArg List.length h1; rw [List.length_append] at this; omega
        · have hMl : 0 < M.length := by
            have := congrArg List.length h1; rw [List.length_append] at this; omega
          exact ⟨M, h1, List.ne_nil_of_length_pos hMl⟩
      rcases this with ⟨M, hXeq, hMne⟩
      have hfrM := hXeq ▸ hfr_pair.1.symm
      rw [Context.frontier_append] at hfrM
      have hMnil : Context.frontier M = [] := by
        have := congrArg List.length hfrM
        rw [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      exact hMne (Context.frontier_eq_nil_iff.mp hMnil)
  have hpair_ctx := List.append_inj htake_eq hlen_take
  refine ⟨hpair_ctx.1 ▸ hfr1, ?_, ?_⟩
  · rw [hpair_ctx.1]; exact ContextLE.single hdC
  · rw [hpair_ctx.2]; exact hΓ₂

private theorem exists_block_prefix_of_relPrime_splits :
    ∀ (Xs Ys : List (Context α)),
      Xs.length = Ys.length →
      RelPrimeBlocks Xs Ys →
      Xs.map Context.frontier = Ys.map Context.frontier →
      ∀ {X₁ X₂ Y₁ Y₂ : Context α} {L : ℕ},
        Xs.flatten = X₁ ++ X₂ →
        Ys.flatten = Y₁ ++ Y₂ →
        (Context.frontier X₁).length = L →
        (Context.frontier Y₁).length = L →
        ∃ j ≤ Xs.length, L = (Context.frontier (Xs.take j).flatten).length
  | [], _, _, _, _, X₁, _, _, _, L, hXfl, _, hLX, _ => by
    have hX₁ : X₁ = [] := (List.append_eq_nil_iff.mp hXfl.symm).1
    subst hX₁
    exact ⟨0, le_rfl, by simpa using hLX.symm⟩
  | _ :: _, [], hlen, _, _, _, _, _, _, _, _, _, _, _ => absurd hlen (by simp)
  | X₀ :: Xs', Y₀ :: Ys', hlen, hrel, hfr, X₁, X₂, Y₁, Y₂, L, hXfl, hYfl, hLX, hLY => by
    simp only [List.map_cons, List.cons.injEq] at hfr
    rcases hfr with ⟨hfr₀, hfr'⟩
    let L₀ := (Context.frontier X₀).length
    have hLX₀ : (Context.frontier X₀).length = L₀ := rfl
    have hLY₀ : (Context.frontier Y₀).length = L₀ := by rw [← hfr₀]
    rcases Nat.eq_zero_or_pos L with rfl | hL_pos
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · by_cases hL_lt : L < L₀
      · exfalso
        simp only [List.flatten_cons] at hXfl hYfl
        have hp : ∃ p ≤ X₀.length, (Context.frontier (X₀.take p)).length = L := by
          rcases List.append_eq_append_iff.mp hXfl with ⟨M, hX₁, _⟩ | ⟨M, hX₀, _⟩
          · exfalso
            have := congrArg (fun Z ↦ (Context.frontier Z).length) hX₁
            rw [Context.frontier_append, List.length_append, hLX, hLX₀] at this
            omega
          · refine ⟨X₁.length, ?_, ?_⟩
            · have := congrArg List.length hX₀; rw [List.length_append] at this; omega
            · rw [hX₀, List.take_left, hLX]
        have hq : ∃ q ≤ Y₀.length, (Context.frontier (Y₀.take q)).length = L := by
          rcases List.append_eq_append_iff.mp hYfl with ⟨M, hY₁, _⟩ | ⟨M, hY₀, _⟩
          · exfalso
            have := congrArg (fun Z ↦ (Context.frontier Z).length) hY₁
            rw [Context.frontier_append, List.length_append, hLY, hLY₀] at this
            omega
          · refine ⟨Y₁.length, ?_, ?_⟩
            · have := congrArg List.length hY₀; rw [List.length_append] at this; omega
            · rw [hY₀, List.take_left, hLY]
        exact hrel 0 (by simp) (by simp) L hL_pos hL_lt ⟨hp, hq⟩
      · have hL_ge : L₀ ≤ L := Nat.le_of_not_lt hL_lt
        simp only [List.flatten_cons] at hXfl hYfl
        have hX_rem : ∃ M, Xs'.flatten = M ++ X₂ ∧ (Context.frontier M).length = L - L₀ := by
          rcases List.append_eq_append_iff.mp hXfl with ⟨M, hX₁, hXs'⟩ | ⟨M, hX₀, hX₂⟩
          · refine ⟨M, hXs', ?_⟩
            have := congrArg (fun Z ↦ (Context.frontier Z).length) hX₁
            rw [Context.frontier_append, List.length_append, hLX, hLX₀] at this
            omega
          · have hlen0 := congrArg (fun Z ↦ (Context.frontier Z).length) hX₀
            rw [Context.frontier_append, List.length_append, hLX, hLX₀] at hlen0
            have hMnil : M = [] :=
              Context.frontier_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega))
            subst hMnil
            exact ⟨[], by simpa using hX₂.symm, by simp; omega⟩
        have hY_rem : ∃ N, Ys'.flatten = N ++ Y₂ ∧ (Context.frontier N).length = L - L₀ := by
          rcases List.append_eq_append_iff.mp hYfl with ⟨N, hY₁, hYs'⟩ | ⟨N, hY₀, hY₂⟩
          · refine ⟨N, hYs', ?_⟩
            have := congrArg (fun Z ↦ (Context.frontier Z).length) hY₁
            rw [Context.frontier_append, List.length_append, hLY, hLY₀] at this
            omega
          · have hlen0 := congrArg (fun Z ↦ (Context.frontier Z).length) hY₀
            rw [Context.frontier_append, List.length_append, hLY, hLY₀] at hlen0
            have hNnil : N = [] :=
              Context.frontier_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero (by omega))
            subst hNnil
            exact ⟨[], by simpa using hY₂.symm, by simp; omega⟩
        rcases hX_rem with ⟨M, hXs', hLM⟩
        rcases hY_rem with ⟨N, hYs', hLN⟩
        have hrel' : RelPrimeBlocks Xs' Ys' := fun k hk hkY m hm_pos hm_lt hpair ↦
          hrel (k + 1) (by simp; omega) (by simp; omega) m hm_pos hm_lt hpair
        rcases exists_block_prefix_of_relPrime_splits Xs' Ys'
            (by simp only [List.length_cons] at hlen; omega) hrel' hfr' hXs' hYs' hLM hLN with
          ⟨j', hj', hj'L⟩
        refine ⟨j' + 1, by simp; omega, ?_⟩
        simp only [List.take_succ_cons, List.flatten_cons, Context.frontier_append,
          List.length_append]
        change L = L₀ + (Context.frontier (Xs'.take j').flatten).length
        omega

private theorem boundaries_of_relPrime_common_upper {Xs Ys : List (Context α)} {D : Context α}
    (hlenXY : Xs.length = Ys.length)
    (hfrXY : Xs.map Context.frontier = Ys.map Context.frontier)
    (hrelXY : RelPrimeBlocks Xs Ys)
    (hXD : ContextLE Xs.flatten D) (hYD : ContextLE Ys.flatten D) :
    ∀ i ≤ D.length, ∃ j ≤ Xs.length,
      (Context.frontier (D.take i)).length = (Context.frontier (Xs.take j).flatten).length := by
  intro i _
  have hXD' : ContextLE Xs.flatten (D.take i ++ D.drop i) := by
    rwa [List.take_append_drop]
  have hYD' : ContextLE Ys.flatten (D.take i ++ D.drop i) := by
    rwa [List.take_append_drop]
  rcases ContextLE.split_right hXD' with ⟨X₁, X₂, hXfl, hX₁, _⟩
  rcases ContextLE.split_right hYD' with ⟨Y₁, Y₂, hYfl, hY₁, _⟩
  exact exists_block_prefix_of_relPrime_splits Xs Ys hlenXY hrelXY hfrXY hXfl hYfl
    (congrArg List.length hX₁.frontier_eq) (congrArg List.length hY₁.frontier_eq)

end Helpers

/-! ### Self-contained mutual well-founded recursion for `formulaJoin` and `contextJoin` -/

section RecursiveJoin

variable {α : Type*}

/-- Explicit pushout coarsening `bΓ` of `ofContextFrontier Γ` to
`ofContextFrontier Γ ⊔ ofContextFrontier Θ`. -/
noncomputable def pushoutLeft {Ω : List α} (Γ Θ : ContextFrontier Ω) :
    ListComp (ListComp.ofContext Γ.ctx).blocks :=
  Classical.choose (le_sup_left : ofContextFrontier Γ ≤ ofContextFrontier Γ ⊔ ofContextFrontier Θ)

/-- Explicit pushout coarsening `bΘ` of `ofContextFrontier Θ` to
`ofContextFrontier Γ ⊔ ofContextFrontier Θ`. -/
noncomputable def pushoutRight {Ω : List α} (Γ Θ : ContextFrontier Ω) :
    ListComp (ListComp.ofContext Θ.ctx).blocks :=
  Classical.choose (le_sup_right : ofContextFrontier Θ ≤ ofContextFrontier Γ ⊔ ofContextFrontier Θ)

theorem comp_pushoutLeft {Ω : List α} (Γ Θ : ContextFrontier Ω) :
    ListComp.comp (ofContextFrontier Γ) (pushoutLeft Γ Θ) =
      ofContextFrontier Γ ⊔ ofContextFrontier Θ :=
  Classical.choose_spec
    (le_sup_left : ofContextFrontier Γ ≤ ofContextFrontier Γ ⊔ ofContextFrontier Θ)

theorem comp_pushoutRight {Ω : List α} (Γ Θ : ContextFrontier Ω) :
    ListComp.comp (ofContextFrontier Θ) (pushoutRight Γ Θ) =
      ofContextFrontier Γ ⊔ ofContextFrontier Θ :=
  Classical.choose_spec
    (le_sup_right : ofContextFrontier Θ ≤ ofContextFrontier Γ ⊔ ofContextFrontier Θ)

private theorem map_frontier_splitAlongCoarsening_of_comp {Ω : List α} (Γ : ContextFrontier Ω)
    (b : ListComp (ListComp.ofContext Γ.ctx).blocks) :
    (splitAlongCoarsening Γ.ctx b).map Context.frontier =
      (ListComp.comp (ofContextFrontier Γ) b).blocks :=
  map_frontier_splitAlongCoarsening Γ.ctx b

/-- Single-block formula join parameterized by a binary operation `fj₀` on
`FormulaFrontier (Context.frontier Γ₁)`. -/
def blockJoinWith (Γ₁ Θ₁ : Context α) (hΓ₁ : Γ₁ ≠ []) (hΘ₁ : Θ₁ ≠ [])
    (hfr : Context.frontier Γ₁ = Context.frontier Θ₁)
    (fj₀ : FormulaFrontier (Context.frontier Γ₁) → FormulaFrontier (Context.frontier Γ₁) →
      FormulaFrontier (Context.frontier Γ₁)) : Formula α :=
  (fj₀ ⟨Context.toFormula Γ₁ hΓ₁, by simp [Context.frontier_toFormula]⟩
    ⟨Context.toFormula Θ₁ hΘ₁, by simp [Context.frontier_toFormula, hfr]⟩).1

theorem frontier_blockJoinWith (Γ₁ Θ₁ : Context α) (hΓ₁ : Γ₁ ≠ []) (hΘ₁ : Θ₁ ≠ [])
    (hfr : Context.frontier Γ₁ = Context.frontier Θ₁)
    (fj₀ : FormulaFrontier (Context.frontier Γ₁) → FormulaFrontier (Context.frontier Γ₁) →
      FormulaFrontier (Context.frontier Γ₁)) :
    (blockJoinWith Γ₁ Θ₁ hΓ₁ hΘ₁ hfr fj₀).frontier = Context.frontier Γ₁ :=
  (fj₀ _ _).2

/-- Pointwise block join of two aligned lists of non-empty subcontexts using a length-bounded
formula join operation `fj`. -/
def listBlockJoinWith :
    (Γs Θs : List (Context α)) →
    Γs.length = Θs.length →
    (∀ g ∈ Γs, g ≠ []) →
    (∀ t ∈ Θs, t ≠ []) →
    Γs.map Context.frontier = Θs.map Context.frontier →
    (∀ {W : List α}, W.length ≤ (Context.frontier Γs.flatten).length →
      FormulaFrontier W → FormulaFrontier W → FormulaFrontier W) →
    Context α
  | [], [], _, _, _, _, _ => []
  | Γ₁ :: Γs', Θ₁ :: Θs', hlen, hΓne, hΘne, hfr, fj =>
    let hΓ₁ : Γ₁ ≠ [] := hΓne Γ₁ List.mem_cons_self
    let hΘ₁ : Θ₁ ≠ [] := hΘne Θ₁ List.mem_cons_self
    let hfr₁ : Context.frontier Γ₁ = Context.frontier Θ₁ := by
      simp only [List.map_cons, List.cons.injEq] at hfr; exact hfr.1
    have hW₁ : (Context.frontier Γ₁).length ≤ (Context.frontier (Γ₁ :: Γs').flatten).length := by
      simp only [List.flatten_cons, Context.frontier_append, List.length_append]
      omega
    blockJoinWith Γ₁ Θ₁ hΓ₁ hΘ₁ hfr₁ (fj hW₁) ::
      listBlockJoinWith Γs' Θs'
        (by simp only [List.length_cons] at hlen; omega)
        (fun g hg ↦ hΓne g (List.mem_cons_of_mem _ hg))
        (fun t ht ↦ hΘne t (List.mem_cons_of_mem _ ht))
        (by simp only [List.map_cons, List.cons.injEq] at hfr; exact hfr.2)
        (fun {_} hW ↦ fj (by
          simp only [List.flatten_cons, Context.frontier_append, List.length_append]
          omega))
  | [], _ :: _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _, _ => absurd hlen (by simp)

theorem frontier_listBlockJoinWith :
    ∀ (Γs Θs : List (Context α)) (hlen : Γs.length = Θs.length)
      (hΓne : ∀ g ∈ Γs, g ≠ []) (hΘne : ∀ t ∈ Θs, t ≠ [])
      (hfr : Γs.map Context.frontier = Θs.map Context.frontier)
      (fj : ∀ {W : List α}, W.length ≤ (Context.frontier Γs.flatten).length →
        FormulaFrontier W → FormulaFrontier W → FormulaFrontier W),
      Context.frontier (listBlockJoinWith Γs Θs hlen hΓne hΘne hfr fj) =
        Context.frontier Γs.flatten
  | [], [], _, _, _, _, _ => rfl
  | Γ₁ :: Γs', Θ₁ :: Θs', hlen, hΓne, hΘne, hfr, fj => by
    simp only [listBlockJoinWith, Context.frontier_cons, List.flatten_cons,
      Context.frontier_append]
    rw [frontier_blockJoinWith, frontier_listBlockJoinWith]
  | [], _ :: _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _, _ => absurd hlen (by simp)

/-- Pushout-based join of two contexts in `ContextFrontier Ω`, parameterized by a formula join
operation `fj` on frontiers of length at most `Ω.length`. -/
noncomputable def pushoutJoinWith {Ω : List α} (Γ Θ : ContextFrontier Ω)
    (fj : ∀ {W : List α}, W.length ≤ Ω.length →
      FormulaFrontier W → FormulaFrontier W → FormulaFrontier W) :
    ContextFrontier Ω :=
  let Γs := splitAlongCoarsening Γ.ctx (pushoutLeft Γ Θ)
  let Θs := splitAlongCoarsening Θ.ctx (pushoutRight Γ Θ)
  have hmapΓ : Γs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks := by
    rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutLeft]
  have hmapΘ : Θs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks := by
    rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutRight]
  have hfr : Γs.map Context.frontier = Θs.map Context.frontier := hmapΓ.trans hmapΘ.symm
  have hlen : Γs.length = Θs.length := by
    have := congrArg List.length hfr
    simpa [List.length_map] using this
  have hfl_len : (Context.frontier Γs.flatten).length = Ω.length := by
    rw [flatten_splitAlongCoarsening, Γ.frontier_eq]
  ⟨listBlockJoinWith Γs Θs hlen (mem_splitAlongCoarsening_ne_nil Γ.ctx _)
      (mem_splitAlongCoarsening_ne_nil Θ.ctx _) hfr
      (fun {_} hW ↦ fj (hW.trans_eq hfl_len)),
    by rw [frontier_listBlockJoinWith, flatten_splitAlongCoarsening, Γ.frontier_eq]⟩

/-- Binary join `formulaJoin A B` in `FormulaFrontier Ω`, defined by well-founded recursion on
`Ω.length` by peeling the shared leading atom of `ψ[A]` and `ψ[B]` and applying the pushout join
on the remaining frontier `Ω_rest`. -/
noncomputable def formulaJoin :
    {Ω : List α} → FormulaFrontier Ω → FormulaFrontier Ω → FormulaFrontier Ω
  | [], A, _ => absurd A.2 A.1.frontier_ne_nil
  | p :: Ω_rest, A, B =>
    let Γ_A : ContextFrontier Ω_rest :=
      ⟨A.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons A.2).2⟩
    let Γ_B : ContextFrontier Ω_rest :=
      ⟨B.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons B.2).2⟩
    let M_rest : ContextFrontier Ω_rest :=
      pushoutJoinWith Γ_A Γ_B (fun {_} _ X Y ↦ formulaJoin X Y)
    ⟨Context.toFormula (Formula.atom p :: M_rest.ctx) (List.cons_ne_nil _ _),
      by simp [M_rest.frontier_eq]⟩
termination_by Ω => Ω.length
decreasing_by
  simp only [List.length_cons]
  omega

/-- Explicit binary join `contextJoin Γ Θ` in `ContextFrontier Ω`, formed by splitting `Γ` and
`Θ` along the pushout of their compositions and taking `formulaJoin` on each block. -/
noncomputable def contextJoin {Ω : List α} (Γ Θ : ContextFrontier Ω) : ContextFrontier Ω :=
  pushoutJoinWith Γ Θ (fun {_} _ X Y ↦ formulaJoin X Y)

/-- Recursive unfolding equation for `formulaJoin` on a non-empty frontier `p :: Ω_rest`. -/
theorem formulaJoin_cons_eq {p : α} {Ω_rest : List α}
    (A B : FormulaFrontier (p :: Ω_rest)) :
    let Γ_A : ContextFrontier Ω_rest :=
      ⟨A.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons A.2).2⟩
    let Γ_B : ContextFrontier Ω_rest :=
      ⟨B.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons B.2).2⟩
    formulaJoin A B =
      ⟨Context.toFormula (Formula.atom p :: (contextJoin Γ_A Γ_B).ctx) (List.cons_ne_nil _ _),
        by simp [(contextJoin Γ_A Γ_B).frontier_eq]⟩ := by
  rw [formulaJoin]
  rfl

/-- Block-level formula join `formulaJoin ⟨φ[Γ₁], _⟩ ⟨φ[Θ₁], _⟩` for two non-empty contexts with
equal frontier. -/
noncomputable def blockJoin (Γ₁ Θ₁ : Context α) (hΓ₁ : Γ₁ ≠ []) (hΘ₁ : Θ₁ ≠ [])
    (hfr : Context.frontier Γ₁ = Context.frontier Θ₁) : Formula α :=
  blockJoinWith Γ₁ Θ₁ hΓ₁ hΘ₁ hfr formulaJoin

theorem frontier_blockJoin (Γ₁ Θ₁ : Context α) (hΓ₁ : Γ₁ ≠ []) (hΘ₁ : Θ₁ ≠ [])
    (hfr : Context.frontier Γ₁ = Context.frontier Θ₁) :
    (blockJoin Γ₁ Θ₁ hΓ₁ hΘ₁ hfr).frontier = Context.frontier Γ₁ :=
  frontier_blockJoinWith Γ₁ Θ₁ hΓ₁ hΘ₁ hfr formulaJoin

/-- Pointwise block join `[φ[Γ₁] ⊔ φ[Θ₁], ..., φ[Γₖ] ⊔ φ[Θₖ]]` of two aligned lists of
non-empty subcontexts. -/
noncomputable def listBlockJoin (Γs Θs : List (Context α))
    (hlen : Γs.length = Θs.length)
    (hΓne : ∀ g ∈ Γs, g ≠ [])
    (hΘne : ∀ t ∈ Θs, t ≠ [])
    (hfr : Γs.map Context.frontier = Θs.map Context.frontier) : Context α :=
  listBlockJoinWith Γs Θs hlen hΓne hΘne hfr (fun {_} _ X Y ↦ formulaJoin X Y)

theorem frontier_listBlockJoin (Γs Θs : List (Context α))
    (hlen : Γs.length = Θs.length)
    (hΓne : ∀ g ∈ Γs, g ≠ [])
    (hΘne : ∀ t ∈ Θs, t ≠ [])
    (hfr : Γs.map Context.frontier = Θs.map Context.frontier) :
    Context.frontier (listBlockJoin Γs Θs hlen hΓne hΘne hfr) = Context.frontier Γs.flatten :=
  frontier_listBlockJoinWith Γs Θs hlen hΓne hΘne hfr _

private theorem listBlockJoin_cons (Γ₁ Θ₁ : Context α) (Γs' Θs' : List (Context α))
    (hlen : (Γ₁ :: Γs').length = (Θ₁ :: Θs').length)
    (hΓne : ∀ g ∈ Γ₁ :: Γs', g ≠ [])
    (hΘne : ∀ t ∈ Θ₁ :: Θs', t ≠ [])
    (hfr : (Γ₁ :: Γs').map Context.frontier = (Θ₁ :: Θs').map Context.frontier) :
    listBlockJoin (Γ₁ :: Γs') (Θ₁ :: Θs') hlen hΓne hΘne hfr =
      blockJoin Γ₁ Θ₁ (hΓne Γ₁ List.mem_cons_self) (hΘne Θ₁ List.mem_cons_self)
        (by simp only [List.map_cons, List.cons.injEq] at hfr; exact hfr.1) ::
      listBlockJoin Γs' Θs' (by simp only [List.length_cons] at hlen; omega)
        (fun g hg ↦ hΓne g (List.mem_cons_of_mem _ hg))
        (fun t ht ↦ hΘne t (List.mem_cons_of_mem _ ht))
        (by simp only [List.map_cons, List.cons.injEq] at hfr; exact hfr.2) := rfl

private theorem listBlockJoin_append :
    ∀ (Γs₁ Γs₂ Θs₁ Θs₂ : List (Context α))
      (hlen1 : Γs₁.length = Θs₁.length) (hlen2 : Γs₂.length = Θs₂.length)
      (hΓne : ∀ g ∈ Γs₁ ++ Γs₂, g ≠ []) (hΘne : ∀ t ∈ Θs₁ ++ Θs₂, t ≠ [])
      (hfr1 : Γs₁.map Context.frontier = Θs₁.map Context.frontier)
      (hfr2 : Γs₂.map Context.frontier = Θs₂.map Context.frontier),
      listBlockJoin (Γs₁ ++ Γs₂) (Θs₁ ++ Θs₂) (by simp [hlen1, hlen2]) hΓne hΘne
        (by simp [List.map_append, hfr1, hfr2]) =
      listBlockJoin Γs₁ Θs₁ hlen1 (fun g hg ↦ hΓne g (List.mem_append_left _ hg))
        (fun t ht ↦ hΘne t (List.mem_append_left _ ht)) hfr1 ++
      listBlockJoin Γs₂ Θs₂ hlen2 (fun g hg ↦ hΓne g (List.mem_append_right _ hg))
        (fun t ht ↦ hΘne t (List.mem_append_right _ ht)) hfr2
  | [], _, [], _, _, _, _, _, _, _ => rfl
  | [], _, _ :: _, _, hlen1, _, _, _, _, _ => absurd hlen1 (by simp)
  | _ :: _, _, [], _, hlen1, _, _, _, _, _ => absurd hlen1 (by simp)
  | Γ₁ :: Γs₁', Γs₂, Θ₁ :: Θs₁', Θs₂, hlen1, hlen2, hΓne, hΘne, hfr1, hfr2 => by
    change blockJoin Γ₁ Θ₁ _ _ _ :: listBlockJoin (Γs₁' ++ Γs₂) (Θs₁' ++ Θs₂) _ _ _ _ =
      blockJoin Γ₁ Θ₁ _ _ _ :: (listBlockJoin Γs₁' Θs₁' _ _ _ _ ++ listBlockJoin Γs₂ Θs₂ _ _ _ _)
    congr 1
    exact listBlockJoin_append Γs₁' Γs₂ Θs₁' Θs₂
      (by simp only [List.length_cons] at hlen1; omega) hlen2
      (fun g hg ↦ hΓne g (List.mem_cons_of_mem _ hg))
      (fun t ht ↦ hΘne t (List.mem_cons_of_mem _ ht))
      (by simp only [List.map_cons, List.cons.injEq] at hfr1; exact hfr1.2) hfr2

private theorem listBlockJoin_congr {A₁ A₂ B₁ B₂ : List (Context α)}
    (hA : A₁ = A₂) (hB : B₁ = B₂)
    (hl₁ : A₁.length = B₁.length) (hl₂ : A₂.length = B₂.length)
    (hneA₁ : ∀ g ∈ A₁, g ≠ []) (hneA₂ : ∀ g ∈ A₂, g ≠ [])
    (hneB₁ : ∀ t ∈ B₁, t ≠ []) (hneB₂ : ∀ t ∈ B₂, t ≠ [])
    (hfr₁ : A₁.map Context.frontier = B₁.map Context.frontier)
    (hfr₂ : A₂.map Context.frontier = B₂.map Context.frontier) :
    listBlockJoin A₁ B₁ hl₁ hneA₁ hneB₁ hfr₁ = listBlockJoin A₂ B₂ hl₂ hneA₂ hneB₂ hfr₂ := by
  subst hA; subst hB; rfl

private theorem formulaJoin_val_congr {Ω₁ Ω₂ : List α} (h : Ω₁ = Ω₂)
    (A₁ B₁ : FormulaFrontier Ω₁) (A₂ B₂ : FormulaFrontier Ω₂)
    (hA : A₁.1 = A₂.1) (hB : B₁.1 = B₂.1) :
    (formulaJoin A₁ B₁).1 = (formulaJoin A₂ B₂).1 := by
  subst h; rw [Subtype.ext hA, Subtype.ext hB]

/-! ### Simultaneous strong induction for `IsLUB` of `formulaJoin` and `contextJoin` -/

private theorem contextLE_left_listBlockJoin_of_lub :
    ∀ (Γs Θs : List (Context α)) (hlen : Γs.length = Θs.length)
      (hΓne : ∀ g ∈ Γs, g ≠ []) (hΘne : ∀ t ∈ Θs, t ≠ [])
      (hfr : Γs.map Context.frontier = Θs.map Context.frontier),
      (∀ {W : List α}, W.length ≤ (Context.frontier Γs.flatten).length →
        ∀ X Y : FormulaFrontier W, IsLUB {X, Y} (formulaJoin X Y)) →
      ContextLE Γs.flatten (listBlockJoin Γs Θs hlen hΓne hΘne hfr)
  | [], [], _, _, _, _, _ => ContextLE.nil
  | Γ₁ :: Γs', Θ₁ :: Θs', hlen, hΓne, hΘne, hfr, hLub => by
    rw [listBlockJoin_cons]; simp only [List.flatten_cons]
    have hΓ₁ : Γ₁ ≠ [] := hΓne Γ₁ List.mem_cons_self
    have hΘ₁ : Θ₁ ≠ [] := hΘne Θ₁ List.mem_cons_self
    have hfr₁ : Context.frontier Γ₁ = Context.frontier Θ₁ := (List.cons.inj hfr).1
    have hW₁ : (Context.frontier Γ₁).length ≤ (Context.frontier (Γ₁ :: Γs').flatten).length := by
      simp only [List.flatten_cons, Context.frontier_append, List.length_append]; omega
    have hhead : ContextLE Γ₁ [blockJoin Γ₁ Θ₁ hΓ₁ hΘ₁ hfr₁] := by
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΓ₁]
      exact (hLub hW₁ ⟨Context.toFormula Γ₁ hΓ₁, by simp⟩
        ⟨Context.toFormula Θ₁ hΘ₁, by simp [hfr₁]⟩).1 (Set.mem_insert _ _)
    exact ContextLE.append hhead (contextLE_left_listBlockJoin_of_lub Γs' Θs'
      (by simp only [List.length_cons] at hlen; omega)
      (fun g hg ↦ hΓne g (List.mem_cons_of_mem _ hg))
      (fun t ht ↦ hΘne t (List.mem_cons_of_mem _ ht)) (List.cons.inj hfr).2
      (fun {_} hW ↦ hLub (by
        simp only [List.flatten_cons, Context.frontier_append, List.length_append]; omega)))
  | [], _ :: _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _, _ => absurd hlen (by simp)

private theorem contextLE_right_listBlockJoin_of_lub :
    ∀ (Γs Θs : List (Context α)) (hlen : Γs.length = Θs.length)
      (hΓne : ∀ g ∈ Γs, g ≠ []) (hΘne : ∀ t ∈ Θs, t ≠ [])
      (hfr : Γs.map Context.frontier = Θs.map Context.frontier),
      (∀ {W : List α}, W.length ≤ (Context.frontier Γs.flatten).length →
        ∀ X Y : FormulaFrontier W, IsLUB {X, Y} (formulaJoin X Y)) →
      ContextLE Θs.flatten (listBlockJoin Γs Θs hlen hΓne hΘne hfr)
  | [], [], _, _, _, _, _ => ContextLE.nil
  | Γ₁ :: Γs', Θ₁ :: Θs', hlen, hΓne, hΘne, hfr, hLub => by
    rw [listBlockJoin_cons]; simp only [List.flatten_cons]
    have hΓ₁ : Γ₁ ≠ [] := hΓne Γ₁ List.mem_cons_self
    have hΘ₁ : Θ₁ ≠ [] := hΘne Θ₁ List.mem_cons_self
    have hfr₁ : Context.frontier Γ₁ = Context.frontier Θ₁ := (List.cons.inj hfr).1
    have hW₁ : (Context.frontier Γ₁).length ≤ (Context.frontier (Γ₁ :: Γs').flatten).length := by
      simp only [List.flatten_cons, Context.frontier_append, List.length_append]; omega
    have hhead : ContextLE Θ₁ [blockJoin Γ₁ Θ₁ hΓ₁ hΘ₁ hfr₁] := by
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΘ₁]
      exact (hLub hW₁ ⟨Context.toFormula Γ₁ hΓ₁, by simp⟩
        ⟨Context.toFormula Θ₁ hΘ₁, by simp [hfr₁]⟩).1
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact ContextLE.append hhead (contextLE_right_listBlockJoin_of_lub Γs' Θs'
      (by simp only [List.length_cons] at hlen; omega)
      (fun g hg ↦ hΓne g (List.mem_cons_of_mem _ hg))
      (fun t ht ↦ hΘne t (List.mem_cons_of_mem _ ht)) (List.cons.inj hfr).2
      (fun {_} hW ↦ hLub (by
        simp only [List.flatten_cons, Context.frontier_append, List.length_append]; omega)))
  | [], _ :: _, hlen, _, _, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _, _, _ => absurd hlen (by simp)

private def JoinMasterCtxProp (α : Type*) (n : ℕ) : Prop :=
  ∀ (D : Context α) (Xs Ys : List (Context α)) (hlenXY : Xs.length = Ys.length)
    (hXne : ∀ g ∈ Xs, g ≠ []) (hYne : ∀ t ∈ Ys, t ≠ [])
    (hfrXY : Xs.map Context.frontier = Ys.map Context.frontier),
    (Context.frontier Xs.flatten).length = n →
    RelPrimeBlocks Xs Ys →
    ContextLE Xs.flatten D → ContextLE Ys.flatten D →
    ContextLE (listBlockJoin Xs Ys hlenXY hXne hYne hfrXY) D

private def JoinMasterProp (α : Type*) (n : ℕ) : Prop :=
  (∀ {Ω : List α}, Ω.length = n → ∀ A B : FormulaFrontier Ω,
    IsLUB {A, B} (formulaJoin A B)) ∧
  JoinMasterCtxProp α n

private theorem contextJoin_isLUB_of_master {Ω : List α} (Γ Θ : ContextFrontier Ω)
    (hLub : ∀ {W : List α}, W.length ≤ Ω.length →
      ∀ X Y : FormulaFrontier W, IsLUB {X, Y} (formulaJoin X Y))
    (hCtx : JoinMasterCtxProp α Ω.length) :
    IsLUB {Γ, Θ} (contextJoin Γ Θ) := by
  let Γs := splitAlongCoarsening Γ.ctx (pushoutLeft Γ Θ)
  let Θs := splitAlongCoarsening Θ.ctx (pushoutRight Γ Θ)
  have hmapΓ : Γs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks := by
    rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutLeft]
  have hmapΘ : Θs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks := by
    rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutRight]
  have hfr : Γs.map Context.frontier = Θs.map Context.frontier := hmapΓ.trans hmapΘ.symm
  have hlen : Γs.length = Θs.length := by
    have := congrArg List.length hfr; simpa [List.length_map] using this
  have hΓ_fl : Γs.flatten = Γ.ctx := flatten_splitAlongCoarsening Γ.ctx _
  have hΘ_fl : Θs.flatten = Θ.ctx := flatten_splitAlongCoarsening Θ.ctx _
  have hΓne : ∀ g ∈ Γs, g ≠ [] := mem_splitAlongCoarsening_ne_nil Γ.ctx _
  have hΘne : ∀ t ∈ Θs, t ≠ [] := mem_splitAlongCoarsening_ne_nil Θ.ctx _
  have hfl_len : (Context.frontier Γs.flatten).length = Ω.length := by rw [hΓ_fl, Γ.frontier_eq]
  have hrel := relPrime_of_pushout_split Γ Θ hΓ_fl hΘ_fl hmapΓ hmapΘ
  constructor
  · intro X hX
    rcases hX with hXΓ | hXΘ
    · rw [hXΓ]; change ContextLE Γ.ctx (listBlockJoin Γs Θs hlen hΓne hΘne hfr); rw [← hΓ_fl]
      exact contextLE_left_listBlockJoin_of_lub Γs Θs hlen hΓne hΘne hfr
        (fun {_} hW ↦ hLub (hW.trans_eq hfl_len))
    · rw [Set.mem_singleton_iff] at hXΘ; rw [hXΘ]
      change ContextLE Θ.ctx (listBlockJoin Γs Θs hlen hΓne hΘne hfr); rw [← hΘ_fl]
      exact contextLE_right_listBlockJoin_of_lub Γs Θs hlen hΓne hΘne hfr
        (fun {_} hW ↦ hLub (hW.trans_eq hfl_len))
  · intro Δ hΔ
    exact hCtx Δ.ctx Γs Θs hlen hΓne hΘne hfr hfl_len hrel
      (hΓ_fl.symm ▸ hΔ (Set.mem_insert _ _))
      (hΘ_fl.symm ▸ hΔ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

private theorem listBlockJoin_le_singleton_of_master
    {C : Formula α} (Xs₁ Ys₁ : List (Context α))
    (hlen₁ : Xs₁.length = Ys₁.length)
    (hX₁ne : ∀ g ∈ Xs₁, g ≠ []) (hY₁ne : ∀ t ∈ Ys₁, t ≠ [])
    (hfr₁ : Xs₁.map Context.frontier = Ys₁.map Context.frontier)
    (hrel₁ : RelPrimeBlocks Xs₁ Ys₁)
    (hXC : ContextLE Xs₁.flatten [C]) (hYC : ContextLE Ys₁.flatten [C])
    (hCtxLt : ∀ m < C.frontier.length, JoinMasterCtxProp α m) :
    ContextLE (listBlockJoin Xs₁ Ys₁ hlen₁ hX₁ne hY₁ne hfr₁) [C] := by
  have hdX : Derivable Xs₁.flatten C := ContextLE.iff_singleton_right.mp hXC
  have hdY : Derivable Ys₁.flatten C := ContextLE.iff_singleton_right.mp hYC
  cases Xs₁ with
  | nil => exact absurd rfl hdX.context_ne_nil
  | cons X₀ Xs_rest =>
    cases Ys₁ with
    | nil => simp at hlen₁
    | cons Y₀ Ys_rest =>
      have hX₀ : X₀ ≠ [] := hX₁ne X₀ List.mem_cons_self
      have hY₀ : Y₀ ≠ [] := hY₁ne Y₀ List.mem_cons_self
      have hfr₀ : Context.frontier X₀ = Context.frontier Y₀ := (List.cons.inj hfr₁).1
      have hfr_rest : Xs_rest.map Context.frontier = Ys_rest.map Context.frontier :=
        (List.cons.inj hfr₁).2
      have hlen_rest : Xs_rest.length = Ys_rest.length := by
        simp only [List.length_cons] at hlen₁; omega
      have hX₀_fr_ne : Context.frontier X₀ ≠ [] := fun h ↦ hX₀ (Context.frontier_eq_nil_iff.mp h)
      rcases List.exists_cons_of_ne_nil hX₀_fr_ne with ⟨p, W₀, hfrX₀⟩
      have hfrY₀ : Context.frontier Y₀ = p :: W₀ := hfr₀.symm.trans hfrX₀
      simp only [List.flatten_cons] at hdX hdY
      rcases (derivable_append_iff_tail_le_maxDecomp_tail hX₀ hfrX₀ Xs_rest.flatten C).mp hdX with
        ⟨hC_max, hGX_le⟩
      rcases (derivable_append_iff_tail_le_maxDecomp_tail hY₀ hfrY₀ Ys_rest.flatten C).mp hdY with
        ⟨_, hGY_le⟩
      let AX₀ : FormulaFrontier (p :: W₀) :=
        ⟨Context.toFormula X₀ hX₀, (Context.frontier_toFormula X₀ hX₀).trans hfrX₀⟩
      let BY₀ : FormulaFrontier (p :: W₀) :=
        ⟨Context.toFormula Y₀ hY₀, (Context.frontier_toFormula Y₀ hY₀).trans hfrY₀⟩
      let G₀ : ContextFrontier W₀ :=
        ⟨AX₀.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons AX₀.2).2⟩
      let T₀ : ContextFrontier W₀ :=
        ⟨BY₀.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons BY₀.2).2⟩
      let Gs₀ := splitAlongCoarsening G₀.ctx (pushoutLeft G₀ T₀)
      let Ts₀ := splitAlongCoarsening T₀.ctx (pushoutRight G₀ T₀)
      have hmapG₀ :
          Gs₀.map Context.frontier = (ofContextFrontier G₀ ⊔ ofContextFrontier T₀).blocks := by
        rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutLeft]
      have hmapT₀ :
          Ts₀.map Context.frontier = (ofContextFrontier G₀ ⊔ ofContextFrontier T₀).blocks := by
        rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutRight]
      have hfrGT₀ : Gs₀.map Context.frontier = Ts₀.map Context.frontier :=
        hmapG₀.trans hmapT₀.symm
      have hlenGT₀ : Gs₀.length = Ts₀.length := by
        have := congrArg List.length hfrGT₀; simpa [List.length_map] using this
      have hG₀_fl : Gs₀.flatten = G₀.ctx := flatten_splitAlongCoarsening G₀.ctx _
      have hT₀_fl : Ts₀.flatten = T₀.ctx := flatten_splitAlongCoarsening T₀.ctx _
      have hrelGT₀ := relPrime_of_pushout_split G₀ T₀ hG₀_fl hT₀_fl hmapG₀ hmapT₀
      have hX'_ne : ∀ g ∈ Gs₀ ++ Xs_rest, g ≠ [] := by
        intro g hg
        rcases List.mem_append.mp hg with hg₀ | hgr
        · exact mem_splitAlongCoarsening_ne_nil G₀.ctx _ g hg₀
        · exact hX₁ne g (List.mem_cons_of_mem _ hgr)
      have hY'_ne : ∀ t ∈ Ts₀ ++ Ys_rest, t ≠ [] := by
        intro t ht
        rcases List.mem_append.mp ht with ht₀ | htr
        · exact mem_splitAlongCoarsening_ne_nil T₀.ctx _ t ht₀
        · exact hY₁ne t (List.mem_cons_of_mem _ htr)
      have hlen' : (Gs₀ ++ Xs_rest).length = (Ts₀ ++ Ys_rest).length := by
        simp [hlenGT₀, hlen_rest]
      have hfr' : (Gs₀ ++ Xs_rest).map Context.frontier =
          (Ts₀ ++ Ys_rest).map Context.frontier := by
        simp [List.map_append, hfrGT₀, hfr_rest]
      have hX'_fl : (Gs₀ ++ Xs_rest).flatten = G₀.ctx ++ Xs_rest.flatten := by
        rw [List.flatten_append, hG₀_fl]
      have hY'_fl : (Ts₀ ++ Ys_rest).flatten = T₀.ctx ++ Ys_rest.flatten := by
        rw [List.flatten_append, hT₀_fl]
      have hm'_lt : (Context.frontier (Gs₀ ++ Xs_rest).flatten).length < C.frontier.length := by
        have hC_fr := hdX.frontier_eq.symm
        rw [Context.frontier_append, hfrX₀, List.cons_append] at hC_fr
        rw [hX'_fl, Context.frontier_append, G₀.frontier_eq, hC_fr, List.length_cons,
          List.length_append]
        omega
      have hrel' : RelPrimeBlocks (Gs₀ ++ Xs_rest) (Ts₀ ++ Ys_rest) := by
        intro k hk hkY m hm_pos hm_lt hpair
        by_cases hk_lt : k < Gs₀.length
        · have hkT_lt : k < Ts₀.length := hlenGT₀ ▸ hk_lt
          have heq1 : (Gs₀ ++ Xs_rest)[k]'hk = Gs₀[k]'hk_lt := List.getElem_append_left hk_lt
          have heq2 : (Ts₀ ++ Ys_rest)[k]'hkY = Ts₀[k]'hkT_lt := List.getElem_append_left hkT_lt
          simp only [heq1, heq2] at hpair hm_lt
          exact hrelGT₀ k hk_lt hkT_lt m hm_pos hm_lt hpair
        · have hk_ge : Gs₀.length ≤ k := Nat.le_of_not_lt hk_lt
          have hkT_ge : Ts₀.length ≤ k := hlenGT₀ ▸ hk_ge
          have hk_r : k - Gs₀.length < Xs_rest.length := by
            rw [List.length_append] at hk; omega
          have hkY_r : k - Ts₀.length < Ys_rest.length := by
            rw [List.length_append] at hkY; omega
          have heq1 : (Gs₀ ++ Xs_rest)[k]'hk = Xs_rest[k - Gs₀.length]'hk_r :=
            List.getElem_append_right hk_ge
          have heq2 : (Ts₀ ++ Ys_rest)[k]'hkY = Ys_rest[k - Ts₀.length]'hkY_r :=
            List.getElem_append_right hkT_ge
          have hidx_eq : k - Ts₀.length = k - Gs₀.length := by rw [hlenGT₀]
          have heq2' : Ys_rest[k - Ts₀.length]'hkY_r =
              Ys_rest[k - Gs₀.length]'(hidx_eq ▸ hkY_r) := by congr 1
          rw [heq2'] at heq2
          simp only [heq1, heq2] at hpair hm_lt
          exact hrel₁ (k - Gs₀.length + 1) (by simp; omega) (by simp [← hlen_rest]; omega)
            m hm_pos hm_lt hpair
      have hJ'_le : ContextLE
          (listBlockJoin (Gs₀ ++ Xs_rest) (Ts₀ ++ Ys_rest) hlen' hX'_ne hY'_ne hfr')
          C.maxDecomp.tail :=
        hCtxLt _ hm'_lt C.maxDecomp.tail (Gs₀ ++ Xs_rest) (Ts₀ ++ Ys_rest)
          hlen' hX'_ne hY'_ne hfr' rfl hrel'
          (hX'_fl.symm ▸ hGX_le) (hY'_fl.symm ▸ hGY_le)
      rw [listBlockJoin_append Gs₀ Xs_rest Ts₀ Ys_rest hlenGT₀ hlen_rest
        hX'_ne hY'_ne hfrGT₀ hfr_rest] at hJ'_le
      have hGT_ctx :
          listBlockJoin Gs₀ Ts₀ hlenGT₀
            (fun g hg ↦ hX'_ne g (List.mem_append_left _ hg))
            (fun t ht ↦ hY'_ne t (List.mem_append_left _ ht)) hfrGT₀ =
          (contextJoin G₀ T₀).ctx := rfl
      rw [hGT_ctx] at hJ'_le
      let M₀ := blockJoin X₀ Y₀ hX₀ hY₀ hfr₀
      have hM₀_eq : M₀ =
          Context.toFormula (Formula.atom p :: (contextJoin G₀ T₀).ctx) (List.cons_ne_nil _ _) := by
        have h1 : M₀ = (formulaJoin AX₀ BY₀).1 :=
          formulaJoin_val_congr hfrX₀
            ⟨Context.toFormula X₀ hX₀, by simp [Context.frontier_toFormula]⟩
            ⟨Context.toFormula Y₀ hY₀, by simp [Context.frontier_toFormula, hfr₀]⟩
            AX₀ BY₀ rfl rfl
        rw [h1, formulaJoin_cons_eq AX₀ BY₀]
      have hM₀_fr : Context.frontier [M₀] = p :: W₀ := by
        rw [Context.frontier_singleton, hM₀_eq, Context.frontier_toFormula,
          Context.frontier_cons, Formula.frontier_atom, (contextJoin G₀ T₀).frontier_eq,
          List.singleton_append]
      have hM₀_max :
          (Context.toFormula [M₀] (List.cons_ne_nil _ _)).maxDecomp.tail =
            (contextJoin G₀ T₀).ctx := by
        rw [Context.toFormula_singleton, hM₀_eq,
          Formula.maxDecomp_toFormula (Context.isIrreducible_atom p _) (List.cons_ne_nil _ _),
          List.tail_cons]
      have hdM : Derivable
          ([M₀] ++ listBlockJoin Xs_rest Ys_rest hlen_rest
            (fun g hg ↦ hX₁ne g (List.mem_cons_of_mem _ hg))
            (fun t ht ↦ hY₁ne t (List.mem_cons_of_mem _ ht)) hfr_rest) C :=
        (derivable_append_iff_tail_le_maxDecomp_tail (List.cons_ne_nil M₀ []) hM₀_fr _ C).mpr
          ⟨hC_max, by rwa [hM₀_max]⟩
      rw [listBlockJoin_cons, ContextLE.iff_singleton_right]
      exact hdM

private theorem join_master_induction (n : ℕ) : JoinMasterProp α n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · intro Ω hΩlen A B
      cases Ω with
      | nil => exact absurd A.2 A.1.frontier_ne_nil
      | cons p Ω_rest =>
        have hrest_lt : Ω_rest.length < n := by
          simp only [List.length_cons] at hΩlen; omega
        let Γ_A : ContextFrontier Ω_rest :=
          ⟨A.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons A.2).2⟩
        let Γ_B : ContextFrontier Ω_rest :=
          ⟨B.1.maxDecomp.tail, (Formula.maxDecomp_eq_atom_cons B.2).2⟩
        let M_rest : ContextFrontier Ω_rest := contextJoin Γ_A Γ_B
        have hM_rest : IsLUB {Γ_A, Γ_B} M_rest :=
          contextJoin_isLUB_of_master Γ_A Γ_B
            (fun {_} hW ↦ (ih _ (Nat.lt_of_le_of_lt hW hrest_lt)).1 rfl)
            (ih Ω_rest.length hrest_lt).2
        let M : ContextFrontier (p :: Ω_rest) :=
          ⟨Formula.atom p :: M_rest.ctx, by simp [M_rest.frontier_eq]⟩
        have hA_max : A.1.maxDecomp = Formula.atom p :: Γ_A.ctx :=
          (Formula.maxDecomp_eq_atom_cons A.2).1
        have hB_max : B.1.maxDecomp = Formula.atom p :: Γ_B.ctx :=
          (Formula.maxDecomp_eq_atom_cons B.2).1
        have hM_lub : IsLUB
            {(⟨A.1.maxDecomp, by simp [A.2]⟩ : ContextFrontier (p :: Ω_rest)),
             ⟨B.1.maxDecomp, by simp [B.2]⟩} M := by
          constructor
          · intro X hX
            rcases hX with hXA | hXB
            · rw [hXA]
              change ContextLE A.1.maxDecomp (Formula.atom p :: M_rest.ctx)
              rw [hA_max]
              exact ContextLE.cons (TamariLE.refl _) (hM_rest.1 (Set.mem_insert _ _))
            · rw [Set.mem_singleton_iff] at hXB
              rw [hXB]
              change ContextLE B.1.maxDecomp (Formula.atom p :: M_rest.ctx)
              rw [hB_max]
              exact ContextLE.cons (TamariLE.refl _)
                (hM_rest.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          · intro Δ hΔ
            have hAΔ : ContextLE A.1.maxDecomp Δ.ctx := hΔ (Set.mem_insert _ _)
            have hBΔ : ContextLE B.1.maxDecomp Δ.ctx :=
              hΔ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
            cases hΔctx : Δ.ctx with
            | nil =>
              have hfr := Δ.frontier_eq
              rw [hΔctx, Context.frontier_nil] at hfr
              exact absurd hfr.symm (List.cons_ne_nil p Ω_rest)
            | cons C Δ₂ =>
              rw [hA_max, hΔctx, ContextLE.atom_cons_iff] at hAΔ
              rw [hB_max, hΔctx, ContextLE.atom_cons_iff] at hBΔ
              let Δ_rest : ContextFrontier Ω_rest :=
                ⟨C.maxDecomp.tail ++ Δ₂, hAΔ.2.frontier_eq.symm.trans Γ_A.frontier_eq⟩
              have hM_le_rest : M_rest ≤ Δ_rest := by
                apply hM_rest.2
                rintro X (rfl | rfl)
                · exact hAΔ.2
                · exact hBΔ.2
              change ContextLE (Formula.atom p :: M_rest.ctx) Δ.ctx
              rw [hΔctx, ContextLE.atom_cons_iff]
              exact ⟨hAΔ.1, hM_le_rest⟩
        rw [formulaJoin_cons_eq A B]
        exact isLUB_toFormula_of_isLUB_maxDecomp (List.cons_ne_nil p Ω_rest) A B M hM_lub
    · intro D Xs Ys hlenXY hXne hYne hfrXY hn hrelXY hXD hYD
      cases D with
      | nil =>
        have hXfl : Xs.flatten = [] := ContextLE.iff_nil_right.mp hXD
        cases Xs with
        | nil =>
          cases Ys with
          | nil => exact ContextLE.nil
          | cons _ _ => simp at hlenXY
        | cons g gs =>
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hXfl
          exact absurd hXfl.1 (hXne g List.mem_cons_self)
      | cons C D' =>
        have hbd := boundaries_of_relPrime_common_upper hlenXY hfrXY hrelXY hXD hYD
        rcases hbd 1 (by simp) with ⟨j, _, hj_len⟩
        simp only [List.take_succ_cons, List.take_zero, Context.frontier_singleton] at hj_len
        have hlen_fr : (Context.frontier (Xs.take j).flatten).length = C.frontier.length :=
          hj_len.symm
        have hX_split := split_blocks_at_frontier_prefix hXD hlen_fr
        have hmap_take_eq : (Xs.take j).map Context.frontier =
            (Ys.take j).map Context.frontier := by
          rw [List.map_take, List.map_take, hfrXY]
        have hmap_drop_eq : (Xs.drop j).map Context.frontier =
            (Ys.drop j).map Context.frontier := by
          rw [List.map_drop, List.map_drop, hfrXY]
        have htake_fr :
            Context.frontier (Xs.take j).flatten = Context.frontier (Ys.take j).flatten :=
          context_flatten_frontier_eq hmap_take_eq
        have hjY_len : (Context.frontier (Ys.take j).flatten).length = C.frontier.length := by
          rw [← htake_fr, hlen_fr]
        have hY_split := split_blocks_at_frontier_prefix hYD hjY_len
        have hlen_take : (Xs.take j).length = (Ys.take j).length := by simp [hlenXY]
        have hlen_drop : (Xs.drop j).length = (Ys.drop j).length := by simp [hlenXY]
        have hsplit_join :
            listBlockJoin Xs Ys hlenXY hXne hYne hfrXY =
              listBlockJoin (Xs.take j) (Ys.take j) hlen_take
                (fun g hg ↦ hXne g (List.mem_of_mem_take hg))
                (fun t ht ↦ hYne t (List.mem_of_mem_take ht)) hmap_take_eq ++
              listBlockJoin (Xs.drop j) (Ys.drop j) hlen_drop
                (fun g hg ↦ hXne g (List.mem_of_mem_drop hg))
                (fun t ht ↦ hYne t (List.mem_of_mem_drop ht)) hmap_drop_eq :=
          (listBlockJoin_congr (List.take_append_drop j Xs) (List.take_append_drop j Ys)
            _ _ _ _ _ _ _ _).symm.trans
            (listBlockJoin_append (Xs.take j) (Xs.drop j) (Ys.take j) (Ys.drop j)
              hlen_take hlen_drop
              (fun g hg ↦ hXne g ((List.take_append_drop j Xs) ▸ hg))
              (fun t ht ↦ hYne t ((List.take_append_drop j Ys) ▸ ht))
              hmap_take_eq hmap_drop_eq)
        have hn_split : C.frontier.length + (Context.frontier (Xs.drop j).flatten).length = n := by
          have h1 : Xs.flatten = (Xs.take j).flatten ++ (Xs.drop j).flatten := by
            rw [← List.flatten_append, List.take_append_drop]
          rw [h1, Context.frontier_append, List.length_append, hlen_fr] at hn
          exact hn
        have hC_pos : 0 < C.frontier.length := List.length_pos_iff.mpr C.frontier_ne_nil
        have hrel_drop : RelPrimeBlocks (Xs.drop j) (Ys.drop j) := by
          intro k hk hkY m hm_pos hm_lt hpair
          have h1 := hrelXY (j + k) (by rw [List.length_drop] at hk; omega)
            (by rw [List.length_drop] at hkY; omega) m hm_pos
          have heq1 : (Xs.drop j)[k]'hk = Xs[j + k]'(by rw [List.length_drop] at hk; omega) :=
            List.getElem_drop
          have heq2 : (Ys.drop j)[k]'hkY = Ys[j + k]'(by rw [List.length_drop] at hkY; omega) :=
            List.getElem_drop
          simp only [heq1, heq2] at hpair
          rw [heq1] at hm_lt
          exact h1 hm_lt hpair
        have hrel_take : RelPrimeBlocks (Xs.take j) (Ys.take j) := by
          intro k hk hkY m hm_pos hm_lt hpair
          have h1 := hrelXY k (by simp at hk; omega) (by simp at hkY; omega) m hm_pos
          have heq1 : (Xs.take j)[k]'hk = Xs[k]'(by simp at hk; omega) := List.getElem_take
          have heq2 : (Ys.take j)[k]'hkY = Ys[k]'(by simp at hkY; omega) := List.getElem_take
          simp only [heq1, heq2] at hpair
          rw [heq1] at hm_lt
          exact h1 hm_lt hpair
        have hJ1_C : ContextLE
            (listBlockJoin (Xs.take j) (Ys.take j) hlen_take
              (fun g hg ↦ hXne g (List.mem_of_mem_take hg))
              (fun t ht ↦ hYne t (List.mem_of_mem_take ht)) hmap_take_eq) [C] :=
          listBlockJoin_le_singleton_of_master (Xs.take j) (Ys.take j) hlen_take
            (fun g hg ↦ hXne g (List.mem_of_mem_take hg))
            (fun t ht ↦ hYne t (List.mem_of_mem_take ht)) hmap_take_eq
            hrel_take hX_split.2.1 hY_split.2.1
            (fun m hm ↦ (ih m (by omega)).2)
        have hJ2_D' : ContextLE
            (listBlockJoin (Xs.drop j) (Ys.drop j) hlen_drop
              (fun g hg ↦ hXne g (List.mem_of_mem_drop hg))
              (fun t ht ↦ hYne t (List.mem_of_mem_drop ht)) hmap_drop_eq) D' :=
          (ih (Context.frontier (Xs.drop j).flatten).length (by omega)).2 D'
            (Xs.drop j) (Ys.drop j) hlen_drop
            (fun g hg ↦ hXne g (List.mem_of_mem_drop hg))
            (fun t ht ↦ hYne t (List.mem_of_mem_drop ht)) hmap_drop_eq
            rfl hrel_drop hX_split.2.2 hY_split.2.2
        rw [hsplit_join]
        exact ContextLE.append hJ1_C hJ2_D'

/-! ### Bounded lattices on `FormulaFrontier Ω` and `TamariTree n`, and context join laws -/

/-- Least-upper-bound property of `formulaJoin`: `formulaJoin A B` is the join of `A` and `B`
in `FormulaFrontier Ω`. -/
theorem formulaJoin_isLUB {Ω : List α} (A B : FormulaFrontier Ω) :
    IsLUB {A, B} (formulaJoin A B) :=
  (join_master_induction (α := α) Ω.length).1 rfl A B

/-- `SemilatticeSup` instance on `FormulaFrontier Ω` with `sup := formulaJoin`. -/
noncomputable instance instSemilatticeSupFormulaFrontier (Ω : List α) :
    SemilatticeSup (FormulaFrontier Ω) where
  __ := instPartialOrderFormulaFrontier Ω
  sup := formulaJoin
  le_sup_left A B := (formulaJoin_isLUB A B).1 (Set.mem_insert _ _)
  le_sup_right A B := (formulaJoin_isLUB A B).1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  sup_le A B _ hAC hBC := (formulaJoin_isLUB A B).2 (by
    rintro X (rfl | rfl)
    · exact hAC
    · exact hBC)

/-- Binary meet on `FormulaFrontier Ω`, defined on the finite join-semilattice `Y_Ω` as the join
of all common lower bounds (`Finset.sup'`). -/
noncomputable def formulaMeet {Ω : List α} (A B : FormulaFrontier Ω) : FormulaFrontier Ω :=
  match Ω, A, B with
  | [], A, _ => absurd A.2 A.1.frontier_ne_nil
  | p :: rest, A, B => by
    classical
    let hΩ : p :: rest ≠ [] := List.cons_ne_nil p rest
    exact (Finset.univ.filter fun X : FormulaFrontier (p :: rest) ↦ X ≤ A ∧ X ≤ B).sup'
      ⟨botFormulaFrontier hΩ, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, botFormulaFrontier_le hΩ A, botFormulaFrontier_le hΩ B⟩⟩ id

/-- `Lattice` instance on `FormulaFrontier Ω` for every frontier `Ω`. -/
noncomputable instance instLatticeFormulaFrontier (Ω : List α) :
    Lattice (FormulaFrontier Ω) where
  __ := instSemilatticeSupFormulaFrontier Ω
  inf := formulaMeet
  inf_le_left A B := by
    cases Ω with
    | nil => exact absurd A.2 A.1.frontier_ne_nil
    | cons p rest =>
      classical
      dsimp only [formulaMeet]
      exact Finset.sup'_le _ _ fun X hX ↦ (Finset.mem_filter.mp hX).2.1
  inf_le_right A B := by
    cases Ω with
    | nil => exact absurd A.2 A.1.frontier_ne_nil
    | cons p rest =>
      classical
      dsimp only [formulaMeet]
      exact Finset.sup'_le _ _ fun X hX ↦ (Finset.mem_filter.mp hX).2.2
  le_inf A B C hAB hAC := by
    cases Ω with
    | nil => exact absurd A.2 A.1.frontier_ne_nil
    | cons p rest =>
      classical
      dsimp only [formulaMeet]
      exact Finset.le_sup' (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hAB, hAC⟩)

/-- Top element of `FormulaFrontier Ω` for non-empty `Ω`, defined as the join of all elements in
the finite join-semilattice `FormulaFrontier Ω`. -/
noncomputable def topFormulaFrontier {Ω : List α} (hΩ : Ω ≠ []) : FormulaFrontier Ω :=
  Finset.univ.sup' ⟨botFormulaFrontier hΩ, Finset.mem_univ _⟩ id

theorem le_topFormulaFrontier {Ω : List α} (hΩ : Ω ≠ []) (A : FormulaFrontier Ω) :
    A ≤ topFormulaFrontier hΩ :=
  Finset.le_sup' (f := id) (Finset.mem_univ A)

/-- `BoundedOrder` instance on `FormulaFrontier Ω` for non-empty `Ω`. -/
noncomputable instance instBoundedOrderFormulaFrontier (Ω : List α) [NeZero Ω.length] :
    BoundedOrder (FormulaFrontier Ω) where
  top := topFormulaFrontier
    (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (NeZero.ne Ω.length)))
  bot := botFormulaFrontier
    (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero (NeZero.ne Ω.length)))
  le_top := le_topFormulaFrontier _
  bot_le := botFormulaFrontier_le _

/-- `Lattice` instance on `TamariTree n`, transferred along the order isomorphism with
`FormulaFrontier (List.replicate (n + 1) ())`. -/
noncomputable instance instLatticeTamariTree (n : ℕ) : Lattice (TamariTree n) :=
  let e := (formulaFrontierOrderIsoTamariTree (List.replicate (n + 1) ()) (by simp)).symm
  { __ := instPartialOrderTamariTree n
    sup := fun A B ↦ e.symm (e A ⊔ e B)
    inf := fun A B ↦ e.symm (e A ⊓ e B)
    le_sup_left := fun A B ↦ by rw [← e.map_rel_iff]; simp
    le_sup_right := fun A B ↦ by rw [← e.map_rel_iff]; simp
    sup_le := fun A B C hAC hBC ↦ by
      rw [← e.map_rel_iff]; simpa using sup_le (e.monotone hAC) (e.monotone hBC)
    inf_le_left := fun A B ↦ by rw [← e.map_rel_iff]; simp
    inf_le_right := fun A B ↦ by rw [← e.map_rel_iff]; simp
    le_inf := fun A B C hCA hCB ↦ by
      rw [← e.map_rel_iff]; simpa using le_inf (e.monotone hCA) (e.monotone hCB) }

/-- `BoundedOrder` instance on `TamariTree n`, transferred from
`FormulaFrontier (List.replicate (n + 1) ())`. -/
noncomputable instance instBoundedOrderTamariTree (n : ℕ) : BoundedOrder (TamariTree n) :=
  have : NeZero (List.replicate (n + 1) ()).length := ⟨by simp⟩
  let e := (formulaFrontierOrderIsoTamariTree (List.replicate (n + 1) ()) (by simp)).symm
  { top := e.symm ⊤
    bot := e.symm ⊥
    le_top := fun A ↦ by rw [← e.map_rel_iff]; simp
    bot_le := fun A ↦ by rw [← e.map_rel_iff]; simp }

/-- Least-upper-bound property of `contextJoin`: `contextJoin Γ Θ` is the join of `Γ` and `Θ`
in `ContextFrontier Ω`. -/
theorem contextJoin_isLUB {Ω : List α} (Γ Θ : ContextFrontier Ω) :
    IsLUB {Γ, Θ} (contextJoin Γ Θ) :=
  contextJoin_isLUB_of_master Γ Θ (fun {_} _ X Y ↦ formulaJoin_isLUB X Y)
    (join_master_induction (α := α) Ω.length).2

/-- Uniqueness of pushout splittings: for any coarsenings `(bΓ, bΘ)` satisfying
`bΓ ∘ α_Γ = bΘ ∘ α_Θ = α_Γ ⊔ α_Θ`, the resulting subcontext splittings agree with the canonical
pushout splittings used in `contextJoin Γ Θ`. -/
theorem contextJoin_eq_of_pushout {Ω : List α} (Γ Θ : ContextFrontier Ω)
    (bΓ : ListComp (ListComp.ofContext Γ.ctx).blocks)
    (bΘ : ListComp (ListComp.ofContext Θ.ctx).blocks)
    (hbΓ : ListComp.comp (ofContextFrontier Γ) bΓ = ofContextFrontier Γ ⊔ ofContextFrontier Θ)
    (hbΘ : ListComp.comp (ofContextFrontier Θ) bΘ = ofContextFrontier Γ ⊔ ofContextFrontier Θ) :
    (splitAlongCoarsening Γ.ctx bΓ) = splitAlongCoarsening Γ.ctx (pushoutLeft Γ Θ) ∧
    (splitAlongCoarsening Θ.ctx bΘ) = splitAlongCoarsening Θ.ctx (pushoutRight Γ Θ) := by
  have hb1 : bΓ = pushoutLeft Γ Θ :=
    ListComp.comp_inj_right (a := ofContextFrontier Γ) (hbΓ.trans (comp_pushoutLeft Γ Θ).symm)
  have hb2 : bΘ = pushoutRight Γ Θ :=
    ListComp.comp_inj_right (a := ofContextFrontier Θ) (hbΘ.trans (comp_pushoutRight Γ Θ).symm)
  rw [hb1, hb2]
  exact ⟨rfl, rfl⟩

/-- `φ` preserves binary joins: `φ[contextJoin Γ Θ] = φ[Γ] ⊔ φ[Θ]` for non-empty `Ω`. -/
theorem toFormula_contextJoin_eq {Ω : List α} (hΩ : Ω ≠ []) (Γ Θ : ContextFrontier Ω) :
    (⟨Context.toFormula (contextJoin Γ Θ).ctx (fun hnil ↦
        hΩ (by
          have h := (contextJoin Γ Θ).frontier_eq
          rw [hnil, Context.frontier_nil] at h; exact h.symm)),
      by rw [Context.frontier_toFormula, (contextJoin Γ Θ).frontier_eq]⟩ : FormulaFrontier Ω) =
    ⟨Context.toFormula Γ.ctx (fun hnil ↦
        hΩ (by have h := Γ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)),
      by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩ ⊔
    ⟨Context.toFormula Θ.ctx (fun hnil ↦
        hΩ (by have h := Θ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)),
      by rw [Context.frontier_toFormula, Θ.frontier_eq]⟩ := by
  have hJ_ne : (contextJoin Γ Θ).ctx ≠ [] := fun hnil ↦
    hΩ (by
      have h := (contextJoin Γ Θ).frontier_eq
      rw [hnil, Context.frontier_nil] at h; exact h.symm)
  have hΓ_ne : Γ.ctx ≠ [] := fun hnil ↦
    hΩ (by have h := Γ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)
  have hΘ_ne : Θ.ctx ≠ [] := fun hnil ↦
    hΩ (by have h := Θ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)
  have hlub := contextJoin_isLUB Γ Θ
  apply le_antisymm
  · let A : FormulaFrontier Ω :=
      ⟨Context.toFormula Γ.ctx hΓ_ne, by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩
    let B : FormulaFrontier Ω :=
      ⟨Context.toFormula Θ.ctx hΘ_ne, by rw [Context.frontier_toFormula, Θ.frontier_eq]⟩
    let M : FormulaFrontier Ω := A ⊔ B
    have hΓM : Γ ≤ ⟨[M.1], by simp [M.2]⟩ := by
      change ContextLE Γ.ctx [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΓ_ne]
      exact (le_sup_left : A ≤ M)
    have hΘM : Θ ≤ ⟨[M.1], by simp [M.2]⟩ := by
      change ContextLE Θ.ctx [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΘ_ne]
      exact (le_sup_right : B ≤ M)
    have hJM : contextJoin Γ Θ ≤ ⟨[M.1], by simp [M.2]⟩ := by
      apply hlub.2
      rintro X (rfl | rfl)
      · exact hΓM
      · exact hΘM
    change TamariLE (Context.toFormula (contextJoin Γ Θ).ctx hJ_ne) M.1
    rw [← derivable_iff_toFormula_le hJ_ne, ← ContextLE.iff_singleton_right]
    exact hJM
  · apply sup_le
    · exact toFormulaNC_mono (Γ := ⟨Γ.ctx, hΓ_ne⟩) (Θ := ⟨(contextJoin Γ Θ).ctx, hJ_ne⟩)
        (hlub.1 (Set.mem_insert _ _))
    · exact toFormulaNC_mono (Γ := ⟨Θ.ctx, hΘ_ne⟩) (Θ := ⟨(contextJoin Γ Θ).ctx, hJ_ne⟩)
        (hlub.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- `SemilatticeSup` instance on `ContextFrontier Ω` with `sup := contextJoin`. -/
noncomputable instance instSemilatticeSupContextFrontier (Ω : List α) :
    SemilatticeSup (ContextFrontier Ω) where
  __ := instPartialOrderContextFrontier Ω
  sup := contextJoin
  le_sup_left Γ Θ := (contextJoin_isLUB Γ Θ).1 (Set.mem_insert _ _)
  le_sup_right Γ Θ := (contextJoin_isLUB Γ Θ).1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  sup_le Γ Θ _ hΓ hΘ := (contextJoin_isLUB Γ Θ).2 (by
    rintro X (rfl | rfl)
    · exact hΓ
    · exact hΘ)

/-- Cons join law: for formulas `A, B` with `∂A = ∂B = Ω₁` and contexts `Γ, Θ` with
`∂Γ = ∂Θ = Ω₂`, `(A, Γ) ⊔ (B, Θ) = (A ⊔ B, Γ ⊔ Θ)` in `ContextFrontier (Ω₁ ++ Ω₂)`. -/
theorem isLUB_cons_of_isLUB {Ω₁ Ω₂ : List α}
    (A B : FormulaFrontier Ω₁) (Γ Θ : ContextFrontier Ω₂) :
    IsLUB {(⟨A.1 :: Γ.ctx, by simp [A.2, Γ.frontier_eq]⟩ : ContextFrontier (Ω₁ ++ Ω₂)),
           ⟨B.1 :: Θ.ctx, by simp [B.2, Θ.frontier_eq]⟩}
      ⟨(A ⊔ B).1 :: (Γ ⊔ Θ).ctx, by simp [(A ⊔ B).2, (Γ ⊔ Θ).frontier_eq]⟩ := by
  let AG : ContextFrontier (Ω₁ ++ Ω₂) := ⟨A.1 :: Γ.ctx, by simp [A.2, Γ.frontier_eq]⟩
  let BT : ContextFrontier (Ω₁ ++ Ω₂) := ⟨B.1 :: Θ.ctx, by simp [B.2, Θ.frontier_eq]⟩
  let J : ContextFrontier (Ω₁ ++ Ω₂) :=
    ⟨(A ⊔ B).1 :: (Γ ⊔ Θ).ctx, by simp [(A ⊔ B).2, (Γ ⊔ Θ).frontier_eq]⟩
  constructor
  · intro X hX
    rcases hX with hX1 | hX2
    · rw [hX1]
      exact ContextLE.cons (le_sup_left : A ≤ A ⊔ B) (le_sup_left : Γ ≤ Γ ⊔ Θ)
    · rw [Set.mem_singleton_iff] at hX2
      rw [hX2]
      exact ContextLE.cons (le_sup_right : B ≤ A ⊔ B) (le_sup_right : Θ ≤ Γ ⊔ Θ)
  · intro Δ hΔ
    have hAG : AG ≤ Δ := hΔ (Set.mem_insert _ _)
    have hBT : BT ≤ Δ := hΔ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let Γs := splitAlongCoarsening Γ.ctx (pushoutLeft Γ Θ)
    let Θs := splitAlongCoarsening Θ.ctx (pushoutRight Γ Θ)
    have hmapΓ : Γs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks := by
      rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutLeft]
    have hmapΘ : Θs.map Context.frontier = (ofContextFrontier Γ ⊔ ofContextFrontier Θ).blocks := by
      rw [map_frontier_splitAlongCoarsening_of_comp, comp_pushoutRight]
    have hfr_tail : Γs.map Context.frontier = Θs.map Context.frontier := hmapΓ.trans hmapΘ.symm
    have hlen_tail : Γs.length = Θs.length := by
      have := congrArg List.length hfr_tail; simpa [List.length_map] using this
    have hΓ_fl : Γs.flatten = Γ.ctx := flatten_splitAlongCoarsening Γ.ctx _
    have hΘ_fl : Θs.flatten = Θ.ctx := flatten_splitAlongCoarsening Θ.ctx _
    have hΓne : ∀ g ∈ Γs, g ≠ [] := mem_splitAlongCoarsening_ne_nil Γ.ctx _
    have hΘne : ∀ t ∈ Θs, t ≠ [] := mem_splitAlongCoarsening_ne_nil Θ.ctx _
    have hrel_tail := relPrime_of_pushout_split Γ Θ hΓ_fl hΘ_fl hmapΓ hmapΘ
    let Xs : List (Context α) := [A.1] :: Γs
    let Ys : List (Context α) := [B.1] :: Θs
    have hlenXY : Xs.length = Ys.length := by simp [Xs, Ys, hlen_tail]
    have hXne : ∀ g ∈ Xs, g ≠ [] := by
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.cons_ne_nil _ _
      · exact hΓne g hg'
    have hYne : ∀ t ∈ Ys, t ≠ [] := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact List.cons_ne_nil _ _
      · exact hΘne t ht'
    have hfrXY : Xs.map Context.frontier = Ys.map Context.frontier := by
      simp [Xs, Ys, A.2, B.2, hfr_tail]
    have hrelXY : RelPrimeBlocks Xs Ys := by
      intro k hk hkY m hm_pos hm_lt hpair
      cases k with
      | zero =>
        rcases hpair.1 with ⟨p, hp, hpm⟩
        simp only [Xs, List.getElem_cons_zero, List.length_singleton,
          Context.frontier_singleton] at hp hm_lt hpm
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with rfl | rfl
        · simp at hpm; omega
        · simp only [List.take_one, List.head?_cons, Option.toList_some,
            Context.frontier_singleton] at hpm
          omega
      | succ k' =>
        have hk' : k' < Γs.length := by simp [Xs] at hk; omega
        have hkY' : k' < Θs.length := by simp [Ys] at hkY; omega
        exact hrel_tail k' hk' hkY' m hm_pos hm_lt hpair
    have hXfl_eq : Xs.flatten = AG.ctx := by simp [Xs, AG, hΓ_fl]
    have hYfl_eq : Ys.flatten = BT.ctx := by simp [Ys, BT, hΘ_fl]
    have hle := (join_master_induction (α := α) (Context.frontier Xs.flatten).length).2
      Δ.ctx Xs Ys hlenXY hXne hYne hfrXY rfl hrelXY
      (hXfl_eq.symm ▸ (hAG : ContextLE AG.ctx Δ.ctx))
      (hYfl_eq.symm ▸ (hBT : ContextLE BT.ctx Δ.ctx))
    have hJ_eq : listBlockJoin Xs Ys hlenXY hXne hYne hfrXY = J.ctx := by
      have hhead : blockJoin [A.1] [B.1] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (by simp [A.2, B.2]) = (A ⊔ B).1 :=
        formulaJoin_val_congr (by simp [A.2]) _ _ A B rfl rfl
      change blockJoin [A.1] [B.1] _ _ _ :: listBlockJoin Γs Θs hlen_tail hΓne hΘne hfr_tail =
        (A ⊔ B).1 :: listBlockJoin Γs Θs hlen_tail hΓne hΘne hfr_tail
      rw [hhead]
    change ContextLE J.ctx Δ.ctx
    rwa [← hJ_eq]

/-- Lattice `⊔` form of the cons join law: `(A, Γ) ⊔ (B, Θ) = (A ⊔ B, Γ ⊔ Θ)`. -/
theorem cons_sup_cons {Ω₁ Ω₂ : List α}
    (A B : FormulaFrontier Ω₁) (Γ Θ : ContextFrontier Ω₂) :
    ((⟨A.1 :: Γ.ctx, by simp [A.2, Γ.frontier_eq]⟩ : ContextFrontier (Ω₁ ++ Ω₂)) ⊔
     ⟨B.1 :: Θ.ctx, by simp [B.2, Θ.frontier_eq]⟩) =
      ⟨(A ⊔ B).1 :: (Γ ⊔ Θ).ctx, by simp [(A ⊔ B).2, (Γ ⊔ Θ).frontier_eq]⟩ :=
  (isLUB_cons_of_isLUB A B Γ Θ).unique isLUB_pair |>.symm

/-- Relative-primality join law: if `Γ` and `Θ` in `ContextFrontier Ω` (with non-empty `Ω`) are
relatively prime (`α_Γ ⊔ α_Θ = oneBlock hΩ`), then `Γ ⊔ Θ = [φ[Γ] ⊔ φ[Θ]]`. -/
theorem isLUB_relPrime_of_isLUB {Ω : List α} (hΩ : Ω ≠ [])
    (Γ Θ : ContextFrontier Ω)
    (hrel : ofContextFrontier Γ ⊔ ofContextFrontier Θ = ListComp.oneBlock hΩ) :
    let hΓ_ne : Γ.ctx ≠ [] := fun h ↦
      hΩ (by have hf := Γ.frontier_eq; rw [h, Context.frontier_nil] at hf; exact hf.symm)
    let hΘ_ne : Θ.ctx ≠ [] := fun h ↦
      hΩ (by have hf := Θ.frontier_eq; rw [h, Context.frontier_nil] at hf; exact hf.symm)
    let M : FormulaFrontier Ω :=
      ⟨Context.toFormula Γ.ctx hΓ_ne, by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩ ⊔
      ⟨Context.toFormula Θ.ctx hΘ_ne, by rw [Context.frontier_toFormula, Θ.frontier_eq]⟩
    IsLUB {Γ, Θ} (⟨[M.1], by simp [M.2]⟩ : ContextFrontier Ω) := by
  intro hΓ_ne hΘ_ne M
  let A : FormulaFrontier Ω :=
    ⟨Context.toFormula Γ.ctx hΓ_ne, by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩
  let B : FormulaFrontier Ω :=
    ⟨Context.toFormula Θ.ctx hΘ_ne, by rw [Context.frontier_toFormula, Θ.frontier_eq]⟩
  constructor
  · intro X hX
    rcases hX with hXΓ | hXΘ
    · rw [hXΓ]
      change ContextLE Γ.ctx [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΓ_ne]
      exact (le_sup_left : A ≤ M)
    · rw [Set.mem_singleton_iff] at hXΘ
      rw [hXΘ]
      change ContextLE Θ.ctx [M.1]
      rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hΘ_ne]
      exact (le_sup_right : B ≤ M)
  · intro Δ hΔ
    have hΓΔ : Γ ≤ Δ := hΔ (Set.mem_insert _ _)
    have hΘΔ : Θ ≤ Δ := hΔ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hone_le : ListComp.oneBlock hΩ ≤ ofContextFrontier Δ := by
      rw [← hrel]
      exact sup_le (ofContextFrontier_mono hΓΔ) (ofContextFrontier_mono hΘΔ)
    rcases hone_le with ⟨b, hb⟩
    have hlen_Δ : Δ.ctx.length = 1 := by
      have hbl : (ofContextFrontier Δ).blocks = b.blocks.map List.flatten :=
        congrArg ListComp.blocks hb.symm
      have h1 : b.blocks.flatten = [Ω] := b.flatten_blocks
      have hb_len : b.blocks.length = 1 := by
        cases hbb : b.blocks with
        | nil => rw [hbb] at h1; simp at h1
        | cons x xs =>
          have hx_ne : x ≠ [] := b.blocks_ne_nil x (by rw [hbb]; exact List.mem_cons_self)
          rw [hbb, List.flatten_cons] at h1
          cases xs with
          | nil => rfl
          | cons y ys =>
            have hy_ne : y ≠ [] :=
              b.blocks_ne_nil y (by rw [hbb]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            have hlen := congrArg List.length h1
            simp only [List.length_append, List.flatten_cons, List.length_singleton] at hlen
            have hx_pos : 0 < x.length := List.length_pos_iff.mpr hx_ne
            have hy_pos : 0 < y.length := List.length_pos_iff.mpr hy_ne
            omega
      have hlen_m := congrArg List.length hbl
      simp only [ofContextFrontier, List.length_map, hb_len] at hlen_m
      exact hlen_m
    rcases List.length_eq_one_iff.mp hlen_Δ with ⟨C, hΔeq⟩
    have hCfr : C.frontier = Ω := by
      have h := Δ.frontier_eq
      rwa [hΔeq, Context.frontier_singleton] at h
    have hΓC : A ≤ ⟨C, hCfr⟩ := by
      change TamariLE (Context.toFormula Γ.ctx hΓ_ne) C
      rw [← derivable_iff_toFormula_le hΓ_ne, ← ContextLE.iff_singleton_right, ← hΔeq]
      exact hΓΔ
    have hΘC : B ≤ ⟨C, hCfr⟩ := by
      change TamariLE (Context.toFormula Θ.ctx hΘ_ne) C
      rw [← derivable_iff_toFormula_le hΘ_ne, ← ContextLE.iff_singleton_right, ← hΔeq]
      exact hΘΔ
    change ContextLE [M.1] Δ.ctx
    rw [hΔeq, ContextLE.iff_singleton_right, derivable_singleton_iff_tamariLE]
    exact sup_le hΓC hΘC

/-- Lattice `⊔` form of the relative-primality join law: if `Γ` and `Θ` are relatively prime
in `ContextFrontier Ω` (`Ω ≠ []`), then `Γ ⊔ Θ = [φ[Γ] ⊔ φ[Θ]]`. -/
theorem sup_eq_singleton_of_relPrime {Ω : List α} (hΩ : Ω ≠ [])
    (Γ Θ : ContextFrontier Ω)
    (hrel : ofContextFrontier Γ ⊔ ofContextFrontier Θ = ListComp.oneBlock hΩ) :
    let hΓ_ne : Γ.ctx ≠ [] := fun h ↦
      hΩ (by have hf := Γ.frontier_eq; rw [h, Context.frontier_nil] at hf; exact hf.symm)
    let hΘ_ne : Θ.ctx ≠ [] := fun h ↦
      hΩ (by have hf := Θ.frontier_eq; rw [h, Context.frontier_nil] at hf; exact hf.symm)
    let M : FormulaFrontier Ω :=
      ⟨Context.toFormula Γ.ctx hΓ_ne, by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩ ⊔
      ⟨Context.toFormula Θ.ctx hΘ_ne, by rw [Context.frontier_toFormula, Θ.frontier_eq]⟩
    Γ ⊔ Θ = ⟨[M.1], by simp [M.2]⟩ :=
  (isLUB_relPrime_of_isLUB hΩ Γ Θ hrel).unique isLUB_pair |>.symm

end RecursiveJoin

end Papers.arxiv_1803_10080
