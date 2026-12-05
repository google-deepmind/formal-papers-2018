module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golibjon Botirov, Benedikt Jahnel, "Phase
   transitions for a model with uncountable spin space on the Cayley tree: the general case",
   arXiv:1803.02867v1, https://arxiv.org/abs/1803.02867v1. Original paper copyright (c) 2018 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1803_02867.BoundaryLawExtension

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Tree-Translation Invariance of Boundary-Law Splitting Gibbs Measures on $\Gamma^k$

Tree-automorphism invariance of the boundary-law projective limit measure
`splittingGibbsMeasureOfBoundaryLaw` for Golibjon Botirov and Benedikt Jahnel,
*Phase transitions for a model with uncountable spin space on the Cayley tree: the general case*
(`arXiv:1803.02867v1`). Proofs use only standard Lean axioms.

## Main declarations (`Papers.arxiv_1803_02867.*`)

- `isTreeTranslationInvariant_splittingGibbsMeasureOfBoundaryLaw`: $\mu_\varphi$ is invariant
  under every graph automorphism $\tau : \Gamma^k \simeq_g \Gamma^k$ whenever $0 \le \theta < 1$
  and $\varphi \in C^+[0,1]$ is a positive fixed point of $H_k$.

## Source correspondence

In `main.tex` (`arXiv:1803.02867v1`):
- Eq. (2.2), Eq. (2.3), Theorem 3.1:
  `isTreeTranslationInvariant_splittingGibbsMeasureOfBoundaryLaw`.
-/

public section

open MeasureTheory Set Filter SimpleGraph
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_1803_02867

section TreeInvariance

private def IsConnectedFinset (k : ℕ) (T : Finset (CayleyVertex k)) : Prop :=
  T.Nonempty ∧ ∀ x ∈ T, ∀ y ∈ T, ∃ p : (cayleyTree k).Walk x y, ∀ z ∈ p.support, z ∈ T

private lemma walk_eq_cons_of_ne {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (q : G.Walk a b) :
    ∃ (x₀ : V) (hadj : G.Adj a x₀) (rest : G.Walk x₀ b),
      q = SimpleGraph.Walk.cons hadj rest := by
  cases q with
  | nil => exact absurd rfl hab
  | cons hadj rest => exact ⟨_, hadj, rest, rfl⟩

private lemma notMem_path_of_unique_neighbor {k : ℕ} {S : Finset (CayleyVertex k)}
    {y x₀ : CayleyVertex k} (huniq : ∀ z ∈ S, z ≠ y → (cayleyTree k).Adj y z → z = x₀) :
    ∀ {u v : CayleyVertex k} (p : (cayleyTree k).Walk u v),
      p.IsPath → u ≠ y → v ≠ y → (∀ z ∈ p.support, z ∈ S) → y ∉ p.support
  | _, _, Walk.nil, _, hu, _, _ => by simp [hu.symm]
  | u, b, Walk.cons (v := w) hadj q, hp, hu, hv, hpS => by
    rw [Walk.support_cons, List.mem_cons]
    rintro (rfl | hyq)
    · exact hu rfl
    · have hq_path : q.IsPath := ((Walk.cons_isPath_iff hadj q).mp hp).1
      have hqS : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ hpS z (List.mem_cons_of_mem u hz)
      by_cases hwy : w = y
      · subst hwy
        obtain ⟨z₂, hadj₂, q₂, rfl⟩ := walk_eq_cons_of_ne hv.symm q
        have hu_eq : u = x₀ := huniq u (hpS u List.mem_cons_self) hu hadj.symm
        have hz₂_eq : z₂ = x₀ :=
          huniq z₂ (hqS z₂ (List.mem_cons_of_mem w q₂.start_mem_support)) hadj₂.ne.symm hadj₂
        have hnd := ((Walk.cons_isPath_iff hadj _).mp hp).2
        rw [Walk.support_cons, List.mem_cons] at hnd
        exact hnd (Or.inr (hu_eq ▸ hz₂_eq ▸ q₂.start_mem_support))
      · exact notMem_path_of_unique_neighbor huniq q hq_path hwy hv hqS hyq

private lemma isConnectedFinset_diskFinset (k m : ℕ) : IsConnectedFinset k (diskFinset k m) := by
  refine ⟨⟨rootVertex k, by simp⟩, fun x hx y hy ↦ ?_⟩
  rw [mem_diskFinset_iff] at hx hy
  obtain ⟨px, hpx⟩ := (isTree_cayleyTree k).connected.exists_walk_length_eq_dist (rootVertex k) x
  obtain ⟨py, hpy⟩ := (isTree_cayleyTree k).connected.exists_walk_length_eq_dist (rootVertex k) y
  have hsupp_le :
      ∀ {u : CayleyVertex k} (p : (cayleyTree k).Walk (rootVertex k) u) {z : CayleyVertex k},
        z ∈ p.support → (cayleyTree k).dist (rootVertex k) z ≤ p.length :=
    fun {u} p {z} hz ↦
      (SimpleGraph.dist_le (p.takeUntil z hz)).trans (p.length_takeUntil_le_length hz)
  refine ⟨px.reverse.append py, fun z hz ↦ ?_⟩
  rw [mem_diskFinset_iff]
  rcases List.mem_append.mp (Walk.support_append px.reverse py ▸ hz) with hzx | hzy
  · rw [Walk.support_reverse, List.mem_reverse] at hzx
    exact (hsupp_le px hzx).trans (by omega)
  · exact (hsupp_le py (List.mem_of_mem_tail hzy)).trans (by omega)

private lemma exists_leaf_of_ssubset_connected {k : ℕ} [DecidableEq (CayleyVertex k)]
    {T S : Finset (CayleyVertex k)} (hT : IsConnectedFinset k T) (hS : IsConnectedFinset k S)
    (hTS : T ⊆ S) (hne : T ≠ S) :
    ∃ y ∈ S \ T, ∃ x₀ ∈ S.erase y, (cayleyTree k).Adj y x₀ ∧
      (∀ z ∈ S.erase y, (cayleyTree k).Adj y z → z = x₀) ∧ IsConnectedFinset k (S.erase y) := by
  obtain ⟨r, hrT⟩ := hT.1
  have hsdiff_ne : (S \ T).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦
    hne (Finset.Subset.antisymm hTS hsub)
  obtain ⟨y, hy_sdiff, hy_max⟩ :=
    Finset.exists_max_image (S \ T) (fun z ↦ (cayleyTree k).dist r z) hsdiff_ne
  obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy_sdiff
  have hyr : r ≠ y := fun h ↦ hyT (h ▸ hrT)
  obtain ⟨q, hqS⟩ := hS.2 r (hTS hrT) y hyS
  let pWalk := q.bypass
  have hp_path : pWalk.IsPath := q.bypass_isPath
  have hp_supp : ∀ z ∈ pWalk.support, z ∈ S :=
    fun z hz ↦ hqS z (q.support_bypass_subset_support hz)
  have hp_len : pWalk.length = (cayleyTree k).dist r y := by
    obtain ⟨w_min, hw_len⟩ := (isTree_cayleyTree k).connected.exists_walk_length_eq_dist r y
    have heq := ((isTree_cayleyTree k).isAcyclic.subsingleton_path r y).elim
      ⟨pWalk, hp_path⟩ ⟨w_min, w_min.isPath_of_length_eq_dist hw_len⟩
    exact (congrArg Walk.length (Subtype.ext_iff.mp heq)).trans hw_len
  obtain ⟨x₀, hadj_yx₀, rest, hrev⟩ := walk_eq_cons_of_ne hyr.symm pWalk.reverse
  have hrev_path : (Walk.cons hadj_yx₀ rest).IsPath := hrev ▸ hp_path.reverse
  have hx₀_mem_rev : x₀ ∈ pWalk.reverse.support := by
    rw [hrev]; exact List.mem_cons_of_mem _ rest.start_mem_support
  have hx₀_S : x₀ ∈ S :=
    hp_supp x₀ (List.mem_reverse.mp (Walk.support_reverse pWalk ▸ hx₀_mem_rev))
  have hx₀_ne_y : x₀ ≠ y := by
    have hnodup := hrev_path.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnodup
    exact fun h ↦ hnodup.1 (h ▸ rest.start_mem_support)
  have hx₀_erase : x₀ ∈ S.erase y := Finset.mem_erase.mpr ⟨hx₀_ne_y, hx₀_S⟩
  have huniq : ∀ z ∈ S.erase y, (cayleyTree k).Adj y z → z = x₀ := by
    intro z hz hadj_yz
    by_contra hzx₀
    rcases (isTree_cayleyTree k).dist_eq_dist_add_one_of_adj r hadj_yz with hdown | hup
    · obtain ⟨w_z, hwz_len⟩ := (isTree_cayleyTree k).connected.exists_walk_length_eq_dist r z
      let w_y := w_z.append (Walk.cons hadj_yz.symm Walk.nil)
      have hwy_len : w_y.length = (cayleyTree k).dist r y := by
        simp [w_y, Walk.length_append, hwz_len, hdown]
      have heq := ((isTree_cayleyTree k).isAcyclic.subsingleton_path r y).elim
        ⟨w_y, w_y.isPath_of_length_eq_dist hwy_len⟩ ⟨pWalk, hp_path⟩
      have hrev_eq := congrArg Walk.reverse (Subtype.ext_iff.mp heq)
      rw [hrev] at hrev_eq
      simp only [w_y, Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil,
        Walk.nil_append, Walk.cons_append, Walk.cons.injEq] at hrev_eq
      exact hzx₀ hrev_eq.1
    · by_cases hzT : z ∈ T
      · obtain ⟨w, hwT⟩ := hT.2 r hrT z hzT
        have hz_notMem : z ∉ pWalk.support := fun hmem ↦ by
          have hle := (SimpleGraph.dist_le (pWalk.takeUntil z hmem)).trans
            (pWalk.length_takeUntil_le_length hmem)
          omega
        have hext_path : (pWalk.append (Walk.cons hadj_yz Walk.nil)).IsPath := by
          rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, Walk.support_nil]
          simp only [List.tail_cons, List.nodup_append, List.nodup_cons, List.not_mem_nil,
            not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, forall_eq, true_and]
          exact ⟨hp_path.support_nodup, fun a ha heq ↦ hz_notMem (heq ▸ ha)⟩
        have heq := ((isTree_cayleyTree k).isAcyclic.subsingleton_path r z).elim
          ⟨w.bypass, w.bypass_isPath⟩ ⟨pWalk.append (Walk.cons hadj_yz Walk.nil), hext_path⟩
        have hy_in : y ∈ (pWalk.append (Walk.cons hadj_yz Walk.nil)).support := by
          rw [Walk.support_append]; exact List.mem_append_left _ pWalk.end_mem_support
        have h_walk_eq : w.bypass = pWalk.append (Walk.cons hadj_yz Walk.nil) :=
          Subtype.ext_iff.mp heq
        rw [← h_walk_eq] at hy_in
        exact hyT (hwT y (w.support_bypass_subset_support hy_in))
      · have hle := hy_max z (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz, hzT⟩)
        omega
  refine ⟨y, hy_sdiff, x₀, hx₀_erase, hadj_yx₀, huniq, ⟨x₀, hx₀_erase⟩, fun u hu v hv ↦ ?_⟩
  obtain ⟨w, hwS⟩ := hS.2 u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv)
  have h_notMem := notMem_path_of_unique_neighbor
    (fun z hz hzy hadj ↦ huniq z (Finset.mem_erase.mpr ⟨hzy, hz⟩) hadj)
    w.bypass w.bypass_isPath (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1
    (fun z hz ↦ hwS z (w.support_bypass_subset_support hz))
  exact ⟨w.bypass, fun z hz ↦ Finset.mem_erase.mpr
    ⟨fun hzy ↦ h_notMem (hzy ▸ hz), hwS z (w.support_bypass_subset_support hz)⟩⟩

private lemma subtreeGibbsMeasure_map_restrict₂_of_connected {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) {T S : Finset (CayleyVertex k)}
    (hT : IsConnectedFinset k T) (hS : IsConnectedFinset k S) (hTS : T ⊆ S) :
    (subtreeGibbsMeasure k n θ φ S).map (Finset.restrict₂ (π := fun _ ↦ Spin) hTS) =
      subtreeGibbsMeasure k n θ φ T := by
  classical
  have hind :
      ∀ (d : ℕ) (S : Finset (CayleyVertex k)) (hS : IsConnectedFinset k S) (hTS : T ⊆ S),
        (S \ T).card = d →
        (subtreeGibbsMeasure k n θ φ S).map (Finset.restrict₂ (π := fun _ ↦ Spin) hTS) =
          subtreeGibbsMeasure k n θ φ T := by
    intro d
    induction d with
    | zero =>
      intro S _ hTS hcard
      have hST : S = T := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        exact Finset.Subset.antisymm hcard hTS
      subst hST
      have hres : Finset.restrict₂ (π := fun _ ↦ Spin) hTS = id := by funext σ x; rfl
      rw [hres, Measure.map_id]
    | succ d ih =>
      intro S hS hTS hcard
      have hne : T ≠ S := by rintro rfl; simp at hcard
      obtain ⟨y, hy_sdiff, x₀, hx₀_erase, hadj, huniq, hS_erase⟩ :=
        exists_leaf_of_ssubset_connected hT hS hTS hne
      obtain ⟨hyS, hyT⟩ := Finset.mem_sdiff.mp hy_sdiff
      have hT_sub_erase : T ⊆ S.erase y := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hyT (h ▸ hz), hTS hz⟩
      have hS_eq : insert y (S.erase y) = S := Finset.insert_erase hyS
      have hpeel :=
        (subtreeGibbsMeasure_map_restrict₂_insert_leaf hθ0 hθ1 hφ (Finset.notMem_erase y S)
          hx₀_erase hadj huniq).2
      have hpeel' :
          (subtreeGibbsMeasure k n θ φ S).map
            (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.erase_subset y S)) =
            subtreeGibbsMeasure k n θ φ (S.erase y) := by
        have h1 : ∀ (B : Finset (CayleyVertex k)) (hB : B = insert y (S.erase y))
            (hsub : S.erase y ⊆ B),
            (subtreeGibbsMeasure k n θ φ B).map (Finset.restrict₂ (π := fun _ ↦ Spin) hsub) =
              subtreeGibbsMeasure k n θ φ (S.erase y) := by
          rintro _ rfl hsub
          exact hpeel
        exact h1 S hS_eq.symm (Finset.erase_subset y S)
      have hcomp :
          Finset.restrict₂ (π := fun _ ↦ Spin) hTS =
            (Finset.restrict₂ (π := fun _ ↦ Spin) hT_sub_erase) ∘
              (Finset.restrict₂ (π := fun _ ↦ Spin) (Finset.erase_subset y S)) := by
        funext σ x; rfl
      rw [hcomp, ← Measure.map_map]
      · rw [hpeel']
        have hcard_erase : (S.erase y \ T).card = d := by
          have hsdiff_eq : S.erase y \ T = (S \ T).erase y := Finset.erase_sdiff_comm S T y
          rw [hsdiff_eq, Finset.card_erase_of_mem hy_sdiff, hcard, Nat.add_sub_cancel]
        exact ih (S.erase y) hS_erase hT_sub_erase hcard_erase
      · exact Finset.measurable_restrict₂ _
      · exact Finset.measurable_restrict₂ _
  exact hind (S \ T).card S hS hTS rfl

private lemma splittingGibbsMeasureOfBoundaryLaw_map_connected {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) {T : Finset (CayleyVertex k)}
    (hT : IsConnectedFinset k T) :
    (splittingGibbsMeasureOfBoundaryLaw k n θ φ).map T.restrict =
      subtreeGibbsMeasure k n θ φ T := by
  obtain ⟨hφ_pos, _⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  let m := radiusOfFinset k T
  have hTm : T ⊆ diskFinset k m := subset_diskFinset_radiusOfFinset k T
  rw [← Finset.restrict₂_comp_restrict (π := fun _ ↦ Spin) hTm,
    ← Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict _),
    splittingGibbsMeasureOfBoundaryLaw_map_diskFinset hθ0 hθ1 hφ m,
    boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k m,
    subtreeGibbsMeasure_map_restrict₂_of_connected hθ0 hθ1 hφ hT
      (isConnectedFinset_diskFinset k m) hTm]

/-- The boundary-law measure $\mu_\varphi$ is invariant under every graph automorphism
$\tau : \Gamma^k \simeq_g \Gamma^k$. -/
theorem isTreeTranslationInvariant_splittingGibbsMeasureOfBoundaryLaw {k n : ℕ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {φ : C(Spin, ℝ)}
    (hφ : IsPositiveHammersteinFixedPoint k n θ φ) :
    IsTreeTranslationInvariant k (splittingGibbsMeasureOfBoundaryLaw k n θ φ) := by
  classical
  rw [isTreeTranslationInvariant_iff]
  obtain ⟨hφ_pos, _⟩ := (isPositiveHammersteinFixedPoint_iff k n θ φ).mp hφ
  intro τ
  let μ := splittingGibbsMeasureOfBoundaryLaw k n θ φ
  let μ' := μ.map (fun (σ : Config k) (x : CayleyVertex k) ↦ σ (τ x))
  refine eq_splittingGibbsMeasureOfBoundaryLaw_of_map_diskFinset hθ0 hθ1 hφ (μ := μ') fun m ↦ ?_
  have hmeas_pull : Measurable (fun (σ : Config k) (x : CayleyVertex k) ↦ σ (τ x)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (τ x)
  let T : Finset (CayleyVertex k) := (diskFinset k m).map τ.toEquiv.toEmbedding
  have hT_conn : IsConnectedFinset k T := by
    obtain ⟨hnonempty, hwalk⟩ := isConnectedFinset_diskFinset k m
    refine ⟨hnonempty.map, fun u hu v hv ↦ ?_⟩
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    obtain ⟨p, hp⟩ := hwalk x hx y hy
    refine ⟨p.map τ.toHom, fun z hz ↦ ?_⟩
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact Finset.mem_map.mpr ⟨w, hp w hw, rfl⟩
  let e : diskFinset k m ≃ T :=
    { toFun := fun x ↦ ⟨τ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨τ.symm y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have h1 : τ.symm y.1 = x := by rw [← hxy]; exact τ.symm_apply_apply x
        rwa [h1]⟩
      left_inv := fun x ↦ by ext; exact τ.symm_apply_apply x.1
      right_inv := fun y ↦ by ext; exact τ.apply_symm_apply y.1 }
  let Φ : (T → Spin) ≃ᵐ (diskFinset k m → Spin) :=
    MeasurableEquiv.piCongrLeft (fun _ : diskFinset k m ↦ Spin) e.symm
  have hcomp_T :
      ((diskFinset k m).restrict (π := fun _ ↦ Spin)) ∘
          (fun (σ : Config k) (x : CayleyVertex k) ↦ σ (τ x)) =
        Φ ∘ (T.restrict (π := fun _ ↦ Spin)) := by
    funext σ x
    change σ (τ x.1) = Φ (T.restrict σ) x
    have h_app : Φ (T.restrict σ) (e.symm (e x)) = T.restrict σ (e x) :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : diskFinset k m ↦ Spin) e.symm
        (T.restrict σ) (e x)
    rw [e.symm_apply_apply] at h_app
    exact h_app.symm ▸ rfl
  rw [show μ' = μ.map (fun (σ : Config k) (x : CayleyVertex k) ↦ σ (τ x)) from rfl,
    Measure.map_map (Finset.measurable_restrict _) hmeas_pull, hcomp_T,
    ← Measure.map_map Φ.measurable (Finset.measurable_restrict _),
    splittingGibbsMeasureOfBoundaryLaw_map_connected hθ0 hθ1 hφ hT_conn,
    boundaryLawDiskMeasure_eq_subtreeGibbsMeasure hφ_pos k m]
  have hmp_Φ : MeasurePreserving Φ (volPrior k T) (volPrior k (diskFinset k m)) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : diskFinset k m ↦ spinPrior) e.symm
  have hweight_Φ :
      ∀ η : T → Spin,
        subtreeWeight k n θ φ (diskFinset k m) (Φ η) = subtreeWeight k n θ φ T η := by
    intro η
    have hdeg_eq : ∀ x : diskFinset k m, degIn k (diskFinset k m) x.1 = degIn k T (τ x.1) := by
      intro x
      rw [degIn_eq_card, degIn_eq_card]
      have hmap_filter :
          T.filter (fun w ↦ (cayleyTree k).Adj (τ x.1) w) =
            ((diskFinset k m).filter (fun z ↦ (cayleyTree k).Adj x.1 z)).map
              τ.toEquiv.toEmbedding := by
        ext w
        simp only [T, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
          RelIso.coe_fn_toEquiv]
        exact ⟨fun ⟨⟨z, hz, hzw⟩, hadj⟩ ↦ ⟨z, ⟨hz, τ.map_rel_iff.mp (hzw ▸ hadj)⟩, hzw⟩,
          fun ⟨z, ⟨hz, hadj⟩, hzw⟩ ↦ ⟨⟨z, hz, hzw⟩, hzw ▸ τ.map_rel_iff.mpr hadj⟩⟩
      rw [hmap_filter, Finset.card_map]
    have hΦ_eval : ∀ x : diskFinset k m, Φ η x = η (e x) := fun x ↦ by
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : diskFinset k m ↦ Spin)
        e.symm η (e x)
      rwa [e.symm_apply_apply] at h
    have hprod_vert :
        (∏ x ∈ (diskFinset k m).attach, (φ (Φ η x)) ^ boundaryExp k (diskFinset k m) x.1) =
          ∏ y ∈ T.attach, (φ (η y)) ^ boundaryExp k T y.1 := by
      refine Finset.prod_bij (fun x _ ↦ e x) ?_ ?_ ?_ ?_
      · intro x _; exact Finset.mem_attach T (e x)
      · intro x₁ _ x₂ _ h; exact e.injective h
      · intro y _; exact ⟨e.symm y, Finset.mem_attach _ _, e.apply_symm_apply y⟩
      · intro x _
        have hb : boundaryExp k (diskFinset k m) x.1 = boundaryExp k T (e x).1 := by
          rw [boundaryExp_def, boundaryExp_def, hdeg_eq x]; rfl
        rw [hb, hΦ_eval x]
    have hprod_edge :
        (∏ edge ∈ (internalEdgeFinset k (diskFinset k m)).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (Φ η ⟨edge.1.1, (mem_internalEdgeFinset_iff.mp edge.2).1⟩)
              (Φ η ⟨edge.1.2, (mem_internalEdgeFinset_iff.mp edge.2).2.1⟩))) =
          ∏ edge ∈ (internalEdgeFinset k T).attach,
            Real.exp ((1 / 2 : ℝ) * interactionPotential n θ
              (η ⟨edge.1.1, (mem_internalEdgeFinset_iff.mp edge.2).1⟩)
              (η ⟨edge.1.2, (mem_internalEdgeFinset_iff.mp edge.2).2.1⟩)) := by
      refine Finset.prod_bij
        (fun edge _ ↦ ⟨(τ edge.1.1, τ edge.1.2),
          mem_internalEdgeFinset_iff.mpr
            ⟨Finset.mem_map.mpr ⟨edge.1.1, (mem_internalEdgeFinset_iff.mp edge.2).1, rfl⟩,
             Finset.mem_map.mpr ⟨edge.1.2, (mem_internalEdgeFinset_iff.mp edge.2).2.1, rfl⟩,
             τ.map_rel_iff.mpr (mem_internalEdgeFinset_iff.mp edge.2).2.2⟩⟩)
        ?_ ?_ ?_ ?_
      · intro edge _; exact Finset.mem_attach _ _
      · intro edge₁ _ edge₂ _ h
        ext
        · exact τ.injective (congrArg (fun w : ↥(internalEdgeFinset k T) ↦ w.1.1) h)
        · exact τ.injective (congrArg (fun w : ↥(internalEdgeFinset k T) ↦ w.1.2) h)
      · intro edge _
        obtain ⟨h1, h2, hadj⟩ := mem_internalEdgeFinset_iff.mp edge.2
        rcases Finset.mem_map.mp h1 with ⟨u, hu, hu_eq⟩
        rcases Finset.mem_map.mp h2 with ⟨v, hv, hv_eq⟩
        have hu_eq' : τ u = edge.1.1 := hu_eq
        have hv_eq' : τ v = edge.1.2 := hv_eq
        refine ⟨⟨(u, v),
          mem_internalEdgeFinset_iff.mpr
            ⟨hu, hv, τ.map_rel_iff.mp (by rw [hu_eq', hv_eq']; exact hadj)⟩⟩,
          Finset.mem_attach _ _, ?_⟩
        ext <;> simp [hu_eq', hv_eq']
      · intro edge _
        rw [hΦ_eval ⟨edge.1.1, (mem_internalEdgeFinset_iff.mp edge.2).1⟩,
          hΦ_eval ⟨edge.1.2, (mem_internalEdgeFinset_iff.mp edge.2).2.1⟩]; rfl
    rw [subtreeWeight_def, subtreeWeight_def, hprod_edge, hprod_vert]
  ext S hS
  rw [Measure.map_apply Φ.measurable hS, subtreeGibbsMeasure_def, subtreeGibbsMeasure_def,
    MeasureTheory.gibbsMeasure_apply' _ _ _ (hS.preimage Φ.measurable),
    MeasureTheory.gibbsMeasure_apply' _ _ _ hS,
    gibbsPartition_subtreeGibbsMeasure hφ_pos, gibbsPartition_subtreeGibbsMeasure hφ_pos]
  have hZ : subtreePartition k n θ φ (diskFinset k m) = subtreePartition k n θ φ T := by
    rw [subtreePartition_def, subtreePartition_def,
      ← hmp_Φ.integral_comp' (subtreeWeight k n θ φ (diskFinset k m))]
    simp_rw [hweight_Φ]
  rw [hZ]
  have hmap_lint :
      (∫⁻ η in Φ ⁻¹' S,
          ENNReal.ofReal (Real.exp (-(1 * -Real.log (subtreeWeight k n θ φ T η))) /
            subtreePartition k n θ φ T) ∂volPrior k T) =
        ∫⁻ σ in S,
          ENNReal.ofReal
            (Real.exp (-(1 * -Real.log (subtreeWeight k n θ φ (diskFinset k m) σ))) /
              subtreePartition k n θ φ T) ∂volPrior k (diskFinset k m) := by
    rw [← hmp_Φ.map_eq, MeasureTheory.setLIntegral_map hS _ Φ.measurable]
    · refine setLIntegral_congr_fun (hS.preimage Φ.measurable) fun η _ ↦ ?_
      rw [exp_neg_log_subtreeWeight hφ_pos, exp_neg_log_subtreeWeight hφ_pos, hweight_Φ]
    · exact ENNReal.measurable_ofReal.comp
        ((Real.measurable_exp.comp
          ((measurable_const.mul ((Real.measurable_log.comp
            (continuous_subtreeWeight k n hθ0 hθ1 φ
              (diskFinset k m)).measurable).neg)).neg)).div_const _)
  exact hmap_lint

end TreeInvariance

end Papers.arxiv_1803_02867
