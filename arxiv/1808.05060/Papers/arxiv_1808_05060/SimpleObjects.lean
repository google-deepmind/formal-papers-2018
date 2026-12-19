module

public import Mathlib.Algebra.Group.ConjFinite
public import Papers.arxiv_1808_05060.CenterEquivalenceMonoidal
public import Papers.arxiv_1808_05060.ProjectiveDecomp
public import TauCeti.CategoryTheory.Semisimple.Basic
public import TauCeti.CategoryTheory.Semisimple.Equivalence
public import TauCeti.CategoryTheory.Semisimple.Finite

/-!
# Modules over `D^ω G`: conjugacy classes, restriction and induction (Section 2.3.1)

Section 2.3.1 of arXiv:1808.05060v3 classifies the irreducible modules of the twisted quantum
double `D^ω G` by analysing its multiplication. This file formalizes that analysis; the resulting
bijection is assembled in `SimpleClassification.lean`.

## The argument of the paper

Let `(V, ρ)` be a `D^ω G`-module.

* The elements `δ_g ē` are orthogonal idempotents summing to `1`, so the operators `ρ(δ_g ē)`
  (`RepDouble.proj`) are projections onto subspaces `V_g` (`resSpace V g`) with `V = ⨁_g V_g`.
  Since `δ_g x̄ = δ_g x̄ · δ_{x⁻¹gx} ē = δ_g ē · δ_g x̄`, the operator `ρ(δ_g x̄)` maps
  `V_{x⁻¹gx}` to `V_g` and kills every other summand.
* A product `δ_g x̄ · δ_h ȳ` vanishes unless `g` and `h` are conjugate, so
  `D^ω G = ⨁_K D^ω(K, G)` over the conjugacy classes `K`, where `D^ω(K, G)` is spanned by the
  `δ_g x̄` with `g ∈ K` and has unit `e_K = ∑_{g ∈ K} δ_g ē` (`classIdempotent`). The `e_K` are
  orthogonal central idempotents summing to `1`, so `V = ⨁_K e_K V` as a module
  (`blockObj`, `biproductBlockIso`), and an irreducible module lives over a single class.
* Fix `a ∈ K`. The elements `δ_a c̄` with `c ∈ C(a)` span a copy of the twisted group algebra
  `ℂ_{θ_a}[C(a)]`, so `V_a` is a `θ_a`-projective representation of the centralizer `C(a)`
  (`resToCentralizer`, `resToCentralizer_isProjRep`).
* Restriction `V ↦ V_a` has an inverse, induction (`induceFromCentralizer`): choose `r_k` with
  `r_k a r_k⁻¹ = k` for each `k ∈ K` (`conjRep`; the paper's `a_k` is `r_k⁻¹`). A module `V` over
  `D^ω(K, G)` is recovered from `V_a` because `δ_k r̄_k : V_a → V_k` is invertible, and
  `x r_{x⁻¹kx} = r_k c` with `c ∈ C(a)` (`centralizerPart`) expresses the action of `δ_k x̄` through
  that of `C(a)`:
  `δ_k x̄ · (δ_{x⁻¹kx} r̄_{x⁻¹kx} · u) = θ_k(x, r_{x⁻¹kx}) θ_k(r_k, c)⁻¹ • δ_k r̄_k · (δ_a c̄ · u)`.

## Main declarations

* `classIdempotent`, `blockObj`, `biproductBlockIso`: the decomposition `V ≅ ⨁_K e_K V`.
* `resToCentralizer V a`: the `θ_a`-projective representation of `C(a)` on `V_a`.
* `induceFromCentralizer ω a hρ`: the `D^ω G`-module on `K → U` induced from a `θ_a`-projective
  representation `(U, ρ)` of `C(a)`, with `finrank_induceFromCentralizer`.
* `resInduceEquiv`: restricting an induced module returns `ρ`.
* `blockIsoInduce`: a module on which `e_K` acts as the identity is induced from its
  restriction.
* `induce_iso_iff_equiv`, `not_iso_induce_of_ne_conjClass`, `induce_simple_iff_isIrreducible`:
  induction reflects isomorphism, separates conjugacy classes, and matches simple modules with
  irreducible projective representations.
* `induceBiproductIso`: induction commutes with finite direct sums; together with Theorem A.5
  this gives semisimplicity of `Rep(D^ω G)`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Papers.arxiv_1808_05060.TwistedDouble

namespace Papers.arxiv_1808_05060

section SimpleObjects

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {ω : NormalizedThreeCocycle G ℂ}

/-! ### Generalities on `D^ω G`-modules -/

/-- `ρ(x) (ρ(y) v) = ρ(x y) v` for a `D^ω G`-module `(V, ρ)`. -/
private lemma action_action (V : RepDouble G ω) (x y : TwistedDouble G ω) (v : V.carrier) :
    V.action x (V.action y v) = V.action (x * y) v :=
  (LinearMap.congr_fun (map_mul V.action x y) v).symm

/-- A subspace `p` of a `D^ω G`-module `V` that is stable under the action is a `D^ω G`-module. -/
abbrev RepDouble.ofSubmodule (V : RepDouble G ω) (p : Submodule ℂ V.carrier)
    (hp : ∀ (x : TwistedDouble G ω), ∀ v ∈ p, V.action x v ∈ p) : RepDouble G ω where
  carrier := p
  action :=
    { toFun := fun x ↦ (V.action x).restrict (hp x)
      map_one' := by ext v; simp
      map_mul' := fun x y ↦ by ext v; simp [map_mul]
      map_zero' := by ext v; simp
      map_add' := fun x y ↦ by ext v; simp
      commutes' := fun c ↦ by
        ext v
        -- Unfold the restricted action and the scalar action on the subspace `p`.
        change V.action (algebraMap ℂ _ c) v.val = (c • (1 : Module.End ℂ _)) v.val
        rw [AlgHom.commutes]; rfl }

/-- A morphism in `Rep(D^ω G)` is a monomorphism iff its underlying linear map is injective. -/
theorem mono_iff_injective {V W : RepDouble G ω} (f : V ⟶ W) :
    Mono f ↔ Function.Injective f.hom := by
  refine ⟨fun hf ↦ ?_, fun hinj ↦ ⟨fun {Z} g₁ g₂ h ↦ RepDouble.hom_ext <| LinearMap.ext fun z ↦
    hinj (congrArg (fun m : Z ⟶ W ↦ m.hom z) h)⟩⟩
  -- The kernel of `f` is a submodule whose inclusion `ι` satisfies `ι ≫ f = 0`, so `ι = 0`.
  let K : RepDouble G ω := V.ofSubmodule (LinearMap.ker f.hom) fun x v hv ↦ by
    rw [LinearMap.mem_ker, RepDouble.hom_comm_apply f, LinearMap.mem_ker.mp hv, map_zero]
  let ι : K ⟶ V := ⟨(LinearMap.ker f.hom).subtype, fun _ ↦ rfl⟩
  have hιf : ι ≫ f = 0 := RepDouble.hom_ext <| LinearMap.ext fun v ↦ v.property
  have hι : ι = 0 := (cancel_mono f).mp (hιf.trans zero_comp.symm)
  exact LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun v hv ↦
    congrArg (fun m : K ⟶ V ↦ m.hom ⟨v, hv⟩) hι

/-- A morphism in `Rep(D^ω G)` is an isomorphism iff its underlying linear map is bijective. -/
theorem isIso_iff_bijective {V W : RepDouble G ω} (f : V ⟶ W) :
    IsIso f ↔ Function.Bijective f.hom := by
  refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hbij ↦ ?_⟩
  · exact Function.LeftInverse.injective (g := (inv f).hom) fun v ↦
      congrArg (fun m : V ⟶ V ↦ m.hom v) (IsIso.hom_inv_id f)
  · exact Function.RightInverse.surjective (g := (inv f).hom) fun w ↦
      congrArg (fun m : W ⟶ W ↦ m.hom w) (IsIso.inv_hom_id f)
  · let e := LinearEquiv.ofBijective f.hom hbij
    rw [← RepDouble.isoOfLinearInverse_hom f e.symm.toLinearMap
      (LinearMap.ext e.symm_apply_apply) (LinearMap.ext e.apply_symm_apply)]
    infer_instance

/-- An object of `Rep(D^ω G)` is zero iff its underlying vector space is `0`. -/
theorem isZero_iff_subsingleton (V : RepDouble G ω) :
    IsZero V ↔ Subsingleton V.carrier := by
  refine ⟨fun hV ↦ ?_, fun hsub ↦ ?_⟩
  · have hid : (𝟙 V : V ⟶ V) = 0 := hV.eq_of_src _ _
    exact ⟨fun x y ↦ (congrArg (fun m : V ⟶ V ↦ m.hom x) hid).trans
      (congrArg (fun m : V ⟶ V ↦ m.hom y) hid).symm⟩
  · refine ⟨fun Y ↦ ⟨⟨⟨0⟩, fun f ↦ RepDouble.hom_ext <| LinearMap.ext fun x ↦ ?_⟩⟩,
      fun X ↦ ⟨⟨⟨0⟩, fun f ↦ RepDouble.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩⟩⟩
    rw [Subsingleton.elim x 0, map_zero]; rfl

/-- Isomorphic `D^ω G`-modules have the same dimension. -/
private lemma finrank_eq_of_iso {V W : RepDouble G ω} (e : V ≅ W) :
    Module.finrank ℂ V.carrier = Module.finrank ℂ W.carrier :=
  LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective e.hom.hom ((isIso_iff_bijective e.hom).mp inferInstance))

/-- A nonzero `D^ω G`-module is simple as soon as every nonzero injective morphism into it is
surjective. -/
private lemma simple_of_surjective_of_mono (V : RepDouble G ω) [Nontrivial V.carrier]
    (h : ∀ {W : RepDouble G ω} (f : W ⟶ V), Function.Injective f.hom → f ≠ 0 →
      Function.Surjective f.hom) : Simple V where
  mono_isIso_iff_nonzero {W} f _ := by
    have hinj : Function.Injective f.hom := (mono_iff_injective f).mp inferInstance
    refine ⟨fun hiso hf ↦ ?_, fun hf ↦ (isIso_iff_bijective f).mpr ⟨hinj, h f hinj hf⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : V.carrier)
    obtain ⟨w, rfl⟩ := ((isIso_iff_bijective f).mp hiso).right v
    exact hv (by rw [hf]; rfl)

/-- The categorical biproduct `⨁ f` in `Rep(D^ω G)` is the product of the underlying vector
spaces with the componentwise action, `RepDouble.biproductObj f`. -/
def biproductIsoBiproductObj {J : Type} [Fintype J] [DecidableEq J]
    (f : J → RepDouble G ω) :
    (⨁ f) ≅ RepDouble.biproductObj f := by
  let proj (j : J) : RepDouble.biproductObj f ⟶ f j := ⟨LinearMap.proj j, fun _ ↦ rfl⟩
  let incl (j : J) : f j ⟶ RepDouble.biproductObj f :=
    ⟨LinearMap.single ℂ (fun i ↦ (f i).carrier) j, fun x ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
      -- Both sides are the `i`-th coordinate of a vector supported at `j`.
      change (Pi.single j ((f j).action x v) : ∀ k, (f k).carrier) i =
        (f i).action x ((Pi.single j v : ∀ k, (f k).carrier) i)
      obtain rfl | h := eq_or_ne i j
      · simp
      · simp [Pi.single_eq_of_ne h]⟩
  -- The coordinate inclusions and projections satisfy the relations of `biproduct.ι` and
  -- `biproduct.π`.
  have hincl_proj : ∀ i j, incl i ≫ proj j = biproduct.ι f i ≫ biproduct.π f j := fun i j ↦ by
    rw [biproduct.ι_π]
    refine RepDouble.hom_ext <| LinearMap.ext fun v ↦ ?_
    -- The left-hand side is the `j`-th coordinate of `Pi.single i v`.
    change (Pi.single i v : ∀ k, (f k).carrier) j = _
    obtain rfl | h := eq_or_ne i j
    · simp
    · simp [h]
  have hdesc_proj : ∀ j, biproduct.desc incl ≫ proj j = biproduct.π f j := fun j ↦
    biproduct.hom_ext' _ _ fun i ↦ by rw [biproduct.ι_desc_assoc, hincl_proj]
  refine ⟨biproduct.desc incl, biproduct.lift proj, ?_, ?_⟩
  · exact biproduct.hom_ext _ _ fun j ↦ by
      rw [Category.assoc, biproduct.lift_π, hdesc_proj, Category.id_comp]
  · refine RepDouble.hom_ext <| LinearMap.ext fun v ↦ funext fun j ↦ ?_
    have h : biproduct.lift proj ≫ biproduct.desc incl ≫ proj j = proj j := by
      rw [hdesc_proj, biproduct.lift_π]
    exact congrArg (fun m : RepDouble.biproductObj f ⟶ f j ↦ m.hom v) h

/-! ### The central idempotents `e_K` and the decomposition `V = ⨁_K e_K V` -/

/-- The unit `e_K = ∑_{g ∈ K} δ_g ē` of the subalgebra `D^ω(K, G)` of `D^ω G` attached to a
conjugacy class `K`. -/
def classIdempotent (ω : NormalizedThreeCocycle G ℂ) (K : ConjClasses G) : TwistedDouble G ω :=
  ∑ g ∈ Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = K), basis g 1

/-- `e_K · δ_h x̄ = δ_h x̄` if `h ∈ K`, and `0` otherwise. -/
theorem classIdempotent_mul_basis (K : ConjClasses G) (h x : G) :
    classIdempotent ω K * basis h x =
      if ConjClasses.mk h = K then basis h x else 0 := by
  have hterm : ∀ g : G, basis (ω := ω) g 1 * basis h x = if g = h then basis h x else 0 :=
    fun g ↦ by
      rw [basis_mul_basis]
      obtain rfl | hne := eq_or_ne g h
      · simp
      · simp [hne]
  simp only [classIdempotent, Finset.sum_mul, hterm, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- `δ_h x̄ · e_K = δ_h x̄` if `h ∈ K`, and `0` otherwise. -/
theorem basis_mul_classIdempotent (K : ConjClasses G) (h x : G) :
    basis h x * classIdempotent ω K =
      if ConjClasses.mk h = K then basis h x else 0 := by
  have hterm : ∀ g : G, basis (ω := ω) h x * basis g 1 =
      if g = x⁻¹ * h * x then basis h x else 0 := fun g ↦ by
    rw [basis_mul_basis]
    obtain rfl | hne := eq_or_ne g (x⁻¹ * h * x)
    · simp [mul_assoc]
    · rw [ite_eq_right hne, ite_eq_right fun heq ↦ hne (by rw [heq]; group)]
  have hconj : ConjClasses.mk (x⁻¹ * h * x) = ConjClasses.mk h :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, by group⟩)
  simp only [classIdempotent, Finset.mul_sum, hterm, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and, hconj]

/-- Each `e_K` is central in `D^ω G`. -/
theorem classIdempotent_central (K : ConjClasses G) (a : TwistedDouble G ω) :
    classIdempotent ω K * a = a * classIdempotent ω K := by
  rw [TwistedDouble.eq_sum_basis a, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, classIdempotent_mul_basis, basis_mul_classIdempotent]

/-- The `e_K` are orthogonal idempotents: `e_K · e_{K'} = e_K` if `K = K'`, and `0` otherwise. -/
theorem classIdempotent_mul_classIdempotent (K K' : ConjClasses G) :
    classIdempotent ω K * classIdempotent ω K' =
      if K = K' then classIdempotent ω K else 0 := by
  conv_lhs => rhs; unfold classIdempotent
  rw [Finset.mul_sum]
  by_cases hKK : K = K'
  · subst hKK; rw [ite_eq_left rfl]; conv_rhs => unfold classIdempotent
    exact Finset.sum_congr rfl fun g hg ↦ by
      rw [classIdempotent_mul_basis, ite_eq_left (Finset.mem_filter.mp hg).right]
  · rw [ite_eq_right hKK]
    exact Finset.sum_eq_zero fun g hg ↦ by
      rw [classIdempotent_mul_basis,
        ite_eq_right (by rw [(Finset.mem_filter.mp hg).right]; exact Ne.symm hKK)]

/-- `∑_K e_K = 1`: this is `D^ω G = ⨁_K D^ω(K, G)` at the level of units. -/
theorem sum_classIdempotent [Fintype (ConjClasses G)] :
    ∑ K : ConjClasses G, classIdempotent ω K = (1 : TwistedDouble G ω) := by
  rw [TwistedDouble.one_eq_sum_basis]; unfold classIdempotent
  exact Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _) (fun g ↦ basis g 1)

/-- On the image of `ρ(e_{K'})`, the operator `ρ(e_K)` is the identity if `K = K'` and `0`
otherwise. -/
private lemma action_classIdempotent_of_mem_range [DecidableEq (ConjClasses G)]
    (V : RepDouble G ω) (K K' : ConjClasses G) {u : V.carrier}
    (hu : u ∈ LinearMap.range (V.action (classIdempotent ω K'))) :
    V.action (classIdempotent ω K) u = if K = K' then u else 0 := by
  obtain ⟨w, rfl⟩ := hu
  rw [action_action, classIdempotent_mul_classIdempotent]
  split_ifs with h
  · rw [h]
  · simp

/-- The summand `e_K V` of a `D^ω G`-module `V`: a module over `D^ω(K, G)`. -/
abbrev blockObj (V : RepDouble G ω) (K : ConjClasses G) : RepDouble G ω :=
  V.ofSubmodule (LinearMap.range (V.action (classIdempotent ω K))) fun x v ⟨w, hw⟩ ↦
    ⟨V.action x w, by rw [← hw, action_action, action_action, classIdempotent_central]⟩

/-- `e_K` acts as the identity on `e_K V`. -/
theorem blockObj_classIdempotent_eq_id (V : RepDouble G ω) (K : ConjClasses G) :
    (blockObj V K).action (classIdempotent ω K) = LinearMap.id :=
  LinearMap.ext fun v ↦ Subtype.ext <|
    (action_classIdempotent_of_mem_range V K K v.property).trans (ite_eq_left rfl)

/-- **Decomposition over conjugacy classes**: `V ≅ ⨁_K e_K V` for every `D^ω G`-module `V`,
via `v ↦ (e_K v)_K` with inverse `(v_K)_K ↦ ∑_K v_K`. -/
def biproductBlockIso [Fintype (ConjClasses G)] [DecidableEq (ConjClasses G)]
    (V : RepDouble G ω) :
    V ≅ ⨁ (fun K : ConjClasses G ↦ blockObj V K) := by
  let fwd : V ⟶ RepDouble.biproductObj (fun K : ConjClasses G ↦ blockObj V K) :=
    { hom := LinearMap.pi fun K ↦ (V.action (classIdempotent ω K)).rangeRestrict
      comm := fun x ↦ LinearMap.ext fun v ↦ funext fun K ↦ Subtype.ext <| by
        -- Unfold the componentwise action on the product of the subspaces `e_K V`.
        change V.action (classIdempotent ω K) (V.action x v) =
          V.action x (V.action (classIdempotent ω K) v)
        rw [action_action, action_action, classIdempotent_central] }
  let bwd : (∀ K : ConjClasses G, (blockObj V K).carrier) →ₗ[ℂ] V.carrier :=
    ∑ K : ConjClasses G, (LinearMap.range (V.action (classIdempotent ω K))).subtype ∘ₗ
      LinearMap.proj K
  have hbwd : ∀ w, bwd w = ∑ K : ConjClasses G, (w K).val := fun w ↦ by
    simp [bwd, LinearMap.sum_apply]
  refine RepDouble.isoOfLinearInverse fwd bwd (LinearMap.ext fun v ↦ ?_)
    (LinearMap.ext fun w ↦ funext fun K ↦ Subtype.ext ?_) ≪≫ (biproductIsoBiproductObj _).symm
  · -- `∑_K e_K v = v`.
    refine (hbwd _).trans ?_
    -- Unfold the `K`-th component of `fwd v` to `e_K v`.
    change ∑ K : ConjClasses G, V.action (classIdempotent ω K) v = v
    rw [← LinearMap.sum_apply, ← map_sum, sum_classIdempotent, map_one]; rfl
  · -- `e_K (∑_{K'} w_{K'}) = w_K` when `w_{K'} ∈ e_{K'} V`.
    have hw : ∀ K', V.action (classIdempotent ω K) (w K').val = if K = K' then (w K').val else 0 :=
      fun K' ↦ action_classIdempotent_of_mem_range V K K' (w K').property
    -- Unfold the `K`-th component of `fwd (bwd w)` to `e_K (bwd w)`.
    change V.action (classIdempotent ω K) (bwd w) = (w K).val
    rw [hbwd, map_sum]
    simp only [hw, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### Restriction to the centralizer: `V_a` as a `θ_a`-projective representation of `C(a)` -/

/-- The centralizer `C(a) = {g ∈ G | ag = ga}`. -/
abbrev Centralizer (a : G) : Type := Subgroup.centralizer ({a} : Set G)

/-- The subspace `V_a = im ρ(δ_a ē)` of a `D^ω G`-module `(V, ρ)`. -/
abbrev resSpace (V : RepDouble G ω) (a : G) : Type := LinearMap.range (V.proj a)

omit [Fintype G] [DecidableEq G] in
/-- `c⁻¹ a c = a` for `c ∈ C(a)`. -/
private lemma centralizer_conj_eq {a : G} (c : Centralizer a) :
    c.val⁻¹ * a * c.val = a := by
  have h : a * c.val = c.val * a := c.property a (Set.mem_singleton a)
  rw [mul_assoc, h]; group

omit [Fintype G] [DecidableEq G] in
/-- `c a c⁻¹ = a` for `c ∈ C(a)`. -/
private lemma centralizer_conj_eq' {a : G} (c : Centralizer a) :
    c.val * a * c.val⁻¹ = a := by
  have h : a * c.val = c.val * a := c.property a (Set.mem_singleton a)
  rw [← h]; group

/-- `ρ(δ_a ē)` fixes `V_a`. -/
private lemma proj_resSpace (V : RepDouble G ω) (a : G) (v : resSpace V a) :
    V.proj a v.val = v.val := by
  obtain ⟨w, hw⟩ := v.property
  rw [← hw]
  exact RepDouble.proj_proj_same V a w

/-- `δ_a ē` fixes `V_a`. -/
private lemma action_basis_one_resSpace (V : RepDouble G ω) (a : G) (v : resSpace V a) :
    V.action (basis a 1) v.val = v.val := by
  rw [← RepDouble.proj_def, proj_resSpace]

/-- The elements `δ_a c̄` with `c ∈ C(a)` multiply as in the twisted group algebra
`ℂ_{θ_a}[C(a)]`: `δ_a c̄₁ · (δ_a c̄₂ · v) = θ_a(c₁, c₂) • δ_a (c₁c₂)̄ · v`. -/
private lemma action_basis_centralizer_mul (V : RepDouble G ω) (a : G) (c₁ c₂ : Centralizer a)
    (v : V.carrier) :
    V.action (basis a c₁.val) (V.action (basis a c₂.val) v) =
      (theta ω a c₁.val c₂.val : ℂ) • V.action (basis a (c₁.val * c₂.val)) v := by
  rw [RepDouble.action_basis_basis, ite_eq_left (centralizer_conj_eq' c₁).symm]

/-- On `V_a`, `δ_a c̄ · (δ_a (c⁻¹)̄ · v) = θ_a(c, c⁻¹) • v` and
`δ_a (c⁻¹)̄ · (δ_a c̄ · v) = θ_a(c, c⁻¹) • v` for `c ∈ C(a)`. -/
private lemma action_basis_centralizer_inv (V : RepDouble G ω) (a : G) (c : Centralizer a)
    (v : resSpace V a) :
    V.action (basis a c.val) (V.action (basis a c.val⁻¹) v.val) =
        (theta ω a c.val c.val⁻¹ : ℂ) • v.val ∧
      V.action (basis a c.val⁻¹) (V.action (basis a c.val) v.val) =
        (theta ω a c.val c.val⁻¹ : ℂ) • v.val := by
  have hθ : theta ω a c.val⁻¹ c.val = theta ω a c.val c.val⁻¹ := by
    have h := theta_conj_inv_self ω a c.val
    rwa [centralizer_conj_eq c] at h
  have h₁ := action_basis_centralizer_mul V a c c⁻¹ v.val
  have h₂ := action_basis_centralizer_mul V a c⁻¹ c v.val
  rw [InvMemClass.coe_inv] at h₁ h₂
  rw [mul_inv_cancel, action_basis_one_resSpace] at h₁
  rw [inv_mul_cancel, action_basis_one_resSpace, hθ] at h₂
  exact ⟨h₁, h₂⟩

/-- **Restriction to `C(a)`**: `c ∈ C(a)` acts on `V_a` by `ρ_a(c) = ρ(δ_a c̄)`. This is the
restriction of `ρ` to the subalgebra `D^ω(a, C(a)) ≅ ℂ_{θ_a}[C(a)]` of Section 2.3.1. -/
def resToCentralizer (V : RepDouble G ω) (a : G) :
    Centralizer a → (resSpace V a ≃ₗ[ℂ] resSpace V a) := fun c ↦
  { toFun := fun v ↦
      ⟨V.action (basis a c.val) v.val, ⟨_, V.proj_action_basis_same a c.val v.val⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
    invFun := fun v ↦
      ⟨((theta ω a c.val c.val⁻¹)⁻¹ : ℂ) • V.action (basis a c.val⁻¹) v.val,
        Submodule.smul_mem _ _ ⟨_, V.proj_action_basis_same a c.val⁻¹ v.val⟩⟩
    left_inv := fun v ↦ Subtype.ext <| by
      -- Unfold the two maps on the underlying vector of `v`.
      change ((theta ω a c.val c.val⁻¹)⁻¹ : ℂ) •
        V.action (basis a c.val⁻¹) (V.action (basis a c.val) v.val) = v.val
      rw [(action_basis_centralizer_inv V a c v).right, smul_smul,
        inv_mul_cancel₀ (theta ω a c.val c.val⁻¹).ne_zero, one_smul]
    right_inv := fun v ↦ Subtype.ext <| by
      -- Unfold the two maps on the underlying vector of `v`.
      change V.action (basis a c.val)
        (((theta ω a c.val c.val⁻¹)⁻¹ : ℂ) • V.action (basis a c.val⁻¹) v.val) = v.val
      rw [map_smul, (action_basis_centralizer_inv V a c v).left, smul_smul,
        inv_mul_cancel₀ (theta ω a c.val c.val⁻¹).ne_zero, one_smul] }

/-- `ρ_a(c) v = ρ(δ_a c̄) v` for `v ∈ V_a`. -/
theorem resToCentralizer_apply_val (V : RepDouble G ω) (a : G) (c : Centralizer a)
    (v : resSpace V a) :
    (resToCentralizer V a c v).val = V.action (basis a c.val) v.val := by
  rfl

/-- `ρ_a` is a `θ_a`-projective representation of `C(a)`:
`ρ_a(c₁) ρ_a(c₂) = θ_a(c₁, c₂) ρ_a(c₁ c₂)`. -/
theorem resToCentralizer_isProjRep (V : RepDouble G ω) (a : G) :
    IsBetaProjectiveRep (thetaOnCentralizer ω a) (resToCentralizer V a) where
  isFactorSet := instIsFactorSetThetaOnCentralizer ω a
  map_one := LinearEquiv.ext fun v ↦ Subtype.ext (action_basis_one_resSpace V a v)
  mul_apply c₁ c₂ v := Subtype.ext <| by
    rw [resToCentralizer_apply_val, resToCentralizer_apply_val, Submodule.coe_smul_of_tower,
      resToCentralizer_apply_val, thetaOnCentralizer_apply, Subgroup.coe_mul]
    exact action_basis_centralizer_mul V a c₁ c₂ v.val

/-! ### The conjugacy class of `a`, coset representatives, and the elements `c ∈ C(a)` -/

/-- The conjugacy class `K` of `a ∈ G`, as a type. -/
abbrev ConjClassType (a : G) : Type := { g : G // ConjClasses.mk g = ConjClasses.mk a }

/-- The right action of `G` on the conjugacy class of `a` by conjugation: `k ↦ x⁻¹ k x`. The
operator `ρ(δ_k x̄)` maps `V_{x⁻¹kx}` to `V_k`. -/
def ConjClassType.conj {a : G} (k : ConjClassType a) (x : G) : ConjClassType a :=
  ⟨x⁻¹ * k.val * x,
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, by group⟩)).trans k.property⟩

omit [Fintype G] [DecidableEq G] in
/-- `(k.conj x : G) = x⁻¹ k x`. -/
@[simp]
theorem ConjClassType.conj_val {a : G} (k : ConjClassType a) (x : G) :
    (k.conj x).val = x⁻¹ * k.val * x := by
  rfl

omit [Fintype G] [DecidableEq G] in
/-- Conjugating by `1` does nothing. -/
@[simp]
theorem ConjClassType.conj_one {a : G} (k : ConjClassType a) : k.conj 1 = k :=
  Subtype.ext (by simp)

omit [Fintype G] [DecidableEq G] in
/-- Conjugating by `x` and then by `y` is conjugating by `xy`. -/
theorem ConjClassType.conj_mul {a : G} (k : ConjClassType a) (x y : G) :
    (k.conj x).conj y = k.conj (x * y) :=
  Subtype.ext (by simp [mul_assoc])

omit [Fintype G] [DecidableEq G] in
/-- The centralizer `C(a)` fixes `a`. -/
theorem ConjClassType.conj_centralizer {a : G} (c : Centralizer a) :
    ConjClassType.conj ⟨a, rfl⟩ c.val = ⟨a, rfl⟩ :=
  Subtype.ext (centralizer_conj_eq c)

/-- A chosen `r_k ∈ G` with `r_k a r_k⁻¹ = k` for each `k` in the conjugacy class of `a`, with
`r_a = 1`. The paper's `a_k`, which satisfies `a = a_k k a_k⁻¹`, is `r_k⁻¹`. -/
def conjRep (a : G) (k : ConjClassType a) : G :=
  if k.val = a then 1
  else Classical.choose (isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp k.property.symm))

omit [Fintype G] in
/-- `r_a = 1`. -/
@[simp]
theorem conjRep_self (a : G) : conjRep a ⟨a, rfl⟩ = 1 := by
  simp [conjRep]

omit [Fintype G] in
/-- `r_k a r_k⁻¹ = k`. -/
theorem conjRep_conj (a : G) (k : ConjClassType a) :
    conjRep a k * a * (conjRep a k)⁻¹ = k.val := by
  unfold conjRep
  split_ifs with h
  · simp [h]
  · exact Classical.choose_spec
      (isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp k.property.symm))

omit [Fintype G] in
/-- `r_k⁻¹ k r_k = a`. -/
theorem conjRep_inv_conj (a : G) (k : ConjClassType a) :
    (conjRep a k)⁻¹ * k.val * conjRep a k = a := by
  rw [← conjRep_conj a k]; group

/-- The element `c = r_k⁻¹ x r_{x⁻¹kx}` of `C(a)`, determined by `x r_{x⁻¹kx} = r_k c`. It
records how `x` moves the chosen representatives. -/
def centralizerPart (a : G) (k : ConjClassType a) (x : G) : Centralizer a :=
  ⟨(conjRep a k)⁻¹ * x * conjRep a (k.conj x), by
    rw [Subgroup.mem_centralizer_singleton_iff]
    -- Conjugating `a` by `r_{x⁻¹kx}`, then `x`, then `r_k⁻¹` gives `x⁻¹kx`, then `k`, then `a`.
    calc (conjRep a k)⁻¹ * x * conjRep a (k.conj x) * a
        = (conjRep a k)⁻¹ * x * (conjRep a (k.conj x) * a * (conjRep a (k.conj x))⁻¹) *
            conjRep a (k.conj x) := by group
      _ = (conjRep a k)⁻¹ * k.val * conjRep a k *
            ((conjRep a k)⁻¹ * x * conjRep a (k.conj x)) := by
          rw [conjRep_conj, ConjClassType.conj_val]; group
      _ = a * ((conjRep a k)⁻¹ * x * conjRep a (k.conj x)) := by rw [conjRep_inv_conj]⟩

omit [Fintype G] in
/-- `(centralizerPart a k x : G) = r_k⁻¹ x r_{x⁻¹kx}`. -/
@[simp]
theorem centralizerPart_val (a : G) (k : ConjClassType a) (x : G) :
    (centralizerPart a k x).val = (conjRep a k)⁻¹ * x * conjRep a (k.conj x) := by
  rfl

omit [Fintype G] in
/-- For `x = 1` the element `c` is `1`. -/
@[simp]
theorem centralizerPart_one (a : G) (k : ConjClassType a) : centralizerPart a k 1 = 1 :=
  Subtype.ext (by simp)

omit [Fintype G] in
/-- The elements `c` multiply along the action:
`c(k, x) · c(x⁻¹kx, y) = c(k, xy)`. -/
theorem centralizerPart_mul (a : G) (k : ConjClassType a) (x y : G) :
    centralizerPart a k x * centralizerPart a (k.conj x) y = centralizerPart a k (x * y) :=
  Subtype.ext (by simp [ConjClassType.conj_mul, mul_assoc])

omit [Fintype G] in
/-- At `k = a` and `x = c ∈ C(a)` the element `c(a, x)` is `c` itself. -/
@[simp]
theorem centralizerPart_self (a : G) (c : Centralizer a) :
    centralizerPart a ⟨a, rfl⟩ c.val = c :=
  Subtype.ext (by simp [ConjClassType.conj_centralizer])

/-! ### Induction from the centralizer -/

/-- The scalar `α(k, x) = θ_k(x, r_{x⁻¹kx}) θ_k(r_k, c)⁻¹`, where `x r_{x⁻¹kx} = r_k c` with
`c ∈ C(a)`. It is forced by
`δ_k x̄ · δ_{x⁻¹kx} r̄_{x⁻¹kx} = θ_k(x, r_{x⁻¹kx}) δ_k (r_k c)̄` and
`δ_k r̄_k · δ_a c̄ = θ_k(r_k, c) δ_k (r_k c)̄`. -/
def induceScalar (ω : NormalizedThreeCocycle G ℂ) (a : G)
    (k : ConjClassType a) (x : G) : ℂˣ :=
  theta ω k.val x (conjRep a (k.conj x)) *
    (theta ω k.val (conjRep a k) (centralizerPart a k x).val)⁻¹

omit [Fintype G] in
/-- `α(k, 1) = 1`. -/
private lemma induceScalar_one (ω : NormalizedThreeCocycle G ℂ) (a : G) (k : ConjClassType a) :
    induceScalar ω a k 1 = 1 := by
  simp [induceScalar]

omit [Fintype G] in
/-- `α(a, c) = 1` for `c ∈ C(a)`, because `r_a = 1`. -/
private lemma induceScalar_self (ω : NormalizedThreeCocycle G ℂ) (a : G) (c : Centralizer a) :
    induceScalar ω a ⟨a, rfl⟩ c.val = 1 := by
  simp [induceScalar, ConjClassType.conj_centralizer]

omit [Fintype G] in
/-- `α(k, x) θ_k(r_k, c) = θ_k(x, r_{x⁻¹kx})`. -/
private lemma induceScalar_mul_theta (ω : NormalizedThreeCocycle G ℂ) (a : G)
    (k : ConjClassType a) (x : G) :
    induceScalar ω a k x * theta ω k.val (conjRep a k) (centralizerPart a k x).val =
      theta ω k.val x (conjRep a (k.conj x)) := by
  simp [induceScalar]

omit [Fintype G] in
/-- The scalars `α` satisfy `α(k, x) α(x⁻¹kx, y) θ_a(c₁, c₂) = θ_k(x, y) α(k, xy)`, where
`c₁ = c(k, x)` and `c₂ = c(x⁻¹kx, y)`. This is what makes the induced action multiplicative, and
it is a formal consequence of three instances of Equation (2.7). -/
private lemma induceScalar_mul (ω : NormalizedThreeCocycle G ℂ) (a : G)
    (k : ConjClassType a) (x y : G) :
    induceScalar ω a k x * induceScalar ω a (k.conj x) y *
        theta ω a (centralizerPart a k x).val (centralizerPart a (k.conj x) y).val =
      theta ω k.val x y * induceScalar ω a k (x * y) := by
  simp only [induceScalar, centralizerPart_val, ConjClassType.conj_val, ConjClassType.conj_mul]
  exact induce_theta_scalar ω (conjRep_inv_conj a k) x y _ _

/-- The operator by which `δ_g x̄` acts on the induced module `K → U`: it is `0` unless
`g = k ∈ K`, and then it sends `f` to the function supported at `k` with value
`α(k, x) • ρ(c) (f (x⁻¹kx))`, where `c = r_k⁻¹ x r_{x⁻¹kx}`. -/
def induceBasisOp (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U]
    (ρ : Centralizer a → (U ≃ₗ[ℂ] U)) (g x : G) :
    Module.End ℂ (ConjClassType a → U) :=
  if hg : ConjClasses.mk g = ConjClasses.mk a then
    let k : ConjClassType a := ⟨g, hg⟩
    LinearMap.single ℂ (fun _ : ConjClassType a ↦ U) k ∘ₗ
      ((induceScalar ω a k x : ℂ) • (ρ (centralizerPart a k x)).toLinearMap) ∘ₗ
      LinearMap.proj (k.conj x)
  else 0

section InduceBasisOp

variable {a : G} {U : Type} [AddCommGroup U] [Module ℂ U] {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}

/-- For `k ∈ K`, the operator of `δ_k x̄` sends `f` to the function supported at `k` with value
`α(k, x) • ρ(c) (f (x⁻¹kx))`. -/
private lemma induceBasisOp_apply (k : ConjClassType a) (x : G) (f : ConjClassType a → U) :
    induceBasisOp ω a ρ k.val x f =
      Pi.single k ((induceScalar ω a k x : ℂ) • ρ (centralizerPart a k x) (f (k.conj x))) := by
  simp [induceBasisOp, k.property]

/-- For `g ∉ K`, the operator of `δ_g x̄` is `0`. -/
private lemma induceBasisOp_of_not_mem {g : G} (hg : ConjClasses.mk g ≠ ConjClasses.mk a)
    (x : G) : induceBasisOp ω a ρ g x = 0 :=
  dite_eq_right hg

/-- The image of `δ_g x̄` is supported at `g`. -/
private lemma induceBasisOp_apply_of_ne (g x : G) (f : ConjClassType a → U)
    (j : ConjClassType a) (hj : j.val ≠ g) : induceBasisOp ω a ρ g x f j = 0 := by
  by_cases hg : ConjClasses.mk g = ConjClasses.mk a
  · exact (congrFun (induceBasisOp_apply ⟨g, hg⟩ x f) j).trans
      (Pi.single_eq_of_ne (fun h ↦ hj (congrArg Subtype.val h)) _)
  · rw [induceBasisOp_of_not_mem hg]; rfl

/-- `δ_k ē` acts on `K → U` as the projection onto the functions supported at `k`. -/
private lemma induceBasisOp_one_apply (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (k : ConjClassType a) (f : ConjClassType a → U) :
    induceBasisOp ω a ρ k.val 1 f = Pi.single k (f k) := by
  rw [induceBasisOp_apply, induceScalar_one, centralizerPart_one, hρ.map_one,
    ConjClassType.conj_one, Units.val_one, one_smul]
  rfl

/-- The operators `induceBasisOp` satisfy `∑_g δ_g ē = 1`. -/
private lemma sum_induceBasisOp_one (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) :
    ∑ g : G, induceBasisOp ω a ρ g 1 = 1 := by
  refine LinearMap.ext fun f ↦ funext fun k ↦ ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_single k.val
    (fun g _ hg ↦ induceBasisOp_apply_of_ne g 1 f k (Ne.symm hg))
    (fun h ↦ absurd (Finset.mem_univ _) h), induceBasisOp_one_apply hρ, Pi.single_eq_same]
  rfl

/-- The operators `induceBasisOp` satisfy the multiplication rule of `D^ω G`:
`δ_g x̄ · δ_h ȳ = θ_g(x, y) δ_g (xy)̄` if `g = x h x⁻¹`, and `0` otherwise. -/
private lemma induceBasisOp_mul (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (g x h y : G) :
    induceBasisOp ω a ρ g x * induceBasisOp ω a ρ h y =
      if g = x * h * x⁻¹ then (theta ω g x y : ℂ) • induceBasisOp ω a ρ g (x * y) else 0 := by
  by_cases hg : ConjClasses.mk g = ConjClasses.mk a
  swap
  · rw [induceBasisOp_of_not_mem hg, induceBasisOp_of_not_mem hg, zero_mul, smul_zero, ite_self]
  obtain ⟨k, rfl⟩ : ∃ k : ConjClassType a, k.val = g := ⟨⟨g, hg⟩, rfl⟩
  refine LinearMap.ext fun f ↦ ?_
  rw [mul_apply_eq_comp, induceBasisOp_apply]
  by_cases hh : h = (k.conj x).val
  · -- Both sides are supported at `k`; compare the scalars with `induceScalar_mul`.
    subst hh
    have hα := congrArg Units.val (induceScalar_mul ω a k x y)
    simp only [Units.val_mul, mul_assoc] at hα
    rw [ite_eq_left (by rw [ConjClassType.conj_val]; group), LinearMap.smul_apply,
      induceBasisOp_apply, induceBasisOp_apply, Pi.single_eq_same, map_smul, hρ.mul_apply,
      ConjClassType.conj_mul, centralizerPart_mul, thetaOnCentralizer_apply, ← Pi.single_smul]
    simp only [smul_smul]
    rw [hα]
  · -- `δ_h ȳ f` vanishes at `x⁻¹kx ≠ h`, and `k ≠ x h x⁻¹`.
    rw [induceBasisOp_apply_of_ne h y f (k.conj x) (Ne.symm hh), map_zero, smul_zero,
      Pi.single_zero, ite_eq_right fun hk ↦ hh (by rw [ConjClassType.conj_val, hk]; group)]
    rfl

end InduceBasisOp

/-- **The induced module** (Section 2.3.1): for a finite-dimensional `θ_a`-projective
representation `(U, ρ)` of `C(a)`, the space of functions `K → U` on the conjugacy class `K` of
`a`, on which `δ_k x̄` sends `f` to the function supported at `k` with value
`θ_k(x, r_{x⁻¹kx}) θ_k(r_k, c)⁻¹ • ρ(c) (f (x⁻¹kx))`, where `c = r_k⁻¹ x r_{x⁻¹kx} ∈ C(a)`,
and `δ_g x̄` acts by `0` for `g ∉ K`. -/
abbrev induceFromCentralizer (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) : RepDouble G ω where
  carrier := ConjClassType a → U
  action := TwistedDouble.algHomOfBasis (induceBasisOp ω a ρ)
    (by exact sum_induceBasisOp_one hρ) (by exact induceBasisOp_mul hρ)

/-- `δ_g x̄` acts on the induced module by `induceBasisOp ω a ρ g x`. -/
theorem induceFromCentralizer_action_basis (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) (g x : G) :
    (induceFromCentralizer ω a hρ).action (basis g x) = induceBasisOp ω a ρ g x :=
  TwistedDouble.algHomOfBasis_basis _ _ _ g x

section InduceAPI

variable {a : G} {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {ρ : Centralizer a → (U ≃ₗ[ℂ] U)} (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)

/-- The action of `δ_k x̄` on the induced module, for `k` in the conjugacy class of `a`. -/
private lemma induce_action_basis_apply (k : ConjClassType a) (x : G)
    (f : ConjClassType a → U) :
    (induceFromCentralizer ω a hρ).action (basis k.val x) f =
      Pi.single k ((induceScalar ω a k x : ℂ) • ρ (centralizerPart a k x) (f (k.conj x))) := by
  rw [induceFromCentralizer_action_basis, induceBasisOp_apply]

/-- On functions supported at `a`, the element `δ_a c̄` with `c ∈ C(a)` acts by `ρ(c)`. -/
private lemma induce_action_basis_single_self (c : Centralizer a) (u : U) :
    (induceFromCentralizer ω a hρ).action (basis a c.val) (Pi.single ⟨a, rfl⟩ u) =
      Pi.single ⟨a, rfl⟩ (ρ c u) := by
  have h := induce_action_basis_apply hρ ⟨a, rfl⟩ c.val (Pi.single ⟨a, rfl⟩ u)
  rwa [induceScalar_self, centralizerPart_self, ConjClassType.conj_centralizer,
    Pi.single_eq_same, Units.val_one, one_smul] at h

end InduceAPI

/-- On the induced module `K → U`, the projection `ρ(δ_g ē)` restricts a function to `{g}` if
`g ∈ K`, and is `0` otherwise. So `(K → U)_g` is the copy of `U` at `g`. -/
theorem induceFromCentralizer_proj (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    (g : G) (f : ConjClassType a → U) :
    (induceFromCentralizer ω a hρ).proj g f =
      if hg : ConjClasses.mk g = ConjClasses.mk a then Pi.single ⟨g, hg⟩ (f ⟨g, hg⟩) else 0 := by
  rw [RepDouble.proj_def, induceFromCentralizer_action_basis]
  split_ifs with hg
  · exact induceBasisOp_one_apply hρ ⟨g, hg⟩ f
  · rw [induceBasisOp_of_not_mem hg]; rfl

/-- The induced module from `C(a)` lives over the conjugacy class of `a`: `e_K` acts on it as
the identity if `a ∈ K`, and as `0` otherwise. -/
theorem induceFromCentralizer_classIdempotent (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) (K : ConjClasses G) :
    (induceFromCentralizer ω a hρ).action (classIdempotent ω K) =
      if K = ConjClasses.mk a then LinearMap.id else 0 := by
  refine LinearMap.ext fun f ↦ funext fun k ↦ ?_
  unfold classIdempotent
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  by_cases hK : K = ConjClasses.mk a
  · subst hK
    rw [ite_eq_left rfl, Finset.sum_eq_single k.val]
    · rw [← RepDouble.proj_def, induceFromCentralizer_proj, dite_eq_left k.property,
        Pi.single_eq_same]
      rfl
    · intro g _ hgk
      rw [← RepDouble.proj_def, induceFromCentralizer_proj]
      split_ifs with hg
      · exact Pi.single_eq_of_ne (fun h ↦ hgk (congrArg Subtype.val h).symm) _
      · rfl
    · intro hm
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k.val, k.property⟩) hm
  · rw [ite_eq_right hK]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hne : ConjClasses.mk g ≠ ConjClasses.mk a := by
      rw [(Finset.mem_filter.mp hg).right]; exact hK
    rw [← RepDouble.proj_def, induceFromCentralizer_proj, dite_eq_right hne]; rfl

/-- The induced module has dimension `|K| · dim U`, where `K` is the conjugacy class of `a`. -/
theorem finrank_induceFromCentralizer (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) :
    Module.finrank ℂ (induceFromCentralizer ω a hρ).carrier =
      Fintype.card (ConjClassType a) * Module.finrank ℂ U := by
  -- The underlying space of the induced module is the function space `ConjClassType a → U`.
  change Module.finrank ℂ (ConjClassType a → U) = _
  simp [Module.finrank_pi_fintype]

/-! ### Restriction and induction are mutually inverse -/

/-- **Restriction after induction**: for the induced module `K → U`, the space `(K → U)_a` is
the copy of `U` at `a`, and `C(a)` acts on it through `ρ`. -/
def resInduceEquiv (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) :
    TauCeti.ProjectiveLinearEquiv ρ (resToCentralizer (induceFromCentralizer ω a hρ) a) where
  toLinearEquiv :=
    { toFun := fun u ↦
        ⟨Pi.single ⟨a, rfl⟩ u, ⟨Pi.single ⟨a, rfl⟩ u, by
          rw [induceFromCentralizer_proj, dite_eq_left rfl, Pi.single_eq_same]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (Pi.single_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (Pi.single_smul _ _ _)
      invFun := fun f ↦ f.val ⟨a, rfl⟩
      left_inv := fun u ↦ by simp
      right_inv := by
        rintro ⟨_, ⟨g, rfl⟩⟩
        refine Subtype.ext ?_
        -- Unfold the two maps: the claim is that `ρ(δ_a ē) g` is supported at `a`.
        change Pi.single (⟨a, rfl⟩ : ConjClassType a)
            (((induceFromCentralizer ω a hρ).proj a g) ⟨a, rfl⟩) =
          (induceFromCentralizer ω a hρ).proj a g
        rw [induceFromCentralizer_proj, dite_eq_left rfl, Pi.single_eq_same] }
  map_apply' c u := Subtype.ext (induce_action_basis_single_self hρ c u).symm

section BlockIsoInduce

variable (V : RepDouble G ω) (a : G)

/-- `δ_k r̄_k · (δ_a (r_k⁻¹)̄ · v) = θ_a(r_k⁻¹, r_k) • ρ(δ_k ē) v`. -/
private lemma action_conjRep_action_inv (k : ConjClassType a) (v : V.carrier) :
    V.action (basis k.val (conjRep a k)) (V.action (basis a (conjRep a k)⁻¹) v) =
      (theta ω a (conjRep a k)⁻¹ (conjRep a k) : ℂ) • V.proj k.val v := by
  have hθ : theta ω a (conjRep a k)⁻¹ (conjRep a k) =
      theta ω k.val (conjRep a k) (conjRep a k)⁻¹ := by
    have h := theta_conj_inv_self ω k.val (conjRep a k)
    rwa [conjRep_inv_conj a k] at h
  rw [RepDouble.action_basis_basis, ite_eq_left (conjRep_conj a k).symm, mul_inv_cancel, hθ,
    RepDouble.proj_def]

/-- `δ_a (r_k⁻¹)̄ · (δ_j r̄_j · v) = θ_a(r_k⁻¹, r_k) • ρ(δ_a ē) v` if `j = k`, and `0`
otherwise. -/
private lemma action_inv_action_conjRep (k j : ConjClassType a) (v : V.carrier) :
    V.action (basis a (conjRep a k)⁻¹) (V.action (basis j.val (conjRep a j)) v) =
      if j = k then (theta ω a (conjRep a k)⁻¹ (conjRep a k) : ℂ) • V.proj a v else 0 := by
  rw [RepDouble.action_basis_basis]
  obtain rfl | hjk := eq_or_ne j k
  · rw [ite_eq_left rfl, ite_eq_left (by rw [inv_inv, conjRep_inv_conj]), inv_mul_cancel,
      RepDouble.proj_def]
  · rw [ite_eq_right hjk, ite_eq_right fun h ↦ hjk (Subtype.ext ?_)]
    calc j.val = conjRep a k * ((conjRep a k)⁻¹ * j.val * (conjRep a k)⁻¹⁻¹) *
          (conjRep a k)⁻¹ := by group
      _ = k.val := by rw [← h, conjRep_conj]

/-- `∑_{k ∈ K} ρ(δ_k ē) = ρ(e_K)` for the conjugacy class `K` of `a`. -/
private lemma sum_proj_conjClass (v : V.carrier) :
    ∑ k : ConjClassType a, V.proj k.val v = V.action (classIdempotent ω (ConjClasses.mk a)) v := by
  unfold classIdempotent
  rw [map_sum, LinearMap.sum_apply]
  simp only [← RepDouble.proj_def]
  exact (Finset.sum_subtype (Finset.univ.filter fun g ↦ ConjClasses.mk g = ConjClasses.mk a)
    (fun g ↦ by simp) fun g ↦ V.proj g v).symm

/-- The linear map `Ind(V_a) → V`, `f ↦ ∑_{k ∈ K} δ_k r̄_k · f(k)`. -/
private def blockIsoInduceBwdLin : (ConjClassType a → resSpace V a) →ₗ[ℂ] V.carrier :=
  ∑ k : ConjClassType a, V.action (basis k.val (conjRep a k)) ∘ₗ
    (LinearMap.range (V.proj a)).subtype ∘ₗ LinearMap.proj k

/-- The defining formula of `blockIsoInduceBwdLin`. -/
private lemma blockIsoInduceBwdLin_apply (f : ConjClassType a → resSpace V a) :
    blockIsoInduceBwdLin V a f =
      ∑ k : ConjClassType a, V.action (basis k.val (conjRep a k)) (f k).val := by
  simp [blockIsoInduceBwdLin, LinearMap.sum_apply]

/-- On a function supported at `k` with value `w ∈ V_a`, the map is `δ_k r̄_k · w`. -/
private lemma blockIsoInduceBwdLin_single (k : ConjClassType a) (w : resSpace V a) :
    blockIsoInduceBwdLin V a (Pi.single k w) = V.action (basis k.val (conjRep a k)) w.val := by
  rw [blockIsoInduceBwdLin_apply, Finset.sum_eq_single k
    (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, ZeroMemClass.coe_zero, map_zero])
    (fun h ↦ absurd (Finset.mem_univ k) h), Pi.single_eq_same]

/-- `δ_g x̄ · ∑_j δ_j r̄_j · f(j) = θ_k(x, r_{x⁻¹kx}) • δ_k (x r_{x⁻¹kx})̄ · f(x⁻¹kx)` for
`g = k ∈ K`: only the summand `j = x⁻¹kx` survives. -/
private lemma action_basis_blockIsoInduceBwdLin (k : ConjClassType a) (x : G)
    (f : ConjClassType a → resSpace V a) :
    V.action (basis k.val x) (blockIsoInduceBwdLin V a f) =
      (theta ω k.val x (conjRep a (k.conj x)) : ℂ) •
        V.action (basis k.val (x * conjRep a (k.conj x))) (f (k.conj x)).val := by
  rw [blockIsoInduceBwdLin_apply, map_sum, Finset.sum_eq_single (k.conj x)
    (fun j _ hj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h),
    RepDouble.action_basis_basis, ite_eq_left (by rw [ConjClassType.conj_val]; group)]
  rw [RepDouble.action_basis_basis, ite_eq_right fun h ↦ hj (Subtype.ext ?_)]
  rw [ConjClassType.conj_val, h]; group

/-- The morphism `Ind(V_a) → V`, `f ↦ ∑_{k ∈ K} δ_k r̄_k · f(k)`. -/
private def blockIsoInduceBwd :
    induceFromCentralizer ω a (resToCentralizer_isProjRep V a) ⟶ V :=
  RepDouble.homOfBasis (blockIsoInduceBwdLin V a) fun g x f ↦ by
    by_cases hg : ConjClasses.mk g = ConjClasses.mk a
    · -- For `g = k ∈ K` both sides are `θ_k(x, r_{x⁻¹kx}) • δ_k (x r_{x⁻¹kx})̄ · f(x⁻¹kx)`.
      obtain ⟨k, rfl⟩ : ∃ k : ConjClassType a, k.val = g := ⟨⟨g, hg⟩, rfl⟩
      have hrc : conjRep a k * (centralizerPart a k x).val = x * conjRep a (k.conj x) := by
        simp [mul_assoc]
      have hα := congrArg Units.val (induceScalar_mul_theta ω a k x)
      rw [Units.val_mul] at hα
      rw [induce_action_basis_apply, blockIsoInduceBwdLin_single,
        action_basis_blockIsoInduceBwdLin, Submodule.coe_smul_of_tower,
        resToCentralizer_apply_val, map_smul, RepDouble.action_basis_basis,
        ite_eq_left (conjRep_conj a k).symm, smul_smul, hα, hrc]
    · -- For `g ∉ K` the left-hand side is `0`, and so is each `δ_g x̄ · δ_j r̄_j`.
      rw [induceFromCentralizer_action_basis, induceBasisOp_of_not_mem hg, LinearMap.zero_apply,
        map_zero, blockIsoInduceBwdLin_apply, map_sum]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      rw [RepDouble.action_basis_basis, ite_eq_right fun h ↦ hg ?_]
      rw [← j.property, h]
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x⁻¹, by group⟩)

/-- The underlying linear map of `blockIsoInduceBwd` is `blockIsoInduceBwdLin`. -/
private lemma blockIsoInduceBwd_hom :
    (blockIsoInduceBwd V a).hom = blockIsoInduceBwdLin V a :=
  RepDouble.homOfBasis_hom _ _

/-- The linear map `V → Ind(V_a)`, `v ↦ (k ↦ θ_a(r_k⁻¹, r_k)⁻¹ • δ_a (r_k⁻¹)̄ · v)`. -/
private def blockIsoInduceFwd : V.carrier →ₗ[ℂ] (ConjClassType a → resSpace V a) :=
  LinearMap.pi fun k ↦
    (((theta ω a (conjRep a k)⁻¹ (conjRep a k))⁻¹ : ℂ) •
      V.action (basis a (conjRep a k)⁻¹)).codRestrict (LinearMap.range (V.proj a)) fun v ↦
        Submodule.smul_mem _ _ ⟨_, V.proj_action_basis_same a (conjRep a k)⁻¹ v⟩

/-- The defining formula of `blockIsoInduceFwd`. -/
private lemma blockIsoInduceFwd_apply_val (v : V.carrier) (k : ConjClassType a) :
    (blockIsoInduceFwd V a v k).val =
      ((theta ω a (conjRep a k)⁻¹ (conjRep a k))⁻¹ : ℂ) •
        V.action (basis a (conjRep a k)⁻¹) v := by
  rfl

/-- **A module over `D^ω(K, G)` is induced from `V_a`**: if `e_K` acts as the identity on `V`,
where `K` is the conjugacy class of `a`, then `V ≅ Ind(V_a)`. The isomorphism is
`v ↦ (k ↦ θ_a(r_k⁻¹, r_k)⁻¹ • δ_a (r_k⁻¹)̄ · v)`, with inverse `f ↦ ∑_{k ∈ K} δ_k r̄_k · f(k)`:
the operators `δ_k r̄_k : V_a → V_k` are invertible and `V = ⨁_{k ∈ K} V_k`. -/
def blockIsoInduce (V : RepDouble G ω) (a : G)
    (hsupp : V.action (classIdempotent ω (ConjClasses.mk a)) = LinearMap.id) :
    V ≅ induceFromCentralizer ω a (resToCentralizer_isProjRep V a) := by
  have hθ : ∀ k : ConjClassType a, (theta ω a (conjRep a k)⁻¹ (conjRep a k) : ℂ) ≠ 0 :=
    fun k ↦ (theta ω a (conjRep a k)⁻¹ (conjRep a k)).ne_zero
  refine (RepDouble.isoOfLinearInverse (blockIsoInduceBwd V a) (blockIsoInduceFwd V a)
    (LinearMap.ext fun f ↦ funext fun k ↦ Subtype.ext ?_) (LinearMap.ext fun v ↦ ?_)).symm
  · -- The `k`-th component of `∑_j δ_j r̄_j · f(j)` is `f(k)`.
    have hf : V.proj a (f k).val = (f k).val := proj_resSpace V a (f k)
    rw [LinearMap.comp_apply, LinearMap.id_apply, blockIsoInduceBwd_hom,
      blockIsoInduceFwd_apply_val, blockIsoInduceBwdLin_apply, map_sum]
    simp only [action_inv_action_conjRep, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [smul_smul, inv_mul_cancel₀ (hθ k), one_smul, hf]
  · -- `∑_k δ_k r̄_k · (θ_a(r_k⁻¹, r_k)⁻¹ • δ_a (r_k⁻¹)̄ · v) = ∑_k ρ(δ_k ē) v = ρ(e_K) v = v`.
    rw [LinearMap.comp_apply, LinearMap.id_apply, blockIsoInduceBwd_hom,
      blockIsoInduceBwdLin_apply]
    simp only [blockIsoInduceFwd_apply_val, map_smul, action_conjRep_action_inv, smul_smul,
      inv_mul_cancel₀ (hθ _), one_smul]
    rw [sum_proj_conjClass, hsupp]; rfl

end BlockIsoInduce

/-! ### Functoriality of induction and restriction -/

/-- Induction on morphisms: a linear map `φ : U₁ → U₂` intertwining `θ_a`-projective
representations of `C(a)` induces the morphism `f ↦ φ ∘ f` between the induced modules. -/
def induceMap (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ₁ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ρ₂ : Centralizer a → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ₁ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₁)
    (hρ₂ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₂)
    (φ : U₁ →ₗ[ℂ] U₂) (hφ : ∀ c : Centralizer a, ∀ u : U₁, φ (ρ₁ c u) = ρ₂ c (φ u)) :
    induceFromCentralizer ω a hρ₁ ⟶ induceFromCentralizer ω a hρ₂ :=
  RepDouble.homOfBasis (LinearMap.pi fun k ↦ φ ∘ₗ LinearMap.proj k) fun g x f ↦ by
    by_cases hg : ConjClasses.mk g = ConjClasses.mk a
    · obtain ⟨k, rfl⟩ : ∃ k : ConjClassType a, k.val = g := ⟨⟨g, hg⟩, rfl⟩
      rw [induce_action_basis_apply, induce_action_basis_apply]
      funext j
      obtain rfl | hj := eq_or_ne j k
      · simp [hφ]
      · simp [Pi.single_eq_of_ne hj]
    · rw [induceFromCentralizer_action_basis, induceFromCentralizer_action_basis,
        induceBasisOp_of_not_mem hg, induceBasisOp_of_not_mem hg, LinearMap.zero_apply, map_zero,
        LinearMap.zero_apply]

/-- `induceMap ω a hρ₁ hρ₂ φ hφ` sends `f` to `φ ∘ f`. -/
private lemma induceMap_hom_apply (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ₁ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ρ₂ : Centralizer a → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ₁ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₁)
    (hρ₂ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₂)
    (φ : U₁ →ₗ[ℂ] U₂) (hφ : ∀ c : Centralizer a, ∀ u : U₁, φ (ρ₁ c u) = ρ₂ c (φ u))
    (f : ConjClassType a → U₁) (k : ConjClassType a) :
    (induceMap ω a hρ₁ hρ₂ φ hφ).hom f k = φ (f k) := by
  rw [induceMap, RepDouble.homOfBasis_hom]; rfl

/-- Induction sends equivalent `θ_a`-projective representations of `C(a)` to isomorphic
`D^ω G`-modules. -/
def induceIso (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ₁ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ρ₂ : Centralizer a → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ₁ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₁)
    (hρ₂ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₂)
    (e : TauCeti.ProjectiveLinearEquiv ρ₁ ρ₂) :
    induceFromCentralizer ω a hρ₁ ≅ induceFromCentralizer ω a hρ₂ :=
  RepDouble.isoOfLinearInverse
    (induceMap ω a hρ₁ hρ₂ e.toLinearEquiv.toLinearMap fun c u ↦ e.map_apply' c u)
    (LinearMap.pi fun k ↦ e.toLinearEquiv.symm.toLinearMap ∘ₗ LinearMap.proj k)
    (LinearMap.ext fun f ↦ funext fun k ↦ by
      rw [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        induceMap_hom_apply]
      exact e.toLinearEquiv.symm_apply_apply (f k))
    (LinearMap.ext fun f ↦ funext fun k ↦ by
      rw [LinearMap.comp_apply, induceMap_hom_apply]
      exact e.toLinearEquiv.apply_symm_apply (f k))

/-- Restriction sends isomorphic `D^ω G`-modules to equivalent `θ_a`-projective representations
of `C(a)`: an isomorphism `V ≅ W` maps `V_a` onto `W_a` and commutes with every `δ_a c̄`. -/
def resIso {V W : RepDouble G ω} (e : V ≅ W) (a : G) :
    TauCeti.ProjectiveLinearEquiv (resToCentralizer V a) (resToCentralizer W a) where
  toLinearEquiv :=
    { toFun := fun v ↦ ⟨e.hom.hom v.val, by
        rcases v.property with ⟨x, hx⟩
        exact ⟨e.hom.hom x, by rw [← RepDouble.hom_comm_proj, hx]⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _)
      invFun := fun w ↦ ⟨e.inv.hom w.val, by
        rcases w.property with ⟨y, hy⟩
        exact ⟨e.inv.hom y, by rw [← RepDouble.hom_comm_proj, hy]⟩⟩
      left_inv := fun v ↦ Subtype.ext (congrArg (fun m : V ⟶ V ↦ m.hom v.val) e.hom_inv_id)
      right_inv := fun w ↦ Subtype.ext (congrArg (fun m : W ⟶ W ↦ m.hom w.val) e.inv_hom_id) }
  map_apply' c v := Subtype.ext (RepDouble.hom_comm_apply e.hom (basis a c.val) v.val)

/-- **Induction reflects isomorphism**: two modules induced from `C(a)` are isomorphic if and only
if the `θ_a`-projective representations they are induced from are equivalent. -/
theorem induce_iso_iff_equiv (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ₁ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ρ₂ : Centralizer a → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ₁ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₁)
    (hρ₂ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₂) :
    Nonempty (induceFromCentralizer ω a hρ₁ ≅ induceFromCentralizer ω a hρ₂) ↔
      Nonempty (TauCeti.ProjectiveLinearEquiv ρ₁ ρ₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨((resInduceEquiv ω a hρ₁).trans (resIso e a)).trans (resInduceEquiv ω a hρ₂).symm⟩,
   fun ⟨e⟩ ↦ ⟨induceIso ω a hρ₁ hρ₂ e⟩⟩

/-- Modules induced from different conjugacy classes are not isomorphic (for `U₁ ≠ 0`): `e_K`
for the class `K` of `a` fixes the first and kills the second. -/
theorem not_iso_induce_of_ne_conjClass (ω : NormalizedThreeCocycle G ℂ) {a b : G}
    (hne : ConjClasses.mk a ≠ ConjClasses.mk b)
    {U₁ U₂ : Type} [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁] [Nontrivial U₁]
    [AddCommGroup U₂] [Module ℂ U₂] [FiniteDimensional ℂ U₂]
    {ρ₁ : Centralizer a → (U₁ ≃ₗ[ℂ] U₁)} {ρ₂ : Centralizer b → (U₂ ≃ₗ[ℂ] U₂)}
    (hρ₁ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ₁)
    (hρ₂ : IsBetaProjectiveRep (thetaOnCentralizer ω b) ρ₂) :
    IsEmpty (induceFromCentralizer ω a hρ₁ ≅ induceFromCentralizer ω b hρ₂) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : U₁)
  let f : (induceFromCentralizer ω a hρ₁).carrier := Pi.single ⟨a, rfl⟩ u
  have h₁ : (induceFromCentralizer ω a hρ₁).action (classIdempotent ω (ConjClasses.mk a)) f =
      f := by
    rw [induceFromCentralizer_classIdempotent, ite_eq_left rfl]; rfl
  have h₂ : e.hom.hom f = 0 := by
    rw [← h₁, RepDouble.hom_comm_apply e.hom, induceFromCentralizer_classIdempotent,
      ite_eq_right hne]
    rfl
  have h₃ : f = 0 :=
    ((isIso_iff_bijective e.hom).mp inferInstance).injective (h₂.trans (map_zero _).symm)
  exact hu ((Pi.single_eq_same _ _).symm.trans (congrFun h₃ ⟨a, rfl⟩))

/-! ### Simple induced modules -/

section Simple

variable {a : G} {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {ρ : Centralizer a → (U ≃ₗ[ℂ] U)} (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)

/-- If the induced module is simple then `ρ` is irreducible: a `C(a)`-stable subspace `M ⊆ U`
induces a submodule of the induced module, which is `0` or everything. -/
private lemma isIrreducible_of_simple_induce (hS : Simple (induceFromCentralizer ω a hρ)) :
    TauCeti.IsIrreducibleProjectiveRep ρ := by
  have hnt : Nontrivial U := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact Simple.not_isZero (induceFromCentralizer ω a hρ)
      ((isZero_iff_subsingleton _).mpr (inferInstanceAs (Subsingleton (ConjClassType a → U))))
  rw [TauCeti.isIrreducibleProjectiveRep_def]
  refine ⟨hnt, fun M hM ↦ ?_⟩
  let i : induceFromCentralizer ω a (hρ.subrep hM) ⟶ induceFromCentralizer ω a hρ :=
    induceMap ω a (hρ.subrep hM) hρ M.subtype
      fun c m ↦ TauCeti.coe_projectiveSubrep_apply hρ hM c m
  have hi : ∀ (f : ConjClassType a → M) (k : ConjClassType a), i.hom f k = (f k).val :=
    induceMap_hom_apply ω a (hρ.subrep hM) hρ M.subtype _
  have : Mono i := (mono_iff_injective i).mpr fun f₁ f₂ h ↦
    funext fun k ↦ Subtype.ext (by rw [← hi, ← hi, h])
  by_cases hi0 : i = 0
  · -- `M = 0`: every `m ∈ M` is the value at `a` of `i (δ_a ⊗ m) = 0`.
    refine Or.inl ((Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_)
    have h := hi (Pi.single ⟨a, rfl⟩ ⟨m, hm⟩) ⟨a, rfl⟩
    rw [Pi.single_eq_same, hi0] at h
    exact h.symm
  · -- `M = U`: `i` is an isomorphism, so `δ_a ⊗ u` is in its image for every `u ∈ U`.
    have : IsIso i := (Simple.mono_isIso_iff_nonzero i).mpr hi0
    refine Or.inr ((Submodule.eq_top_iff' ).mpr fun u ↦ ?_)
    obtain ⟨f, hf⟩ := ((isIso_iff_bijective i).mp inferInstance).surjective
      (Pi.single ⟨a, rfl⟩ u)
    have h := hi f ⟨a, rfl⟩
    rw [hf, Pi.single_eq_same] at h
    exact h ▸ (f ⟨a, rfl⟩).property

/-- The component at `a` of a morphism `f : W ⟶ Ind(U)`, as a linear map `W_a → U`. -/
private def homResInduce {W : RepDouble G ω} (f : W ⟶ induceFromCentralizer ω a hρ) :
    resSpace W a →ₗ[ℂ] U :=
  LinearMap.proj (⟨a, rfl⟩ : ConjClassType a) ∘ₗ f.hom ∘ₗ (LinearMap.range (W.proj a)).subtype

/-- On `W_a`, a morphism `f : W ⟶ Ind(U)` takes values in the functions supported at `a`. -/
private lemma hom_eq_single_homResInduce {W : RepDouble G ω}
    (f : W ⟶ induceFromCentralizer ω a hρ) (v : resSpace W a) :
    f.hom v.val = Pi.single ⟨a, rfl⟩ (homResInduce hρ f v) := by
  rw [← proj_resSpace W a v, RepDouble.hom_comm_proj, induceFromCentralizer_proj,
    dite_eq_left rfl]
  rfl

/-- `homResInduce hρ f` intertwines the action of `C(a)` on `W_a` with `ρ`. -/
private lemma homResInduce_comm {W : RepDouble G ω} (f : W ⟶ induceFromCentralizer ω a hρ)
    (c : Centralizer a) (v : resSpace W a) :
    homResInduce hρ f (resToCentralizer W a c v) = ρ c (homResInduce hρ f v) := by
  have h : f.hom (resToCentralizer W a c v).val =
      Pi.single ⟨a, rfl⟩ (ρ c (homResInduce hρ f v)) := by
    rw [resToCentralizer_apply_val, RepDouble.hom_comm_apply f, hom_eq_single_homResInduce,
      induce_action_basis_single_self]
  exact (congrFun h ⟨a, rfl⟩).trans (Pi.single_eq_same _ _)

/-- If `f` is injective then so is its component `W_a → U`. -/
private lemma homResInduce_injective {W : RepDouble G ω}
    (f : W ⟶ induceFromCentralizer ω a hρ) (hf : Function.Injective f.hom) :
    Function.Injective (homResInduce hρ f) := fun v w h ↦
  Subtype.ext (hf (by rw [hom_eq_single_homResInduce, hom_eq_single_homResInduce, h]))

/-- If `ρ` is irreducible then the induced module is simple. For a nonzero submodule
`f : W ↪ Ind(U)`, the module `W` lives over the class `K` of `a`, so `W ≅ Ind(W_a)`; the
component `W_a → U` of `f` is an injective intertwiner, hence bijective by irreducibility; so
`dim W = |K| dim W_a = |K| dim U` and `f` is surjective. -/
private lemma simple_induce_of_isIrreducible (hirr : TauCeti.IsIrreducibleProjectiveRep ρ) :
    Simple (induceFromCentralizer ω a hρ) := by
  have : Nontrivial U := hirr.nontrivial
  have : Nontrivial (induceFromCentralizer ω a hρ).carrier :=
    (Pi.single_injective (M := fun _ : ConjClassType a ↦ U) ⟨a, rfl⟩).nontrivial
  refine simple_of_surjective_of_mono _ fun {W} f hinj hne ↦ ?_
  have hsupp : W.action (classIdempotent ω (ConjClasses.mk a)) = LinearMap.id :=
    LinearMap.ext fun w ↦ hinj <| by
      rw [RepDouble.hom_comm_apply f, induceFromCentralizer_classIdempotent, ite_eq_left rfl]
      rfl
  let e := blockIsoInduce W a hsupp
  let r := homResInduce hρ f
  have hr : Function.Injective r := homResInduce_injective hρ f hinj
  -- The image of `r` is a `C(a)`-stable subspace of `U`.
  have hstable : TauCeti.IsProjectiveSubmodule ρ (LinearMap.range r) := by
    rw [TauCeti.isProjectiveSubmodule_def]
    rintro c _ ⟨v, rfl⟩
    exact ⟨resToCentralizer W a c v, homResInduce_comm hρ f c v⟩
  -- It is not `0`: otherwise `W_a = 0`, so `W ≅ Ind(W_a) = 0` and `f = 0`.
  have hrange : LinearMap.range r ≠ ⊥ := fun hbot ↦ hne <| by
    have : Subsingleton (resSpace W a) :=
      ⟨fun v w ↦ hr (by rw [LinearMap.range_eq_bot.mp hbot]; rfl)⟩
    have : Subsingleton W.carrier :=
      ((isIso_iff_bijective e.hom).mp inferInstance).injective.subsingleton
    exact RepDouble.hom_ext (LinearMap.ext fun w ↦ by rw [Subsingleton.elim w 0, map_zero]; rfl)
  have hsurj : Function.Surjective r :=
    LinearMap.range_eq_top.mp ((hirr.eq_bot_or_eq_top hstable).resolve_left hrange)
  have hdim : Module.finrank ℂ W.carrier =
      Module.finrank ℂ (induceFromCentralizer ω a hρ).carrier := by
    rw [finrank_eq_of_iso e, finrank_induceFromCentralizer, finrank_induceFromCentralizer,
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective r ⟨hr, hsurj⟩)]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj

end Simple

/-- **Simple induced modules** (Section 2.3.1): the module induced from a `θ_a`-projective
representation `ρ` of `C(a)` is simple if and only if `ρ` is irreducible. -/
theorem induce_simple_iff_isIrreducible (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ) :
    Simple (induceFromCentralizer ω a hρ) ↔ TauCeti.IsIrreducibleProjectiveRep ρ :=
  ⟨isIrreducible_of_simple_induce hρ, simple_induce_of_isIrreducible hρ⟩

/-! ### Induction commutes with direct sums -/

/-- **Induction commutes with direct sums**: if `U = ⨁ᵢ Wᵢ` with every `Wᵢ` stable under
`C(a)`, then `Ind(U) ≅ ⨁ᵢ Ind(Wᵢ)`. The isomorphism is the inverse of
`(fᵢ)ᵢ ↦ (k ↦ ∑ᵢ fᵢ(k))`, the sum of the morphisms induced by the inclusions `Wᵢ ⊆ U`. -/
def induceBiproductIso (ω : NormalizedThreeCocycle G ℂ) (a : G)
    {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {ρ : Centralizer a → (U ≃ₗ[ℂ] U)}
    (hρ : IsBetaProjectiveRep (thetaOnCentralizer ω a) ρ)
    {n : ℕ} (W : Fin n → Submodule ℂ U)
    (hW : ∀ i, TauCeti.IsProjectiveSubmodule ρ (W i))
    (hint : DirectSum.IsInternal W) :
    induceFromCentralizer ω a hρ ≅
      ⨁ (fun i : Fin n ↦
        induceFromCentralizer ω a (hρ.subrep (hW i))) := by
  -- The decomposition `U = ⨁ᵢ Wᵢ` as the linear equivalence `(wᵢ)ᵢ ↦ ∑ᵢ wᵢ`.
  let e : (∀ i, W i) ≃ₗ[ℂ] U :=
    (DirectSum.linearEquivFunOnFintype ℂ (Fin n) fun i ↦ W i).symm ≪≫ₗ
      LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hint
  have he : ∀ w : ∀ i, W i, e w = ∑ i, (w i : U) := fun w ↦ by
    conv_lhs => rw [← Finset.univ_sum_single w]
    simp only [e, map_sum, LinearEquiv.trans_apply,
      DirectSum.linearEquivFunOnFintype_symm_single, DirectSum.lof_eq_of]
    exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeLinearMap_of W i (w i)
  -- The morphism `Ind(Wᵢ) ⟶ Ind(U)` induced by the inclusion `Wᵢ ⊆ U`.
  let incl (i : Fin n) : induceFromCentralizer ω a (hρ.subrep (hW i)) ⟶
      induceFromCentralizer ω a hρ :=
    induceMap ω a (hρ.subrep (hW i)) hρ (W i).subtype
      fun c m ↦ TauCeti.coe_projectiveSubrep_apply hρ (hW i) c m
  let sum : RepDouble.biproductObj (fun i : Fin n ↦
      induceFromCentralizer ω a (hρ.subrep (hW i))) ⟶ induceFromCentralizer ω a hρ :=
    { hom := ∑ i : Fin n, (incl i).hom ∘ₗ LinearMap.proj i
      comm := fun x ↦ LinearMap.ext fun f ↦ by
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ RepDouble.hom_comm_apply (incl i) x (f i) }
  have hsum : ∀ (f : ∀ i : Fin n, ConjClassType a → W i) (k : ConjClassType a),
      sum.hom f k = e fun i ↦ f i k := fun f k ↦ by
    have hincl : ∀ i, (incl i).hom (f i) k = (f i k : U) := fun i ↦
      induceMap_hom_apply ω a (hρ.subrep (hW i)) hρ (W i).subtype _ (f i) k
    simp only [sum, he, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Finset.sum_apply, hincl]
  let split : (ConjClassType a → U) →ₗ[ℂ] (∀ i : Fin n, ConjClassType a → W i) :=
    LinearMap.pi fun i ↦ LinearMap.pi fun k ↦
      LinearMap.proj i ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.proj k
  refine (RepDouble.isoOfLinearInverse sum split
    (LinearMap.ext fun f ↦ funext fun i ↦ funext fun k ↦ ?_)
    (LinearMap.ext fun f ↦ funext fun k ↦ ?_)).symm ≪≫ (biproductIsoBiproductObj _).symm
  · -- Unfold `split` to the `i`-th component of `e.symm` at the value of `sum.hom f` at `k`.
    change e.symm (sum.hom f k) i = f i k
    rw [hsum, e.symm_apply_apply]
  · rw [LinearMap.comp_apply, hsum]
    exact e.apply_symm_apply (f k)

end SimpleObjects

end Papers.arxiv_1808_05060
