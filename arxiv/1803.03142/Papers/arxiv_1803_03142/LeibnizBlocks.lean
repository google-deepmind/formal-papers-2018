module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shavkat Ayupov, Karimbergen Kudaybergenov,
   "Local automorphisms on finite-dimensional Lie and Leibniz algebras", arXiv:1803.03142,
   https://arxiv.org/abs/1803.03142. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.LocalMaps
public import PaperLib.Algebra.NonAssociative.Leibniz.Biderivation
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Papers.arxiv_1803_03142.Semidirect

import Mathlib.Tactic.Abel

/-!
# Triangular Block Decomposition on Leibniz Semidirect Products

Formalization of the triangular block decomposition of global and local automorphisms of
`RightLeibnizSemidirect G V` in Ayupov and Kudaybergenov, *Local automorphisms on
finite-dimensional Lie and Leibniz algebras* (`arXiv:1803.03142`, §3, standard Lean axioms).
-/

public section

namespace Papers.arxiv_1803_03142

section BlockDecomposition

section KernelInvariance

variable {R A : Type*} [CommRing R] [RightLeibnizRing A] [RightLeibnizAlgebra R A]

/-- Every automorphism of a right Leibniz algebra preserves its Leibniz kernel. -/
theorem RightLeibnizEquiv.map_mem_leibnizKernel (Φ : RightLeibnizEquiv R A A) {x : A}
    (hx : x ∈ RightLeibnizAlgebra.leibnizKernel R A) :
    Φ x ∈ RightLeibnizAlgebra.leibnizKernel R A := by
  rw [RightLeibnizAlgebra.leibnizKernel_def] at hx
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨y, rfl⟩ := hy
    rw [RightLeibnizEquiv.map_lie]
    exact RightLeibnizAlgebra.lie_self_mem_leibnizKernel (Φ y)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul r _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- An automorphism maps `x` into `leibnizKernel R A` iff `x ∈ leibnizKernel R A`. -/
@[simp]
theorem RightLeibnizEquiv.map_mem_leibnizKernel_iff (Φ : RightLeibnizEquiv R A A) {x : A} :
    Φ x ∈ RightLeibnizAlgebra.leibnizKernel R A ↔
      x ∈ RightLeibnizAlgebra.leibnizKernel R A := by
  refine ⟨fun h ↦ ?_, RightLeibnizEquiv.map_mem_leibnizKernel Φ⟩
  simpa using RightLeibnizEquiv.map_mem_leibnizKernel Φ.symm h

/-- Every local automorphism of a right Leibniz algebra preserves its Leibniz kernel. -/
theorem isLocalAutomorphism_map_mem_leibnizKernel {Δ : A →ₗ[R] A}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism R A Δ) {x : A}
    (hx : x ∈ RightLeibnizAlgebra.leibnizKernel R A) :
    Δ x ∈ RightLeibnizAlgebra.leibnizKernel R A := by
  obtain ⟨Φ, hΦ⟩ := hΔ x
  rw [hΦ]
  exact RightLeibnizEquiv.map_mem_leibnizKernel Φ hx

end KernelInvariance

section SemidirectBlocks

open RightLeibnizSemidirect

section LinearLocalBlocks

variable {R G V : Type*} [CommRing R] [AddCommGroup G] [Module R G]
  [AddCommGroup V] [Module R V]

/-- The Lie-algebra endomorphism block `G →ₗ[R] G` of a linear endomorphism `Δ` of `G ⋉ V`. -/
def localBlockS (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V) :
    G →ₗ[R] G where
  toFun g := (Δ (inl R g)).fst
  map_add' g₁ g₂ := by simp
  map_smul' r g := by simp

/-- The module endomorphism block `V →ₗ[R] V` of a linear endomorphism `Δ` of `G ⋉ V`. -/
def localBlockV (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V) :
    V →ₗ[R] V where
  toFun v := (Δ (inr R v)).snd
  map_add' v₁ v₂ := by simp
  map_smul' r v := by simp

/-- The off-diagonal linear block `G →ₗ[R] V` of a linear endomorphism `Δ` of `G ⋉ V`. -/
def localBlockSV (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V) :
    G →ₗ[R] V where
  toFun g := (Δ (inl R g)).snd
  map_add' g₁ g₂ := by simp
  map_smul' r g := by simp

/-- Definitional evaluation of `localBlockS`. -/
theorem localBlockS_apply (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V)
    (g : G) : localBlockS Δ g = (Δ (inl R g)).fst := by
  rfl

/-- Definitional evaluation of `localBlockV`. -/
theorem localBlockV_apply (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V)
    (v : V) : localBlockV Δ v = (Δ (inr R v)).snd := by
  rfl

/-- Definitional evaluation of `localBlockSV`. -/
theorem localBlockSV_apply (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V)
    (g : G) : localBlockSV Δ g = (Δ (inl R g)).snd := by
  rfl

/-- Action of `Δ` on `inl R g` in terms of `localBlockS` and `localBlockSV`. -/
@[simp]
theorem localBlock_apply_inl
    (Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V) (g : G) :
    Δ (inl R g) = ⟨localBlockS Δ g, localBlockSV Δ g⟩ := by
  ext <;> simp [localBlockS_apply, localBlockSV_apply]

end LinearLocalBlocks

variable {R G V : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]
  [AddCommGroup V] [Module R V] [LieRingModule G V] [LieModule R G V]

private theorem map_inr_fst_eq_zero
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (v : V) : (Φ (inr R v)).fst = 0 := by
  have hv : inr R (G := G) v ∈
      RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) := by
    rw [hker]; exact ⟨v, rfl⟩
  have hmem := RightLeibnizEquiv.map_mem_leibnizKernel Φ hv
  rw [hker, mem_range_inr_iff] at hmem
  exact hmem

/-- The Lie-algebra block `G ≃ₗ⁅R⁆ G` induced on `G` by an automorphism of `G ⋉ V` when the
Leibniz kernel coincides with `range (inr R)`. -/
def blockS
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    G ≃ₗ⁅R⁆ G where
  toFun g := (Φ (inl R g)).fst
  invFun g := (Φ.symm (inl R g)).fst
  map_add' g₁ g₂ := by simp
  map_smul' r g := by simp
  map_lie' {g₁ g₂} := by
    change (Φ (inl R ⁅g₁, g₂⁆)).fst = ⁅(Φ (inl R g₁)).fst, (Φ (inl R g₂)).fst⁆
    rw [← inl_lie R g₁ g₂, RightLeibnizEquiv.map_lie, bracket_fst]
  left_inv g := by
    have h1 := inl_fst_add_inr_snd R (Φ (inl R g))
    have h2 := congrArg (fun x ↦ (Φ.symm x).fst) h1
    simpa [map_inr_fst_eq_zero hker Φ.symm] using h2
  right_inv g := by
    have h1 := inl_fst_add_inr_snd R (Φ.symm (inl R g))
    have h2 := congrArg (fun x ↦ (Φ x).fst) h1
    simpa [map_inr_fst_eq_zero hker Φ] using h2

/-- The module block `V ≃ₗ[R] V` induced on `V` by an automorphism of `G ⋉ V` when the
Leibniz kernel coincides with `range (inr R)`. -/
def blockV
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    V ≃ₗ[R] V where
  toFun v := (Φ (inr R v)).snd
  invFun v := (Φ.symm (inr R v)).snd
  map_add' v₁ v₂ := by simp
  map_smul' r v := by simp
  left_inv v := by
    have h1 : inr R (G := G) (Φ (inr R v)).snd = Φ (inr R v) := by
      ext <;> simp [map_inr_fst_eq_zero hker Φ]
    have h2 := congrArg (fun x ↦ (Φ.symm x).snd) h1
    simpa using h2
  right_inv v := by
    have h1 : inr R (G := G) (Φ.symm (inr R v)).snd = Φ.symm (inr R v) := by
      ext <;> simp [map_inr_fst_eq_zero hker Φ.symm]
    have h2 := congrArg (fun x ↦ (Φ x).snd) h1
    simpa using h2

/-- The off-diagonal linear block `G →ₗ[R] V` of an automorphism of `G ⋉ V`. -/
def blockSV
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    G →ₗ[R] V where
  toFun g := (Φ (inl R g)).snd
  map_add' g₁ g₂ := by simp
  map_smul' r g := by simp

/-- Definitional evaluation of `blockS`. -/
theorem blockS_apply
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) : blockS hker Φ g = (Φ (inl R g)).fst := by
  rfl

/-- Definitional evaluation of `blockV`. -/
theorem blockV_apply
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (v : V) : blockV hker Φ v = (Φ (inr R v)).snd := by
  rfl

/-- Definitional evaluation of `blockSV`. -/
theorem blockSV_apply
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) : blockSV Φ g = (Φ (inl R g)).snd := by
  rfl

/-- Action of `Φ` on `inl R g` in terms of `blockS` and `blockSV`. -/
@[simp]
theorem apply_inl_eq_block
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) : Φ (inl R g) = ⟨blockS hker Φ g, blockSV Φ g⟩ := by
  ext <;> simp [blockS_apply, blockSV_apply]

/-- Action of `Φ` on `inr R v` in terms of `blockV`. -/
@[simp]
theorem apply_inr_eq_block
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (v : V) : Φ (inr R v) = inr R (blockV hker Φ v) := by
  ext <;> simp [map_inr_fst_eq_zero hker Φ v, blockV_apply]

/-- Triangular block formula for `Φ ⟨g, v⟩`. -/
@[simp]
theorem apply_mk_eq_block
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) (v : V) : Φ ⟨g, v⟩ = ⟨blockS hker Φ g, blockSV Φ g + blockV hker Φ v⟩ := by
  have hsplit : (⟨g, v⟩ : RightLeibnizSemidirect G V) = inl R g + inr R v := by
    ext <;> simp
  rw [hsplit, map_add, apply_inl_eq_block hker Φ g, apply_inr_eq_block hker Φ v]
  ext <;> simp

/-- Equivariance of `(blockS, blockV)` with respect to the `G`-action on `V`. -/
theorem blockV_lie
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) (v : V) : blockV hker Φ ⁅g, v⁆ = ⁅blockS hker Φ g, blockV hker Φ v⁆ := by
  have h := congrArg (fun x ↦ (Φ x).snd) (inr_lie_inl R (G := G) v g)
  rw [RightLeibnizEquiv.map_lie, apply_inr_eq_block hker Φ, apply_inl_eq_block hker Φ] at h
  have hneg : -blockV hker Φ ⁅g, v⁆ = -⁅blockS hker Φ g, blockV hker Φ v⁆ := by
    simpa [blockV_apply] using h.symm
  exact neg_inj.mp hneg

/-- Derivation-cocycle identity for `blockSV` relative to `blockS`. -/
theorem blockSV_lie
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g₁ g₂ : G) : blockSV Φ ⁅g₁, g₂⁆ = ⁅blockS hker Φ g₁, blockSV Φ g₂⁆ := by
  have hbr : ⁅inl R (V := V) g₂, inl R (V := V) g₁⁆ = -inl R ⁅g₁, g₂⁆ := by
    rw [inl_lie, ← lie_skew, map_neg]
  have h := congrArg (fun x ↦ (Φ x).snd) hbr
  rw [RightLeibnizEquiv.map_lie, map_neg, apply_inl_eq_block hker Φ,
    apply_inl_eq_block hker Φ] at h
  have hneg : -blockSV Φ ⁅g₁, g₂⁆ = -⁅blockS hker Φ g₁, blockSV Φ g₂⁆ := by
    simpa [blockSV_apply] using h.symm
  exact neg_inj.mp hneg

/-- Multiplicativity of `blockS` under `RightLeibnizEquiv.trans`. -/
theorem blockS_trans
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ₁ Φ₂ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    blockS hker (Φ₁.trans Φ₂) = (blockS hker Φ₁).trans (blockS hker Φ₂) := by
  ext g
  rw [LieEquiv.trans_apply, blockS_apply, RightLeibnizEquiv.trans_apply,
    apply_inl_eq_block hker Φ₁, apply_mk_eq_block hker Φ₂, blockS_apply]

/-- Multiplicativity of `blockV` under `RightLeibnizEquiv.trans`. -/
theorem blockV_trans
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ₁ Φ₂ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    blockV hker (Φ₁.trans Φ₂) = (blockV hker Φ₁).trans (blockV hker Φ₂) := by
  ext v
  rw [LinearEquiv.trans_apply, blockV_apply, RightLeibnizEquiv.trans_apply,
    apply_inr_eq_block hker Φ₁, apply_inr_eq_block hker Φ₂, blockV_apply, inr_snd]

/-- Composition law for `blockSV` under `RightLeibnizEquiv.trans`. -/
theorem blockSV_trans
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ₁ Φ₂ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) :
    blockSV (Φ₁.trans Φ₂) g =
      blockSV Φ₂ (blockS hker Φ₁ g) + blockV hker Φ₂ (blockSV Φ₁ g) := by
  rw [blockSV_apply, RightLeibnizEquiv.trans_apply, apply_inl_eq_block hker Φ₁,
    apply_mk_eq_block hker Φ₂]

/-- Inversion law for `blockS` under `RightLeibnizEquiv.symm`. -/
theorem blockS_symm
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    blockS hker Φ.symm = (blockS hker Φ).symm := by
  ext g
  rfl

/-- Inversion law for `blockV` under `RightLeibnizEquiv.symm`. -/
theorem blockV_symm
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V)) :
    blockV hker Φ.symm = (blockV hker Φ).symm := by
  ext v
  rfl

/-- Inversion law for `blockSV` under `RightLeibnizEquiv.symm`. -/
theorem blockSV_symm
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (Φ : RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V))
    (g : G) :
    blockSV Φ.symm g = -(blockV hker Φ).symm (blockSV Φ ((blockS hker Φ).symm g)) := by
  have h := congrArg (fun x ↦ x.snd) (Φ.apply_symm_apply (inl R g))
  rw [apply_inl_eq_block hker Φ.symm, apply_mk_eq_block hker Φ, inl_snd, blockS_symm] at h
  dsimp at h
  have h1 : blockV hker Φ (blockSV Φ.symm g) = -blockSV Φ ((blockS hker Φ).symm g) :=
    eq_neg_of_add_eq_zero_right h
  simpa using congrArg (blockV hker Φ).symm h1

/-- Constructs an automorphism of `RightLeibnizSemidirect G V` from compatible triangular blocks
`(φS, φV, φSV)`. -/
def rightLeibnizEquivOfBlock (φS : G ≃ₗ⁅R⁆ G) (φV : V ≃ₗ[R] V) (φSV : G →ₗ[R] V)
    (hV : ∀ (g : G) (v : V), φV ⁅g, v⁆ = ⁅φS g, φV v⁆)
    (hSV : ∀ g₁ g₂ : G, φSV ⁅g₁, g₂⁆ = ⁅φS g₁, φSV g₂⁆) :
    RightLeibnizEquiv R (RightLeibnizSemidirect G V) (RightLeibnizSemidirect G V) where
  toFun x := ⟨φS x.fst, φSV x.fst + φV x.snd⟩
  invFun y := ⟨φS.symm y.fst, φV.symm (y.snd - φSV (φS.symm y.fst))⟩
  map_add' x y := by ext <;> simp [add_add_add_comm]
  map_smul' r x := by ext <;> simp [smul_add]
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_lie' {x y} := by
    ext
    · exact φS.map_lie x.fst y.fst
    · change φSV ⁅x.fst, y.fst⁆ + φV (-⁅y.fst, x.snd⁆) =
        -⁅φS y.fst, φSV x.fst + φV x.snd⁆
      rw [← lie_skew x.fst y.fst, map_neg, hSV, map_neg, hV, lie_add]
      abel

/-- Pointwise evaluation of `rightLeibnizEquivOfBlock`. -/
@[simp]
theorem rightLeibnizEquivOfBlock_apply (φS : G ≃ₗ⁅R⁆ G) (φV : V ≃ₗ[R] V) (φSV : G →ₗ[R] V)
    (hV : ∀ (g : G) (v : V), φV ⁅g, v⁆ = ⁅φS g, φV v⁆)
    (hSV : ∀ g₁ g₂ : G, φSV ⁅g₁, g₂⁆ = ⁅φS g₁, φSV g₂⁆)
    (x : RightLeibnizSemidirect G V) :
    rightLeibnizEquivOfBlock φS φV φSV hV hSV x = ⟨φS x.fst, φSV x.fst + φV x.snd⟩ := by
  rfl

/-- `blockS` recovers `φS` from `rightLeibnizEquivOfBlock`. -/
@[simp]
theorem blockS_rightLeibnizEquivOfBlock
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (φS : G ≃ₗ⁅R⁆ G) (φV : V ≃ₗ[R] V) (φSV : G →ₗ[R] V)
    (hV : ∀ (g : G) (v : V), φV ⁅g, v⁆ = ⁅φS g, φV v⁆)
    (hSV : ∀ g₁ g₂ : G, φSV ⁅g₁, g₂⁆ = ⁅φS g₁, φSV g₂⁆) :
    blockS hker (rightLeibnizEquivOfBlock φS φV φSV hV hSV) = φS := by
  ext g
  simp [blockS_apply]

/-- `blockV` recovers `φV` from `rightLeibnizEquivOfBlock`. -/
@[simp]
theorem blockV_rightLeibnizEquivOfBlock
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    (φS : G ≃ₗ⁅R⁆ G) (φV : V ≃ₗ[R] V) (φSV : G →ₗ[R] V)
    (hV : ∀ (g : G) (v : V), φV ⁅g, v⁆ = ⁅φS g, φV v⁆)
    (hSV : ∀ g₁ g₂ : G, φSV ⁅g₁, g₂⁆ = ⁅φS g₁, φSV g₂⁆) :
    blockV hker (rightLeibnizEquivOfBlock φS φV φSV hV hSV) = φV := by
  ext v
  simp [blockV_apply]

/-- `blockSV` recovers `φSV` from `rightLeibnizEquivOfBlock`. -/
@[simp]
theorem blockSV_rightLeibnizEquivOfBlock
    (φS : G ≃ₗ⁅R⁆ G) (φV : V ≃ₗ[R] V) (φSV : G →ₗ[R] V)
    (hV : ∀ (g : G) (v : V), φV ⁅g, v⁆ = ⁅φS g, φV v⁆)
    (hSV : ∀ g₁ g₂ : G, φSV ⁅g₁, g₂⁆ = ⁅φS g₁, φSV g₂⁆) :
    blockSV (rightLeibnizEquivOfBlock φS φV φSV hV hSV) = φSV := by
  ext g
  simp [blockSV_apply]

/-- Action of a local automorphism `Δ` on `inr R v` in terms of `localBlockV`. -/
theorem localBlock_apply_inr
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    {Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism R (RightLeibnizSemidirect G V) Δ)
    (v : V) : Δ (inr R v) = inr R (localBlockV Δ v) := by
  have hv : inr R (G := G) v ∈
      RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) := by
    rw [hker]; exact ⟨v, rfl⟩
  have hmem := isLocalAutomorphism_map_mem_leibnizKernel hΔ hv
  rw [hker, mem_range_inr_iff] at hmem
  ext <;> simp [hmem, localBlockV_apply]

/-- Triangular block formula for `Δ ⟨g, v⟩` when `Δ` is a local automorphism. -/
theorem localBlock_apply_mk
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    {Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism R (RightLeibnizSemidirect G V) Δ)
    (g : G) (v : V) :
    Δ ⟨g, v⟩ = ⟨localBlockS Δ g, localBlockSV Δ g + localBlockV Δ v⟩ := by
  have hsplit : (⟨g, v⟩ : RightLeibnizSemidirect G V) = inl R g + inr R v := by
    ext <;> simp
  rw [hsplit, map_add, localBlock_apply_inl Δ g, localBlock_apply_inr hker hΔ v]
  ext <;> simp

/-- The `G`-block `localBlockS Δ` of a local automorphism `Δ` of `G ⋉ V` is a local Lie
automorphism of `G`. -/
theorem isLocalAutomorphism_localBlockS
    (hker : RightLeibnizAlgebra.leibnizKernel R (RightLeibnizSemidirect G V) =
      LinearMap.range (inr R (G := G) (V := V)))
    {Δ : RightLeibnizSemidirect G V →ₗ[R] RightLeibnizSemidirect G V}
    (hΔ : RightLeibnizAlgebra.IsLocalAutomorphism R (RightLeibnizSemidirect G V) Δ) :
    LieEquiv.IsLocalAutomorphism (localBlockS Δ) := by
  rw [LieEquiv.isLocalAutomorphism_iff]
  intro g
  obtain ⟨Φ, hΦ⟩ := hΔ (inl R g)
  refine ⟨blockS hker Φ, ?_⟩
  rw [localBlockS_apply, hΦ, blockS_apply]

end SemidirectBlocks

end BlockDecomposition

end Papers.arxiv_1803_03142
