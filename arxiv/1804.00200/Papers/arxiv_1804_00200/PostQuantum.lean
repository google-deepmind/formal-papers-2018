module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasileios Mavroeidis, Kamer Vishi, Mateusz
   D. Zych, Audun Jøsang, "The Impact of Quantum Computing on Present Cryptography",
   arXiv:1804.00200, https://arxiv.org/abs/1804.00200, DOI:
   https://doi.org/10.14569/IJACSA.2018.090354. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.MerkleTree.Binding
public import CslibFrontier.Crypto.Computational.OneWayToSignature
public import CslibFrontier.Crypto.Protocols.UOV.BlockKey
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.AlternantGoppa
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.ReedSolomon

/-!
# Post-Quantum Mathematically-Based Solutions (Section 5.2 of `arXiv:1804.00200`)

Formalizes the four mathematically-based post-quantum cryptographic families surveyed in
Section 5.2 (`main.tex:732-798`) of Mavroeidis, Vishi, Zych, and Jøsang (`arXiv:1804.00200`):

- **Lattice-Based Cryptography** (Section 5.2.1, `main.tex:746-762`): exact existence of shortest
  nonzero lattice vectors (SVP), LLL approximation guarantee, and GapSVP decision from SVP
  (`CslibFrontier.Crypto.Computational.Lattice.ShortestVector`).
- **Multivariate-Based Cryptography** (Section 5.2.2, `main.tex:763-765`): Unbalanced Oil and
  Vinegar (UOV) public quadratic maps vanishing on the hidden oil subspace, linear reduction of
  signing after fixing vinegar variables, and the `3:1` variable-to-equation ratio
  (`CslibFrontier.Crypto.Protocols.UOV.BlockKey`).
- **Hash-Based Signatures** (Section 5.2.3, `main.tex:766-788`): Lamport one-time signature
  completeness and one-time EUF-CMA security
  (`CslibFrontier.Crypto.Computational.OneWayToSignature`), Merkle tree opening verification and
  position binding (`CslibFrontier.Crypto.Computational.MerkleTree.Binding`), exact `8b²`-bit key /
  `16 KB` (`b=128`) / `50%` single-signature reveal calculations, and the combinatorial
  forgery-to-collision/preimage reduction.
- **Code-Based Cryptography** (Section 5.2.4, `main.tex:790-797`): McEliece parameter formulas
  `n = 4b lg b`, `d = ⌈lg n⌉`, `t = ⌊n / (2d)⌋` with concrete instantiation `(3584, 12, 149)` at
  `b = 128`, the `2t + 1` minimum-distance theorem for binary squarefree Goppa codes
  (`PaperLib.InformationTheory.Coding.AlternantGoppa` + `ReedSolomon`), and unique `t`-error
  decodability for both classic McEliece and dual Niederreiter weight-`t` encryption under
  invertible-matrix and coordinate-permutation scrambling.

## Main results

- `svp_exists_shortest_vector`, `svp_approx_of_lll_reduced`, `gapSVP_decide_of_svp`
- `uov_publicMap_vanishes_on_oil`, `uov_signing_linear_system`, `uov_three_to_one_ratio`
- `lamport_verify_sign`, `lamport_one_time_eufcma`, `merkle_verify_path`,
  `merkle_position_binding`, `lamportPrivateKeyBits_eq`, `lamportPublicKeyBits_eq`,
  `lamportSignatureBits_eq`, `lamportPrivateKeyBits_128`, `lamport_half_key_revealed`,
  `lamport_forgery_implies_collision_or_preimage`
- `mceliece_params_128`, `binaryGoppa_hammingNorm_ge`, `binaryGoppa_hammingMinDist_ge`,
  `binaryGoppa_gf8_distance_witness`, `mceliece_unique_decryption`,
  `niederreiter_unique_decryption`
-/

public section

namespace Papers.arxiv_1804_00200

open Cslib.Crypto InformationTheory TauCeti Turing.MultiTapeTM
open scoped Matrix Polynomial

/-! ### Section 5.2.1: Lattice-Based Cryptography (`main.tex:746-762`) -/

/-- Every nontrivial discrete lattice `L` in a real normed space admits an exact shortest nonzero
vector (SVP solution with approximation factor `1`) (Section 5.2.1, `main.tex:747`). -/
theorem svp_exists_shortest_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] (hL : L ≠ ⊥) :
    ∃ v, SVP.IsSolution 1 L v :=
  SVP.exists_isSolution_one hL

/-- An LLL-reduced basis `(b₀, …, bₙ)` with parameter `3/4` provides a `(√2)ⁿ`-approximate SVP
solution via its first vector `b₀` (Section 5.2.1, `main.tex:747`). -/
theorem svp_approx_of_lll_reduced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {b : Fin (n + 1) → E}
    (hb : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) b) (hb0 : b 0 ≠ 0) :
    SVP.IsSolution (Real.sqrt 2 ^ n) (Submodule.span ℤ (Set.range b)) (b 0) :=
  SVP.isSolution_of_isReduced hb hb0

/-- Any `γ`-approximate SVP solver correctly decides `γ`-GapSVP (Section 5.2.1, `main.tex:747`). -/
theorem gapSVP_decide_of_svp {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ} (hγ : 0 ≤ γ) {L : Submodule ℤ E} {v : E} (hv : SVP.IsSolution γ L v) (d : ℝ) :
    GapSVP.IsCorrect γ L d (GapSVP.decideOfSVP γ d v) :=
  GapSVP.isCorrect_decideOfSVP hγ hv d

/-! ### Section 5.2.2: Multivariate-Based Cryptography — UOV (`main.tex:763-765`) -/

/-- The Unbalanced Oil and Vinegar (UOV) multivariate quadratic public map vanishes identically on
the hidden oil subspace `blockOilSubspace key.oilMatrix` (Section 5.2.2, `main.tex:764`). -/
theorem uov_publicMap_vanishes_on_oil {R : Type*} [CommRing R] {v m : ℕ}
    (key : UOV.BlockKeyMaterial R v m) :
    Cslib.MultivariateQuadraticMap.VanishesOn key.publicMap
      (UOV.blockOilSubspace key.oilMatrix) :=
  key.publicMap_vanishesOn

/-- UOV signing trapdoor: after fixing the `v` vinegar variables `u`, inverting the multivariate
quadratic public map `key.publicMap` on target digest `t` reduces equivalently to solving an
`m × m` linear system in the `m` oil variables `x` (Section 5.2.2, `main.tex:764`). -/
theorem uov_signing_linear_system {R : Type*} [CommRing R] {v m : ℕ}
    (key : UOV.BlockKeyMaterial R v m) (u : Fin v → R) (x t : Fin m → R) :
    key.publicMap (UOV.signatureVector key.oilMatrix u x) = t ↔
      key.signingSystemMatrix u *ᵥ x = t - UOV.vinegarEval key.vinegarBlock u :=
  key.publicMap_signatureVector_eq_iff u x t

/-- In UOV with `v = 2 * m` vinegar variables and `m` oil variables (equations), the total number
of variables (signature length) is `3 * m`, giving the `3:1` variable-to-equation ratio noted in
Section 5.2.2 (`main.tex:764`). -/
theorem uov_three_to_one_ratio {v m : ℕ} (h : v = 2 * m) : v + m = 3 * m := by
  omega

/-! ### Section 5.2.3: Hash-Based Signatures — Lamport OTS & Merkle Trees (`main.tex:766-788`) -/

/-- Lamport one-time signature verification completeness: honestly generated signatures always
verify (Section 5.2.3, `main.tex:774-776`). -/
theorem lamport_verify_sign (f : List Bool → List Bool) (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (Cslib.ProbComp.eval (lamportKeyGen f n)).support)
    (msg : List Bool) (hmsg : msg.length = n)
    (sig : List Bool)
    (hsig : sig ∈ (Cslib.ProbComp.eval (lamportSign keys.2 msg)).support) :
    lamportVerify f keys.1 msg sig = true :=
  lamportVerify_lamportSign f n keys hkeys msg hmsg sig hsig

/-- Lamport's one-time signature scheme achieves one-time EUF-CMA security whenever `f` is one-way
on fixed-length inputs (Section 5.2.3, `main.tex:777-778`). -/
theorem lamport_one_time_eufcma {f : List Bool → List Bool} {valid : ℕ → List Bool → Bool}
    (hf : OneWayOn f valid) (hvalid : ∀ n (w : List Bool), w.length = n → valid n w = true) :
    (lamportScheme f hf.polyTime).OneTimeEUFCMA :=
  hf.oneTimeEUFCMA_lamport hvalid

/-- Merkle tree opening completeness: every leaf opening generated by `merklePath` verifies
against `merkleRoot` (Section 5.2.3, `main.tex:784`). -/
theorem merkle_verify_path {H : List Bool → List Bool → List Bool} {k : List Bool} {ℓ : ℕ}
    (hlen : ∀ x, (H k x).length = ℓ) (leaves : List (List Bool)) {i : ℕ}
    (hi : i < 2 ^ Nat.clog 2 leaves.length) :
    merkleVerify H k (Nat.clog 2 leaves.length) (merkleRoot H k leaves) i
      (leaves.getD i []) (merklePath H k leaves i) = true :=
  merkleVerify_merklePath hlen leaves hi

/-- Merkle tree position binding: any collision-resistant hash family yields a position-binding
Merkle tree authentication root (Section 5.2.3, `main.tex:784`). -/
theorem merkle_position_binding {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    MerklePositionBinding H leafSpace :=
  merklePositionBinding_of_hashFamily hH leafSpace

/-- Total bit length of a Lamport private key at security level `b`: `2 * b` pairs of `(2 * b)`-bit
secret numbers (Section 5.2.3, `main.tex:770`). -/
def lamportPrivateKeyBits (b : ℕ) : ℕ := 2 * (2 * b) * (2 * b)

/-- Total bit length of a Lamport public key at security level `b`: `2 * b` pairs of `(2 * b)`-bit
hash digests (Section 5.2.3, `main.tex:772`). -/
def lamportPublicKeyBits (b : ℕ) : ℕ := 2 * (2 * b) * (2 * b)

/-- Total bit length of a single Lamport signature at security level `b`: one `(2 * b)`-bit secret
number selected from each of the `2 * b` pairs (Section 5.2.3, `main.tex:774`). -/
def lamportSignatureBits (b : ℕ) : ℕ := (2 * b) * (2 * b)

/-- Exact closed form for Lamport private-key size: `8 * b ^ 2` bits
(Section 5.2.3, `main.tex:770`). -/
theorem lamportPrivateKeyBits_eq (b : ℕ) : lamportPrivateKeyBits b = 8 * b ^ 2 := by
  unfold lamportPrivateKeyBits
  ring

/-- Exact closed form for Lamport public-key size: `8 * b ^ 2` bits
(Section 5.2.3, `main.tex:772`). -/
theorem lamportPublicKeyBits_eq (b : ℕ) : lamportPublicKeyBits b = 8 * b ^ 2 := by
  unfold lamportPublicKeyBits
  ring

/-- Exact closed form for Lamport signature size: `4 * b ^ 2` bits
(Section 5.2.3, `main.tex:774`). -/
theorem lamportSignatureBits_eq (b : ℕ) : lamportSignatureBits b = 4 * b ^ 2 := by
  unfold lamportSignatureBits
  ring

/-- Concrete `b = 128` instantiation (`main.tex:770`): `2 * 256 * 256 = 131,072` bits = `16 KB`
(with `1 KB = 1024` bytes = `8192` bits). -/
theorem lamportPrivateKeyBits_128 :
    lamportPrivateKeyBits 128 = 131072 ∧ lamportPrivateKeyBits 128 = 16 * 1024 * 8 := by
  unfold lamportPrivateKeyBits
  decide

/-- Single-signature key exposure (`main.tex:778`): releasing one Lamport signature reveals exactly
`50%` (`1 / 2`) of the private-key bits for any positive security level `b`. -/
theorem lamport_half_key_revealed {b : ℕ} (hb : 0 < b) :
    (lamportSignatureBits b : ℚ) / (lamportPrivateKeyBits b : ℚ) = 1 / 2 := by
  rw [lamportSignatureBits_eq, lamportPrivateKeyBits_eq]
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  push_cast
  field_simp [hb0]
  ring

/-- Combinatorial one-time unforgeability core for parameterized Lamport OTS
(Section 5.2.3, `main.tex:774-778`): given a valid signature on `m₁` (revealing `sk i (digest m₁ i)`
for each bit `i`), any valid signature `sig₂` on a message `m₂` either satisfies
`digest m₁ = digest m₂`, or produces a hash preimage under `H` for an unrevealed private-key slot
`sk i (digest m₂ i)` (`digest m₂ i ≠ digest m₁ i`). Note that `m₁ ≠ m₂` is omitted from the
hypotheses because the disjunction holds unconditionally (and yields a genuine digest collision
when instantiated with `m₁ ≠ m₂`). -/
theorem lamport_forgery_implies_collision_or_preimage {M : Type*} {b : ℕ}
    (H : (Fin (2 * b) → Bool) → (Fin (2 * b) → Bool))
    (digest : M → (Fin (2 * b) → Bool))
    (sk : Fin (2 * b) → Bool → (Fin (2 * b) → Bool))
    {m₁ m₂ : M} (sig₂ : Fin (2 * b) → (Fin (2 * b) → Bool))
    (hverify : ∀ i, H (sig₂ i) = H (sk i (digest m₂ i))) :
    digest m₁ = digest m₂ ∨
      ∃ i : Fin (2 * b), digest m₂ i ≠ digest m₁ i ∧ H (sig₂ i) = H (sk i (digest m₂ i)) := by
  by_cases hcol : digest m₁ = digest m₂
  · exact Or.inl hcol
  · right
    have hex : ∃ i, digest m₁ i ≠ digest m₂ i := by
      by_contra hall
      push Not at hall
      exact hcol (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Ne.symm hi, hverify i⟩

/-! ### Section 5.2.4: Code-Based Cryptography — Goppa Codes & McEliece (`main.tex:790-797`) -/

/-- McEliece code length `n = 4 * b * log₂ b` for security parameter `b`
(Section 5.2.4, `main.tex:792`). -/
def mcelieceN (b : ℕ) : ℕ := 4 * b * Nat.log 2 b

/-- McEliece extension degree `d = ⌈log₂ n⌉` (Section 5.2.4, `main.tex:792, 794`). -/
def mcelieceD (b : ℕ) : ℕ := Nat.clog 2 (mcelieceN b)

/-- McEliece error-correcting capacity `t = ⌊n / (2 * d)⌋` (Section 5.2.4, `main.tex:792, 794`). -/
def mcelieceT (b : ℕ) : ℕ := mcelieceN b / (2 * mcelieceD b)

/-- Exact verification of the McEliece worked parameter set at `b = 128` (`main.tex:794`):
`n = 4 * 128 * log₂ 128 = 3584`, `d = ⌈log₂ 3584⌉ = 12`, and `t = ⌊0.5 * 3584 / 12⌋ = 149`. -/
theorem mceliece_params_128 :
    mcelieceN 128 = 3584 ∧ mcelieceD 128 = 12 ∧ mcelieceT 128 = 149 := by
  unfold mcelieceT mcelieceD mcelieceN
  have hlog : Nat.log 2 128 = 7 := by
    rw [show (128 : ℕ) = 2 ^ 7 by decide, Nat.log_pow (by decide)]
  have hn : 4 * 128 * Nat.log 2 128 = 3584 := by rw [hlog]
  have hclog : Nat.clog 2 3584 = 12 := by
    refine le_antisymm ?_ ?_
    · rw [Nat.clog_le_iff_le_pow (by decide)]
      decide
    · by_contra hlt
      have hle : Nat.clog 2 3584 ≤ 11 := by omega
      have hpow : 3584 ≤ 2 ^ 11 := (Nat.clog_le_iff_le_pow (by decide)).mp hle
      exact absurd hpow (by decide)
  rw [hn, hclog]
  exact ⟨rfl, rfl, by decide⟩

/-- Binary squarefree Goppa code minimum-weight theorem (Goppa–Patterson bound):
for any binary field `F` (`|F| = 2`), finite extension `E / F`, injective support `x : ι → E`,
and squarefree Goppa polynomial `Γ : E[X]` nonvanishing on `x` with `2 * Γ.natDegree < |ι|`,
every nonzero codeword `c ∈ goppaCode F x Γ hΓ` has Hamming weight at least `2 * Γ.natDegree + 1`,
guaranteeing unique decoding of up to `t = Γ.natDegree` errors (Section 5.2.4, `main.tex:795`). -/
theorem binaryGoppa_hammingNorm_ge {F E ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 2) [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {x : ι → E} (hx : Function.Injective x) {Γ : E[X]} (hsq : Squarefree Γ)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) (hdeg : 2 * Γ.natDegree < Fintype.card ι)
    {c : ι → F} (hc : c ∈ goppaCode F x Γ hΓ) (hc0 : c ≠ 0) :
    2 * Γ.natDegree + 1 ≤ hammingNorm c := by
  classical
  have hΓ2 : ∀ i, (Γ ^ 2).eval (x i) ≠ 0 := fun i => by simpa using pow_ne_zero 2 (hΓ i)
  have hc_sq : c ∈ goppaCode F x (Γ ^ 2) hΓ2 := by
    rwa [← goppaCode_sq_eq_self_of_binary_squarefree F hF x hsq hΓ]
  rw [goppaCode_def] at hc_sq
  have hnatdeg : (Γ ^ 2).natDegree = 2 * Γ.natDegree := by
    rw [Polynomial.natDegree_pow]
  rw [hnatdeg] at hc_sq
  have hc_sub : c ∈ LinearCode.subfieldSubcode F
      (grsCode x (grsDualMultiplier hx (goppaUnit x (Γ ^ 2) hΓ2))
        (Fintype.card ι - 2 * Γ.natDegree)) := by
    rwa [← alternantCode_eq_subfieldSubcode_grsCode F hx _ (by omega)]
  have hc_emb : LinearCode.embedCodeword F E ι c ∈
      grsCode x (grsDualMultiplier hx (goppaUnit x (Γ ^ 2) hΓ2))
        (Fintype.card ι - 2 * Γ.natDegree) :=
    (LinearCode.mem_subfieldSubcode_iff F).mp hc_sub
  have hc_emb_ne : LinearCode.embedCodeword F E ι c ≠ 0 := by
    intro h0
    apply hc0
    exact LinearCode.injective_embedCodeword F E (by simpa [map_zero] using h0)
  have hmin :
      (grsCode x (grsDualMultiplier hx (goppaUnit x (Γ ^ 2) hΓ2))
        (Fintype.card ι - 2 * Γ.natDegree) : Set (ι → E)).hammingMinDist =
      2 * Γ.natDegree + 1 := by
    rw [hammingMinDist_grsCode hx _ (by omega) (Nat.sub_le _ _)]
    omega
  have hle_emb : 2 * Γ.natDegree + 1 ≤ hammingNorm (LinearCode.embedCodeword F E ι c) := by
    rw [← hmin]
    exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc_emb hc_emb_ne
  have hnorm_eq : hammingNorm (LinearCode.embedCodeword F E ι c) = hammingNorm c := by
    unfold hammingNorm
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearCode.embedCodeword_apply,
      ne_eq, map_eq_zero]
  rwa [hnorm_eq] at hle_emb

/-- Minimum-distance corollary for nontrivial binary squarefree Goppa codes:
`2 * Γ.natDegree + 1 ≤ hammingMinDist (goppaCode F x Γ hΓ)` (Section 5.2.4, `main.tex:795`). -/
theorem binaryGoppa_hammingMinDist_ge {F E ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 2) [Field E] [Finite E] [Algebra F E] [Fintype ι]
    {x : ι → E} (hx : Function.Injective x) {Γ : E[X]} (hsq : Squarefree Γ)
    (hΓ : ∀ i, Γ.eval (x i) ≠ 0) (hdeg : 2 * Γ.natDegree < Fintype.card ι)
    (hne : goppaCode F x Γ hΓ ≠ ⊥) :
    2 * Γ.natDegree + 1 ≤ (goppaCode F x Γ hΓ : Set (ι → F)).hammingMinDist := by
  have hnt : (goppaCode F x Γ hΓ : Set (ι → F)).Nontrivial := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨c, hc, 0, Submodule.zero_mem _, hc0⟩
  rw [Set.le_hammingMinDist_iff hnt]
  intro u hu v hv huv
  have hsub_mem : u - v ∈ goppaCode F x Γ hΓ := Submodule.sub_mem _ hu hv
  have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr huv
  have hge := binaryGoppa_hammingNorm_ge hF hx hsq hΓ hdeg hsub_mem hsub_ne
  have hdist_eq : hammingDist u v = hammingNorm (u - v) := by
    unfold hammingDist hammingNorm
    congr 1
    ext i
    simp [sub_eq_zero]
  rwa [hdist_eq]

/-- Concrete non-vacuity witness for binary squarefree Goppa codes over `GF(8)` with irreducible
Goppa polynomial `Γ(X) = X² + X + 1` of degree `2`: the code is genuinely nontrivial
(`finrank = 2`) and has minimum Hamming distance at least `5 = 2 * 2 + 1`, guaranteeing unique
decoding of up to `t = 2` errors. -/
theorem binaryGoppa_gf8_distance_witness :
    let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
    let Γ : Polynomial (GaloisField 2 3) := Polynomial.X ^ 2 + Polynomial.X + 1
    let C := goppaCode (ZMod 2) (id : GaloisField 2 3 → GaloisField 2 3) Γ gf8_goppaPoly_ne_zero
    Module.finrank (ZMod 2) C = 2 ∧ 5 ≤ (C : Set (GaloisField 2 3 → ZMod 2)).hammingMinDist := by
  intro _ Γ C
  have hfin : Module.finrank (ZMod 2) C = 2 := finrank_binaryGoppa_gf8_witness
  have hne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin
    omega
  have hdegΓ : Γ.natDegree = 2 := by
    dsimp only [Γ]
    compute_degree!
  have hsq : Squarefree Γ := by
    have hder : Polynomial.derivative Γ = 1 := by
      dsimp only [Γ]
      have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
      simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
        Polynomial.derivative_one, mul_one, add_zero, Nat.cast_ofNat, h2, map_zero, zero_mul,
        zero_add]
    have hsep : Γ.Separable := by
      rw [Polynomial.Separable, hder]
      exact isCoprime_one_right
    exact hsep.squarefree
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    simpa using GaloisField.card 2 3 (by decide)
  have hmin := binaryGoppa_hammingMinDist_ge (F := ZMod 2) (by decide) Function.injective_id
    hsq gf8_goppaPoly_ne_zero (by omega) hne
  exact ⟨hfin, by simpa [C, hdegΓ] using hmin⟩

/-- Coordinate-permutation matrix over `ZMod 2` associated with a permutation `σ : Equiv.Perm ι`
(used in McEliece and Niederreiter public-key scrambling, Section 5.2.4, `main.tex:795`). -/
def permMatrix {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι (ZMod 2) :=
  Matrix.of fun i j => if σ i = j then 1 else 0

private theorem vecMul_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → ZMod 2) (σ : Equiv.Perm ι) (j : ι) :
    (v ᵥ* permMatrix σ) j = v (σ.symm j) := by
  unfold permMatrix
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro b _ hb
    have : σ b ≠ j := fun h => hb (by rw [← h, Equiv.symm_apply_apply])
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem mulVec_permMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Equiv.Perm ι) (v : ι → ZMod 2) (i : ι) :
    (permMatrix σ *ᵥ v) i = v (σ i) := by
  unfold permMatrix
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem hammingNorm_comp_equiv {ι : Type*} [Fintype ι]
    (v : ι → ZMod 2) (e : ι ≃ ι) :
    hammingNorm (fun i => v (e i)) = hammingNorm v := by
  unfold hammingNorm
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

private theorem hammingNorm_sub_le_add {ι : Type*} [Fintype ι] (u v : ι → ZMod 2) :
    hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  have hsub : hammingNorm (u - v) = hammingDist u v := by
    unfold hammingNorm hammingDist
    congr 1
    ext i
    simp [sub_eq_zero]
  have htri : hammingDist u v ≤ hammingDist u 0 + hammingDist 0 v :=
    hammingDist_triangle u 0 v
  have h1 : hammingDist u 0 = hammingNorm u := hammingDist_zero_right u
  have h2 : hammingDist 0 v = hammingNorm v := congrFun hammingDist_zero_left v
  omega

/-- Classic McEliece public-key scrambling and unique `t`-error decryption
(Section 5.2.4, `main.tex:795`): given a full-rank `k × n` generator matrix `G` of a binary linear
code with minimum weight `≥ 2 * t + 1`, an invertible `k × k` scrambler `S`, and a coordinate
permutation `σ`, the scrambled public key `Gpub = S * G * P_σ` uniquely determines both plaintext
`m` and error vector `e` from any ciphertext `c = m * Gpub + e` with `hammingNorm e ≤ t`. -/
theorem mceliece_unique_decryption {k n t : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) G.row)
    (hdist : ∀ c ∈ G.generatedBy, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c)
    (S : Matrix.GeneralLinearGroup (Fin k) (ZMod 2)) (σ : Equiv.Perm (Fin n))
    {m₁ m₂ : Fin k → ZMod 2} {e₁ e₂ : Fin n → ZMod 2}
    (he₁ : hammingNorm e₁ ≤ t) (he₂ : hammingNorm e₂ ≤ t)
    (hc : m₁ ᵥ* ((S : Matrix (Fin k) (Fin k) (ZMod 2)) * G * permMatrix σ) + e₁ =
          m₂ ᵥ* ((S : Matrix (Fin k) (Fin k) (ZMod 2)) * G * permMatrix σ) + e₂) :
    m₁ = m₂ ∧ e₁ = e₂ := by
  set P := permMatrix σ
  have hdiff : ((m₁ - m₂) ᵥ* (S : Matrix (Fin k) (Fin k) (ZMod 2)) ᵥ* G) ᵥ* P = e₂ - e₁ := by
    have h1 : (m₁ - m₂) ᵥ* ((S : Matrix (Fin k) (Fin k) (ZMod 2)) * G * P) = e₂ - e₁ := by
      rw [Matrix.sub_vecMul, sub_eq_iff_eq_add]
      have h2 := eq_sub_of_add_eq hc
      calc
        m₁ ᵥ* ((S : Matrix (Fin k) (Fin k) (ZMod 2)) * G * P) =
            m₂ ᵥ* ((S : Matrix (Fin k) (Fin k) (ZMod 2)) * G * P) + e₂ - e₁ := h2
        _ = e₂ - e₁ + m₂ ᵥ* ((S : Matrix (Fin k) (Fin k) (ZMod 2)) * G * P) := by abel
    simpa [Matrix.vecMul_vecMul, Matrix.mul_assoc] using h1
  set w := (m₁ - m₂) ᵥ* (S : Matrix (Fin k) (Fin k) (ZMod 2))
  set c := w ᵥ* G
  have hc_mem : c ∈ G.generatedBy := by
    rw [Matrix.generatedBy_def]
    exact ⟨w, rfl⟩
  have hnorm_c : hammingNorm c = hammingNorm (e₂ - e₁) := by
    rw [← hdiff]
    have hfun : (c ᵥ* P) = fun j => c (σ.symm j) := funext (vecMul_permMatrix c σ)
    rw [hfun, hammingNorm_comp_equiv c σ.symm]
  have hnorm_le : hammingNorm c ≤ 2 * t := by
    rw [hnorm_c]
    have htri := hammingNorm_sub_le_add e₂ e₁
    omega
  have hc_zero : c = 0 := by
    by_contra hc0
    have hge := hdist c hc_mem hc0
    omega
  have hS_zero : w = 0 := by
    have hlin : (∑ i, w i • G.row i) = 0 := by
      ext j
      rw [Finset.sum_apply, Pi.zero_apply]
      have hj := congrFun hc_zero j
      simpa only [c, Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
        Pi.zero_apply] using hj
    exact funext (Fintype.linearIndependent_iff.mp hli _ hlin)
  have hm_sub : m₁ - m₂ = 0 := by
    have hinv := congrArg (fun v => v ᵥ* (S⁻¹ : Matrix (Fin k) (Fin k) (ZMod 2))) hS_zero
    simp only [w, Matrix.vecMul_vecMul, Matrix.zero_vecMul] at hinv
    have hmul : (S : Matrix (Fin k) (Fin k) (ZMod 2)) *
        (S⁻¹ : Matrix (Fin k) (Fin k) (ZMod 2)) = 1 := by
      exact_mod_cast Units.mul_inv S
    rw [hmul, Matrix.vecMul_one] at hinv
    exact hinv
  have hm : m₁ = m₂ := sub_eq_zero.mp hm_sub
  refine ⟨hm, ?_⟩
  subst hm
  exact add_left_cancel hc

/-- Dual McEliece (Niederreiter) syndrome encryption uniqueness (Section 5.2.4, `main.tex:795`):
when the public key is `K = S * H * P_σ` for an `r × n` binary parity-check matrix `H` of a code
with minimum weight `≥ 2 * t + 1` (e.g., `r = d * t` for a binary Goppa code), an invertible
`r × r` matrix `S`, and a coordinate permutation `σ`, multiplication `m ↦ K *ᵥ m` is injective on
binary messages of Hamming weight at most `t` (in particular, messages with exactly `t` ones). -/
theorem niederreiter_unique_decryption {r n t : ℕ}
    (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (hdist : ∀ c ∈ H.checkedBy, c ≠ 0 → 2 * t + 1 ≤ hammingNorm c)
    (S : Matrix.GeneralLinearGroup (Fin r) (ZMod 2)) (σ : Equiv.Perm (Fin n))
    {m₁ m₂ : Fin n → ZMod 2} (hm₁ : hammingNorm m₁ ≤ t) (hm₂ : hammingNorm m₂ ≤ t)
    (hc : ((S : Matrix (Fin r) (Fin r) (ZMod 2)) * H * permMatrix σ) *ᵥ m₁ =
          ((S : Matrix (Fin r) (Fin r) (ZMod 2)) * H * permMatrix σ) *ᵥ m₂) :
    m₁ = m₂ := by
  set P := permMatrix σ
  have hzero : ((S : Matrix (Fin r) (Fin r) (ZMod 2)) * H * P) *ᵥ (m₁ - m₂) = 0 := by
    rw [Matrix.mulVec_sub, hc, sub_self]
  have hH_zero : H *ᵥ (P *ᵥ (m₁ - m₂)) = 0 := by
    have h1 : (S : Matrix (Fin r) (Fin r) (ZMod 2)) *ᵥ (H *ᵥ (P *ᵥ (m₁ - m₂))) = 0 := by
      simpa [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hzero
    have h2 := congrArg (fun v => (S⁻¹ : Matrix (Fin r) (Fin r) (ZMod 2)) *ᵥ v) h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h2
    have hmul : (S⁻¹ : Matrix (Fin r) (Fin r) (ZMod 2)) *
        (S : Matrix (Fin r) (Fin r) (ZMod 2)) = 1 := by
      exact_mod_cast Units.inv_mul S
    rw [hmul, Matrix.one_mulVec] at h2
    exact h2
  have hmem : P *ᵥ (m₁ - m₂) ∈ H.checkedBy := by
    rw [Matrix.checkedBy_def]
    exact hH_zero
  have hnorm_eq : hammingNorm (P *ᵥ (m₁ - m₂)) = hammingNorm (m₁ - m₂) := by
    have hfun : P *ᵥ (m₁ - m₂) = fun i => (m₁ - m₂) (σ i) := funext (mulVec_permMatrix σ (m₁ - m₂))
    rw [hfun, hammingNorm_comp_equiv (m₁ - m₂) σ]
  have hnorm_le : hammingNorm (P *ᵥ (m₁ - m₂)) ≤ 2 * t := by
    rw [hnorm_eq]
    have htri := hammingNorm_sub_le_add m₁ m₂
    omega
  have hP_zero : P *ᵥ (m₁ - m₂) = 0 := by
    by_contra hne
    have hge := hdist _ hmem hne
    omega
  have hm_sub : m₁ - m₂ = 0 := by
    ext j
    have hj := congrFun hP_zero (σ.symm j)
    rw [mulVec_permMatrix, Equiv.apply_symm_apply] at hj
    exact hj
  exact sub_eq_zero.mp hm_sub

end Papers.arxiv_1804_00200
