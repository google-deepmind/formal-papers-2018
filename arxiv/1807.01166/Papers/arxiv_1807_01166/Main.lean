module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkatesan Guruswami, Satyanarayana V.
   Lokam, Sai Vikneshwar Mani Jayaraman, "$\epsilon$-MSR Codes: Contacting Fewer Code Blocks for
   Exact Repair", arXiv:1807.01166 (v1), https://arxiv.org/abs/1807.01166. Original paper
   copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1807_01166.Construction
public import Papers.arxiv_1807_01166.AGCodes

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# End-to-End $\epsilon$-MSR Code Instantiation from Optimal Curves

Composes the outer one-point functional algebraic-geometry code (`\label{theorem:ag1}` in
`AGCodes.lean`) with the Rawat--Tamo--Guruswami--Efremenko block-diagonal construction and
Ye--Barg inner code (`\label{d-opt-ag}`,
`\label{Lemma:dmain1}` in `Construction.lean`) to obtain an $(\mathcal{N} = q^{u g},
\mathcal{K} = \mathcal{N} - r, \mathcal{T} = \mathcal{N} - r + s - 1, \mathcal{L} = N s^q)_B$
vector MDS code with load-balanced $(\mathcal{T}, \mathcal{T}')$-repair, compulsory helper bound
$\mathcal{T}' \le \mathcal{N} - \mathcal{N}^{(u - 1)/u}$, logarithmic subpacketization, and
linear field-size scaling $|B| \le C_{\mathrm{field}} \mathcal{N}$,
both for any function field $F / \mathbb{F}_q$ with $q = q_0^2$ and $N = (q_0 - 1) g$ rational
places and unconditionally as an infinite family via the Garcia--Stichtenoth optimal tower and
Bertrand's postulate.

## Main declarations

* `Papers.arxiv_1807_01166.exists_primeField_card_between`: prime-field existence with
  $M < |B| \le 2 M$ via Bertrand's postulate.
* `Papers.arxiv_1807_01166.exists_ttPrimeEpsMSR_of_functionField`: end-to-end instantiation of
  `\label{theorem:ag1}` and `\label{Lemma:inffamily}` for any function field $F / k$ achieving
  $N = (q_0 - 1) g$ rational places over $k$ of cardinality $q_0^2$, with $1 \le s < r$ and
  existential field size $|B| \le (2 (q r)^2 + 2) \mathcal{N}$.
* `Papers.arxiv_1807_01166.exists_infinite_ttPrimeEpsMSR_family`: unconditional infinite-family
  formalization of `\label{Lemma:inffamily}` for all integers $1 \le s < r$, $u \ge 4$, and real
  $\epsilon > 0$.
* `Papers.arxiv_1807_01166.ttPrimeHelperCount_counterexample`: concrete verification on the
  RTGE--Ye--Barg carrier showing why `\label{Lemma:inffamily}` requires
  $\mathcal{T} = \mathcal{N} - r + s - 1$ and $s < r$ rather than $\mathcal{T} = \mathcal{N} - s$.

## Source correspondence

* `tau-optimal-repair.tex` (`arXiv:1807.01166v1`):
  * `\label{d-opt-ag}`, `\label{Lemma:inffamily}`:
    `exists_primeField_card_between`, `exists_ttPrimeEpsMSR_of_functionField`,
    `exists_infinite_ttPrimeEpsMSR_family`, `ttPrimeHelperCount_counterexample`.

## Formalization notes

* `tau-optimal-repair.tex:177`:
  states $\mathcal{T} = \mathcal{N} - s$ with $s \le r$, whereas instantiating
  `\label{d-opt-ag}` with $n = q$, $k = q - r$, and $t = s + k - 1$ yields
  $\mathcal{T} = \mathcal{N} - n + t = \mathcal{N} - r + s - 1$ and requires $s < r$ (see
  `Papers/arxiv_1807_01166/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1807_01166

open TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

section MainTheorem

/-- By Bertrand's postulate, for every `M ≥ 1` there exists a prime field `B` with
`M < |B| ≤ 2 M`. -/
theorem exists_primeField_card_between {M : ℕ} (hM : 1 ≤ M) :
    ∃ (B : Type) (_ : Field B) (_ : Fintype B),
      M < Fintype.card B ∧ Fintype.card B ≤ 2 * M := by
  obtain ⟨p, hp, hMp, hp2M⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨ZMod p, inferInstance, inferInstance, ?_, ?_⟩
  · simpa [ZMod.card p] using hMp
  · simpa [ZMod.card p] using hp2M

private abbrev MainCodeConclusion (B : Type) [Field B] [Fintype B]
    (q₀ r s u N 𝒩 ℒ 𝒯 : ℕ) (ε : ℝ)
    (C : LinearArrayCode B (Fin 𝒩) (Fin N × (Fin (q₀ ^ 2) → Fin s))) (𝒯' : ℕ) : Prop :=
  IsMDSArrayCode C (𝒩 - r) ∧
  𝒯' ≤ 𝒯 ∧
  (𝒯' : ℝ) ≤ (𝒩 : ℝ) - (𝒩 : ℝ) ^ (((u - 1 : ℕ) : ℝ) / (u : ℝ)) ∧
  (∀ j : Fin 𝒩, ∃ compulsory : Set (Fin 𝒩), j ∉ compulsory ∧ compulsory.ncard = 𝒯' ∧
    ∀ D : Set (Fin 𝒩), j ∉ D → compulsory ⊆ D → D.ncard = 𝒯 →
      ∃ b : ℕ, HasLinearRepair C j D (fun _ ↦ b) ∧
        (b : ℝ) ≤ (1 + ε) * ((ℒ : ℝ) / (s : ℝ))) ∧
  Real.log (𝒩 : ℝ) =
    (u : ℝ) * (ℒ : ℝ) / (((s ^ (q₀ ^ 2) : ℕ) : ℝ) * ((q₀ : ℝ) - 1)) *
      Real.log ((q₀ ^ 2 : ℕ) : ℝ) ∧
  Fintype.card B ≤ (2 * (q₀ ^ 2 * r) ^ 2 + 2) * 𝒩

private lemma exists_ttPrimeEpsMSR_of_outerCode {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    {q₀ r s u g N : ℕ} {ε : ℝ}
    (hk_card : Fintype.card k = q₀ ^ 2)
    (hq₀ : 2 ≤ q₀) (hs1 : 1 ≤ s) (hsr : s < r) (hrq : r < q₀ ^ 2)
    (hu : 4 ≤ u) (hε : 0 < ε) (hg : 2 ≤ g)
    (hN_eq : N = (q₀ - 1) * g) (hN_pos : 1 ≤ N)
    (C_out : LinearCode k (Fin N))
    (hcardC : Nat.card C_out = (q₀ ^ 2) ^ (u * g))
    (hdist : (1 - ε / ((r : ℝ) - 1)) * (N : ℝ) ≤
      (Set.hammingMinDist (C_out : Set (Fin N → k)) : ℝ))
    (hfull : ((q₀ ^ 2 : ℝ) ^ ((u - 1) * g)) ≤
      (Nat.card {c : C_out // hammingNorm c.1 = N} : ℝ)) :
    let q := q₀ ^ 2
    let 𝒩 := q ^ (u * g)
    let ℒ := N * s ^ q
    let 𝒯 := 𝒩 - r + s - 1
    ∃ (B : Type) (_ : Field B) (_ : Fintype B)
      (C : LinearArrayCode B (Fin 𝒩) (Fin N × (Fin q → Fin s))) (𝒯' : ℕ),
      MainCodeConclusion B q₀ r s u N 𝒩 ℒ 𝒯 ε C 𝒯' := by
  intro q 𝒩 ℒ 𝒯
  classical
  have hr2 : 2 ≤ r := by omega
  have _ : Finite C_out := Finite.of_injective _ Subtype.val_injective
  have _ : Fintype C_out := Fintype.ofFinite _
  have hCout_card : Fintype.card C_out = 𝒩 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardC
  have hq_ge4 : 4 ≤ q := by
    dsimp only [q]
    nlinarith
  have hq_gt_r : r < q := hrq
  have hq_lt_N : q < 𝒩 := by
    have h1 : 8 ≤ u * g := by nlinarith
    have h2 : q ^ 1 < q ^ (u * g) := Nat.pow_lt_pow_right (by omega) (by omega)
    simpa [𝒩] using h2
  have h𝒩_pos : 1 ≤ 𝒩 := by omega
  obtain ⟨B, hB_field, hB_fin, hB_gt, hB_le⟩ :=
    exists_primeField_card_between (M := 𝒩 * (q * s) ^ 2 + 1) (by omega)
  have hB_lin : Fintype.card B ≤ (2 * (q * r) ^ 2 + 2) * 𝒩 := by
    have hqs_le_qr : (q * s) ^ 2 ≤ (q * r) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left q hsr.le) 2
    have h1 : 𝒩 * (q * s) ^ 2 ≤ 𝒩 * (q * r) ^ 2 := Nat.mul_le_mul_left 𝒩 hqs_le_qr
    nlinarith
  let emb : k ↪ Fin q := (Fintype.equivFinOfCardEq hk_card).toEmbedding
  have hB' : Fintype.card C_out * (q * s) ^ 2 + 1 < Fintype.card B := by
    rw [hCout_card]
    exact hB_gt
  obtain ⟨lam, sigma, _, hinj⟩ :=
    exists_rtgeScalars (F := B) C_out hB' (by positivity : 0 < q * s)
  let W : ℕ := (Finset.univ.filter fun a : C_out ↦ hammingNorm a.1 = N).card
  let 𝒯' : ℕ := 𝒩 - W
  have hW_card : Nat.card {c : C_out // hammingNorm c.1 = N} = W := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hW_ge : (q : ℝ) ^ ((u - 1) * g) ≤ (W : ℝ) := by
    rw [← hW_card]
    have hq_cast : (q : ℝ) = (q₀ : ℝ) ^ 2 := by
      dsimp only [q]
      push_cast
      ring
    simpa only [hq_cast] using hfull
  have hW_le_N : W ≤ 𝒩 := by
    rw [← hCout_card]
    exact Finset.card_filter_le _ _
  have hr_le_W : r ≤ W := by
    have h1 : 1 ≤ (u - 1) * g := by
      have : 1 ≤ u - 1 := by omega
      nlinarith
    have hq_le_pow : q ≤ q ^ ((u - 1) * g) := Nat.le_self_pow (by omega) q
    have hq_le_WR : (q : ℝ) ≤ (W : ℝ) := by
      have hcast : (q : ℝ) ≤ (q : ℝ) ^ ((u - 1) * g) := by exact_mod_cast hq_le_pow
      exact hcast.trans hW_ge
    have hq_le_W : q ≤ W := by exact_mod_cast hq_le_WR
    omega
  have hr_lt_N : r < Fintype.card C_out := by omega
  have hT_eq : 𝒯 + q = Fintype.card C_out + (q - r + s - 1) := by
    dsimp only [𝒯]
    omega
  obtain ⟨hmds_raw, hrep_raw⟩ := balancedTTPrimeRepair_rtgeCode
    (k := q - r) (t := q - r + s - 1) (T := 𝒯) (T' := 𝒯')
    emb lam sigma hN_pos (by omega : q - r ≤ q - r + s - 1)
    (by omega : (q - r + s - 1) + 1 < q)
    hr2 (by have := hq_gt_r; omega : r = q - (q - r))
    (by have := hq_gt_r; omega : s = (q - r + s - 1) - (q - r) + 1)
    hr_lt_N hT_eq hε.le (by dsimp only [𝒯', 𝒯]; omega : 𝒯' ≤ 𝒯)
    (by dsimp only [𝒯', W]; omega)
    hdist hinj
  let eC : Fin 𝒩 ≃ C_out := (Fintype.equivFinOfCardEq hCout_card).symm
  let C_fin : LinearArrayCode B (Fin 𝒩) (Fin N × (Fin q → Fin s)) :=
    (rtgeCode emb lam sigma r).map (arrayEquiv B eC (Equiv.refl _)).toLinearMap
  have hmds_fin : IsMDSArrayCode C_fin (𝒩 - r) := by
    rw [hCout_card] at hmds_raw
    exact (isMDSArrayCode_map_arrayEquiv (rtgeCode emb lam sigma r) eC (Equiv.refl _)
      (𝒩 - r)).mpr hmds_raw
  have h𝒩_rpow : (𝒩 : ℝ) ^ (((u - 1 : ℕ) : ℝ) / (u : ℝ)) = (q : ℝ) ^ ((u - 1) * g) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hu_ne : (u : ℝ) ≠ 0 := by positivity
    have h𝒩_cast : (𝒩 : ℝ) = (q : ℝ) ^ (u * g) := by
      dsimp only [𝒩]
      push_cast
      ring
    rw [h𝒩_cast, ← Real.rpow_natCast (q : ℝ) (u * g), ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_natCast (q : ℝ) ((u - 1) * g)]
    congr 1
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp [hu_ne]
  have h𝒯'_bound : (𝒯' : ℝ) ≤ (𝒩 : ℝ) - (𝒩 : ℝ) ^ (((u - 1 : ℕ) : ℝ) / (u : ℝ)) := by
    have hsub : (𝒯' : ℝ) = (𝒩 : ℝ) - (W : ℝ) := by
      dsimp only [𝒯']
      exact Nat.cast_sub hW_le_N
    linarith
  obtain ⟨hlog, _⟩ := subpacketization_and_fieldSize_scaling (u := u) (g := g) hq₀ hs1 hN_eq
  have hlog' : Real.log (𝒩 : ℝ) =
      (u : ℝ) * (ℒ : ℝ) / (((s ^ q : ℕ) : ℝ) * ((q₀ : ℝ) - 1)) * Real.log (q : ℝ) := by
    dsimp only [𝒩, ℒ, q]
    simpa [Nat.cast_pow] using hlog
  refine ⟨B, hB_field, hB_fin, C_fin, 𝒯', hmds_fin, by dsimp only [𝒯', 𝒯]; omega, h𝒯'_bound,
    ?_, hlog', hB_lin⟩
  intro j
  obtain ⟨comp₀, hjc₀, hcc₀, hD₀⟩ := hrep_raw (eC j)
  refine ⟨eC ⁻¹' comp₀, ?_, ?_, ?_⟩
  · simpa using hjc₀
  · rw [← Set.ncard_image_of_injective _ eC.injective, Set.image_preimage_eq _ eC.surjective]
    exact hcc₀
  · intro D hjD hsub hD
    have hjD' : eC j ∉ eC '' D := by
      rintro ⟨x, hxD, hxeq⟩
      exact hjD (eC.injective hxeq ▸ hxD)
    have hsub' : comp₀ ⊆ eC '' D := by
      rw [← Set.image_preimage_eq comp₀ eC.surjective]
      exact Set.image_mono hsub
    have hD' : (eC '' D).ncard = 𝒯 := by
      rw [Set.ncard_image_of_injective _ eC.injective]
      exact hD
    obtain ⟨b, hlin₀, hb⟩ := hD₀ (eC '' D) hjD' hsub' hD'
    refine ⟨b, ?_, hb⟩
    rw [hasLinearRepair_map_arrayEquiv]
    exact hlin₀

/-- End-to-end instantiation of `\label{theorem:ag1}` and `\label{Lemma:inffamily}`: given
integers `1 ≤ s < r`, `u ≥ 4`, `ε > 0`, a finite field `k` of cardinality `q = q₀^2` (`q₀ ≥ 2`)
with `r < q` and `q > 2 (u + 1)^2 (r / ε)^2`, and any function field `F / k` of genus `g ≥ 2`
with `N = (q₀ - 1) g` rational places (`(u + 1) g ≤ N`) plus an extra rational place `P_inf`,
there exist a finite field `B` with `|B| ≤ (2 (q r)^2 + 2) 𝒩` and an
`(𝒩 = q^(u g), 𝒦 = 𝒩 - r, 𝒯 = 𝒩 - r + s - 1, ℒ = N s^q)_B` vector MDS code with load-balanced
`(𝒯, 𝒯')`-repair (`b ≤ (1 + ε) · ℒ / s`), compulsory helper bound
`(𝒯' : ℝ) ≤ 𝒩 - (𝒩 : ℝ) ^ ((u - 1 : ℝ) / u)`, and logarithmic subpacketization
`log 𝒩 = u ℒ / (s^q (q₀ - 1)) log q`. -/
theorem exists_ttPrimeEpsMSR_of_functionField {k F : Type*}
    [Field k] [Fintype k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {q₀ r s u N : ℕ} {ε : ℝ} (hq₀ : 2 ≤ q₀) (hk_card : Fintype.card k = q₀ ^ 2)
    (hs1 : 1 ≤ s) (hsr : s < r) (hrq : r < q₀ ^ 2) (hu : 4 ≤ u) (hε : 0 < ε)
    (hq_bound : 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < ((q₀ ^ 2 : ℕ) : ℝ))
    (hg : 2 ≤ genus k F) {P_inf : Place k F} (hP_inf : P_inf.degree = 1)
    {P : Fin N → Place k F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hP_avoid : ∀ i, P i ≠ P_inf)
    (hN_eq : N = (q₀ - 1) * genus k F) (hN_deg : (u + 1) * genus k F ≤ N) :
    let q := q₀ ^ 2
    let 𝒩 := q ^ (u * genus k F)
    let ℒ := N * s ^ q
    let 𝒯 := 𝒩 - r + s - 1
    ∃ (B : Type) (_ : Field B) (_ : Fintype B)
      (C : LinearArrayCode B (Fin 𝒩) (Fin N × (Fin q → Fin s))) (𝒯' : ℕ),
      IsMDSArrayCode C (𝒩 - r) ∧
      𝒯' ≤ 𝒯 ∧
      (𝒯' : ℝ) ≤ (𝒩 : ℝ) - (𝒩 : ℝ) ^ (((u - 1 : ℕ) : ℝ) / (u : ℝ)) ∧
      (∀ j : Fin 𝒩, ∃ compulsory : Set (Fin 𝒩), j ∉ compulsory ∧ compulsory.ncard = 𝒯' ∧
        ∀ D : Set (Fin 𝒩), j ∉ D → compulsory ⊆ D → D.ncard = 𝒯 →
          ∃ b : ℕ, HasLinearRepair C j D (fun _ ↦ b) ∧
            (b : ℝ) ≤ (1 + ε) * ((ℒ : ℝ) / (s : ℝ))) ∧
      Real.log (𝒩 : ℝ) =
        (u : ℝ) * (ℒ : ℝ) / (((s ^ q : ℕ) : ℝ) * ((q₀ : ℝ) - 1)) * Real.log (q : ℝ) ∧
      Fintype.card B ≤ (2 * (q * r) ^ 2 + 2) * 𝒩 := by
  classical
  set g := genus k F
  have hr2 : 2 ≤ r := by omega
  have hN_low : (q₀ - 1) * g ≤ N := by omega
  have hN_high : N ≤ q₀ * g := by
    have : (q₀ - 1) * g ≤ q₀ * g := Nat.mul_le_mul_right g (by omega)
    omega
  have hN_pos : 1 ≤ N := by
    have : 1 ≤ (u + 1) * g := by nlinarith
    omega
  obtain ⟨_, hcardC, hdist, hfull⟩ :=
    card_fullWeight_ge_of_functionField hF hex hq₀ hk_card hu hr2 hε hq_bound hg hP_inf
      hPinj hP hP_avoid hN_low hN_high hN_deg
  set G : Divisor k F := (((u + 1) * g - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P_inf
  have hG : ∀ i, G.coeff (P i) = 0 := fun i ↦ by simp [G, hP_avoid i]
  have hq_cast : ((q₀ ^ 2 : ℕ) : ℝ) = (q₀ : ℝ) ^ 2 := by push_cast; ring
  have hfull' : ((q₀ ^ 2 : ℝ) ^ ((u - 1) * g)) ≤
      (Nat.card {c : goppaEvalCode hP hG // hammingNorm c.1 = N} : ℝ) := by
    simpa only [hq_cast] using hfull
  exact exists_ttPrimeEpsMSR_of_outerCode hk_card hq₀ hs1 hsr hrq hu hε hg hN_eq hN_pos
    (goppaEvalCode hP hG) hcardC hdist hfull'

/-- Unconditional formalization of Theorem 3.4 (`\label{Lemma:inffamily}`, with sharp helper
count `𝒯 = 𝒩 - r + s - 1` and `1 ≤ s < r`; see `Papers/arxiv_1807_01166/README.md`): for any
integers `1 ≤ s < r`, `u ≥ 4`, and real `ε > 0`, there exists a constant square prime power
`q = q₀^2 > 2 (u + 1)^2 (r / ε)^2` and constants `C_sub > 0` (depending only on `s, q, u`) and
`C_field` (depending only on `r, q`) such that for arbitrarily large block lengths `𝒩`
(`∀ N₀, ∃ 𝒩 ≥ N₀`), there exists a finite field `B` of cardinality `|B| ≤ C_field * 𝒩` and an
`(𝒩, 𝒦 = 𝒩 - r, 𝒯 = 𝒩 - r + s - 1, ℒ = N * s^q)_B` vector MDS code with load-balanced
`(𝒯, 𝒯')`-repair (`b ≤ (1 + ε) * ℒ / s`), compulsory helper bound
`𝒯' ≤ 𝒩 - 𝒩^((u - 1) / u)`, and logarithmic subpacketization `ℒ ≤ C_sub * log 𝒩`
(in fact `log 𝒩 = u * ℒ / (s^q * (q₀ - 1)) * log q`). -/
theorem exists_infinite_ttPrimeEpsMSR_family {r s u : ℕ} {ε : ℝ}
    (hs1 : 1 ≤ s) (hsr : s < r) (hu : 4 ≤ u) (hε : 0 < ε) :
    ∃ (q₀ : ℕ), IsPrimePow q₀ ∧ 2 ≤ q₀ ∧
      let q := q₀ ^ 2
      2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < (q : ℝ) ∧
      ∃ (C_sub : ℝ) (C_field : ℕ), 0 < C_sub ∧
        ∀ N₀ : ℕ, ∃ (𝒩 N : ℕ) (B : Type) (_ : Field B) (_ : Fintype B)
          (C : LinearArrayCode B (Fin 𝒩) (Fin N × (Fin q → Fin s))) (𝒯' : ℕ),
          let ℒ := N * s ^ q
          let 𝒯 := 𝒩 - r + s - 1
          N₀ ≤ 𝒩 ∧
          IsMDSArrayCode C (𝒩 - r) ∧
          𝒯' ≤ 𝒯 ∧
          (𝒯' : ℝ) ≤ (𝒩 : ℝ) - (𝒩 : ℝ) ^ (((u - 1 : ℕ) : ℝ) / (u : ℝ)) ∧
          (∀ j : Fin 𝒩, ∃ compulsory : Set (Fin 𝒩), j ∉ compulsory ∧ compulsory.ncard = 𝒯' ∧
            ∀ D : Set (Fin 𝒩), j ∉ D → compulsory ⊆ D → D.ncard = 𝒯 →
              ∃ b : ℕ, HasLinearRepair C j D (fun _ ↦ b) ∧
                (b : ℝ) ≤ (1 + ε) * ((ℒ : ℝ) / (s : ℝ))) ∧
          (ℒ : ℝ) ≤ C_sub * Real.log (𝒩 : ℝ) ∧
          Real.log (𝒩 : ℝ) =
            (u : ℝ) * (ℒ : ℝ) / (((s ^ q : ℕ) : ℝ) * ((q₀ : ℝ) - 1)) * Real.log (q : ℝ) ∧
          Fintype.card B ≤ C_field * 𝒩 := by
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2)
  set m : ℕ := max (u + 2) (max r (B₀ + 1))
  have hm_ge1 : 1 ≤ m := by omega
  set q₀ : ℕ := 2 ^ m
  have hq₀_pp : IsPrimePow q₀ :=
    (isPrimePow_nat_iff q₀).mpr ⟨2, m, Nat.prime_two, by omega, rfl⟩
  have hm_lt_q₀ : m < q₀ := Nat.lt_two_pow_self
  have hq₀_u : u + 2 ≤ q₀ := by omega
  have hq₀ : 2 ≤ q₀ := by omega
  have hq₀_le_sq : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q₀
  have hrq : r < q₀ ^ 2 := by omega
  have hB₀_lt : B₀ < q₀ ^ 2 := by omega
  have hq_bound : 2 * ((u + 1 : ℝ) ^ 2) * ((r : ℝ) / ε) ^ 2 < ((q₀ ^ 2 : ℕ) : ℝ) := by
    have hltR : (B₀ : ℝ) < ((q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hB₀_lt
    linarith
  obtain ⟨k, hk_field, hk_fin, hk_card⟩ := exists_finiteField_card_eq_sq hq₀_pp
  let _ : DecidableEq k := Classical.decEq k
  obtain ⟨g, N_seq, C_seq, hg_mono, _, hall⟩ :=
    exists_agCode_family_over_field hk_card hu (by omega : 2 ≤ r) hε hq₀_u hq_bound
  set q : ℕ := q₀ ^ 2
  set C_sub : ℝ := (((s ^ q : ℕ) : ℝ) * ((q₀ : ℝ) - 1)) / ((u : ℝ) * Real.log (q : ℝ))
  set C_field : ℕ := 2 * (q * r) ^ 2 + 2
  have hq_ge4 : 4 ≤ q := by
    dsimp only [q]
    nlinarith
  have hsq_pos : (0 : ℝ) < ((s ^ q : ℕ) : ℝ) := by
    have : 1 ≤ s ^ q := Nat.one_le_pow q s hs1
    positivity
  have hq₀_sub_pos : (0 : ℝ) < (q₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    linarith
  have hu_pos : (0 : ℝ) < (u : ℝ) := by positivity
  have hlog_q_pos : (0 : ℝ) < Real.log (q : ℝ) := by
    apply Real.log_pos
    have : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge4
    linarith
  have hC_sub_pos : 0 < C_sub := by
    dsimp only [C_sub]
    positivity
  refine ⟨q₀, hq₀_pp, hq₀, hq_bound, C_sub, C_field, hC_sub_pos, ?_⟩
  intro N₀
  obtain ⟨hg2, hNeq, _, hcardC, hdist, hfull⟩ := hall N₀
  have hN_pos : 1 ≤ N_seq N₀ := by
    have h1 : 1 ≤ q₀ - 1 := by omega
    rw [hNeq]
    nlinarith
  have hN₀_le : N₀ ≤ q ^ (u * g N₀) := by
    have h1 : N₀ ≤ g N₀ := hg_mono.id_le N₀
    have h2 : g N₀ ≤ u * g N₀ := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : u * g N₀ < 2 ^ (u * g N₀) := Nat.lt_two_pow_self
    have h4 : 2 ^ (u * g N₀) ≤ q ^ (u * g N₀) := Nat.pow_le_pow_left (by omega : 2 ≤ q) _
    omega
  obtain ⟨B, hB_field, hB_fin, C, 𝒯', hmds, hT'T, hT'b, hrep, hlog, hBcard⟩ :=
    exists_ttPrimeEpsMSR_of_outerCode hk_card hq₀ hs1 hsr hrq hu hε hg2 hNeq hN_pos
      (C_seq N₀) hcardC hdist hfull
  have hsub_le : ((N_seq N₀ * s ^ q : ℕ) : ℝ) ≤ C_sub * Real.log ((q ^ (u * g N₀) : ℕ) : ℝ) := by
    have hmul_eq : C_sub * Real.log ((q ^ (u * g N₀) : ℕ) : ℝ) = ((N_seq N₀ * s ^ q : ℕ) : ℝ) := by
      rw [hlog]
      dsimp only [C_sub]
      field_simp [hsq_pos.ne', hq₀_sub_pos.ne', hu_pos.ne', hlog_q_pos.ne']
      dsimp only [q]
      ring
    linarith
  exact ⟨q ^ (u * g N₀), N_seq N₀, B, hB_field, hB_fin, C, 𝒯',
    hN₀_le, hmds, hT'T, hT'b, hrep, hsub_le, hlog, hBcard⟩

/-- Concrete counterexample on the RTGE--Ye--Barg code carrier (`C_out = ⊤` over `ZMod 5`,
`M = n = 5`, `r = 4`, `s = 3`, `k = 1`, `t = s + k - 1 = 3`) showing why `\label{Lemma:inffamily}`
requires `𝒯 = M - r + s - 1 = 3` rather than `M - s = 2`: with `M - s = 2` helpers, any failed
block `a₁` leaves `(M - 1) - (M - s) = 2 > r - s` uncontacted helpers and violates
`𝒯 - (M - r) + 1 = s`; likewise for `r = 2, s = 1`, `M - s = M - 1` violates `𝒯 + 1 < M`. -/
theorem ttPrimeHelperCount_counterexample :
    let C_out : LinearCode (ZMod 5) (Fin 1) := ⊤
    let M := Nat.card C_out
    let r := 4
    let s := 3
    let n := 5
    let k := n - r
    let t := s + k - 1
    let 𝒯_sharp := M - r + s - 1
    let 𝒯_paper := M - s
    M = 5 ∧ 1 ≤ s ∧ s < r ∧ k ≤ t ∧ t + 1 < n ∧
      𝒯_sharp = M - n + t ∧ 𝒯_paper < 𝒯_sharp ∧
      𝒯_paper - (M - r) + 1 ≠ s ∧
      ∀ (a₁ : C_out) (D : Set C_out), a₁ ∉ D → D.ncard = 𝒯_paper →
        r - s < ((Set.univ \ insert a₁ D) : Set C_out).ncard := by
  intro C_out M r s n k t 𝒯_sharp 𝒯_paper
  have hM : M = 5 := by
    dsimp only [M, C_out]
    rw [Nat.card_congr (LinearEquiv.ofTop (⊤ : LinearCode (ZMod 5) (Fin 1)) rfl).toEquiv]
    simp
  refine ⟨hM, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro a₁ D ha₁D hD
  have hins : (insert a₁ D).ncard = 𝒯_paper + 1 := by
    rw [Set.ncard_insert_of_notMem ha₁D (Set.toFinite D), hD]
  have hcompl : ((Set.univ \ insert a₁ D) : Set C_out).ncard = M - (𝒯_paper + 1) := by
    have h1 : (Set.univ \ insert a₁ D : Set C_out) = (insert a₁ D)ᶜ := by ext x; simp
    rw [h1, Set.ncard_compl (insert a₁ D), hins]
  omega

end MainTheorem

end Papers.arxiv_1807_01166
