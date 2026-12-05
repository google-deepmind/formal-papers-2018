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

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.EpsilonMSR
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Definitions for $\epsilon$-MSR Codes with $(\mathcal{T}, \mathcal{T}')$-Repair

Core definitions for vector MDS codes, $\epsilon$-Minimum Storage Regenerating ($\epsilon$-MSR)
codes, the $(\mathcal{T}, \mathcal{T}')$-repair property with compulsory and arbitrary helper
nodes, and the $t$-optimal repair property for inner MSR array codes.

## Main declarations

* `Papers.arxiv_1807_01166.IsEpsMSRCode` and `Papers.arxiv_1807_01166.IsGeneralEpsMSRCode`:
  linear and general exact-repair $\epsilon$-MSR array codes, reusing
  the canonical `InformationTheory.IsEpsilonMSRCode` carrier.
* `Papers.arxiv_1807_01166.HasTTPrimeRepair` and
  `Papers.arxiv_1807_01166.HasBalancedTTPrimeRepair`: the $(\mathcal{T}, \mathcal{T}')$-repair
  property with $\mathcal{T}'$ compulsory helper blocks and $\mathcal{T} - \mathcal{T}'$
  arbitrarily chosen helper blocks.
* `Papers.arxiv_1807_01166.HasTOptimalRepair`: the $t$-optimal repair property for an inner
  $(n, k)$ MSR code with subpacketization $s^n$.
* `Papers.arxiv_1807_01166.isMDSArrayCode_arrayCheckedBy_iff`: parity-check thick-column
  characterization of vector MDS codes.

## Source correspondence

* `introduction.tex` (`arXiv:1807.01166v1`):
  * `\label{Definition:emsr}`: `IsEpsMSRCode`, `IsGeneralEpsMSRCode`,
    `IsEpsMSRCode.isGeneralEpsMSRCode`, `IsEpsMSRCode.isMSRCode_of_zero`.
  * `\label{Definition:torp}`: `HasTTPrimeRepair`, `HasBalancedTTPrimeRepair`,
    `HasBalancedTTPrimeRepair.hasTTPrimeRepair`, `ttPrimeSubpacket_typo_counterexample`.
* `prelims.tex` (`arXiv:1807.01166v1`):
  * `\label{subsection:vc}`: `isMDSArrayCode_arrayCheckedBy_iff`.
* `section3_appendix.tex` (`arXiv:1807.01166v1`):
  * `\label{Definition:msrtopt}`: `HasTOptimalRepair`, `HasTOptimalRepair.isMSRCode`.

## Formalization notes

In `\label{Definition:torp}` (`introduction.tex:32`, `arXiv:1807.01166v1`), the printed
subpacketization equation $\ell = s^n$ is a copy-paste typo from the inner MSR definition
`\label{Definition:msrtopt}`; the logarithmic-subpacketization codes in the paper satisfy
$\mathcal{L} = N s^q \neq s^{\mathcal{N}}$. Per Case-1 repair (see
`Papers/arxiv_1807_01166/README.md`, `## Formalization Notes`), `HasTTPrimeRepair` and
`HasBalancedTTPrimeRepair` omit the spurious $\ell = s^n$ constraint, and
`ttPrimeSubpacket_typo_counterexample` witnesses its failure on the RTGE--Ye--Barg parameters.
-/

public section

namespace Papers.arxiv_1807_01166

open TauCeti

section Definitions

variable {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]

/-- An `(n, k)` MDS array code `C` of subpacketization `ℓ = Fintype.card α` is a linear
`ε`-MSR code (`ε ≥ 0`) with `t` helper nodes (`k ≤ t ≤ n - 1`) if every single failed node
can be linearly exact-repaired from any `t` helper nodes by downloading at most
`(1 + ε) * ℓ / (t - k + 1)` symbols over `F` from each contacted helper node.
Setting `t = n - 1` recovers the full-helper definition (`t - k + 1 = n - k`).
Reuses the canonical `InformationTheory.IsEpsilonMSRCode` predicate. -/
abbrev IsEpsMSRCode (C : LinearArrayCode F ν α) (k t : ℕ) (ε : ℝ) : Prop :=
  PaperLib.InformationTheory.IsEpsilonMSRCode C k t ε

/-- Definitional unfolding of `IsEpsMSRCode`. -/
theorem isEpsMSRCode_def (C : LinearArrayCode F ν α) (k t : ℕ) (ε : ℝ) :
    IsEpsMSRCode C k t ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ t ∧ t + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = t →
          ∃ β : D → ℕ, HasLinearRepair C j D β ∧
            ∀ i : D, (β i : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((t - k + 1 : ℕ) : ℝ)) := by
  simpa only [mul_div_assoc] using PaperLib.InformationTheory.isEpsilonMSRCode_iff C k t ε

/-- General (possibly nonlinear) exact-repair `ε`-MSR property. -/
def IsGeneralEpsMSRCode (C : LinearArrayCode F ν α) (k t : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ t ∧ t + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
    ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = t →
      ∃ β : D → ℕ, HasExactRepair (C : Set (ν → (α → F))) j D β ∧
        ∀ i : D, (β i : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((t - k + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `IsGeneralEpsMSRCode`. -/
theorem isGeneralEpsMSRCode_def (C : LinearArrayCode F ν α) (k t : ℕ) (ε : ℝ) :
    IsGeneralEpsMSRCode C k t ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ t ∧ t + 1 ≤ Fintype.card ν ∧ 0 ≤ ε ∧
        ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = t →
          ∃ β : D → ℕ, HasExactRepair (C : Set (ν → (α → F))) j D β ∧
            ∀ i : D, (β i : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((t - k + 1 : ℕ) : ℝ)) :=
  Iff.rfl

/-- Every linear `ε`-MSR code satisfies the general exact-repair `ε`-MSR property. -/
theorem IsEpsMSRCode.isGeneralEpsMSRCode {C : LinearArrayCode F ν α} {k t : ℕ} {ε : ℝ}
    (h : IsEpsMSRCode C k t ε) : IsGeneralEpsMSRCode C k t ε := by
  rw [isEpsMSRCode_def] at h
  rcases h with ⟨hmds, hk, hkt, htn, hε, hrep⟩
  refine ⟨hmds, hk, hkt, htn, hε, fun j D hjD hD ↦ ?_⟩
  obtain ⟨β, hlin, hbw⟩ := hrep j D hjD hD
  exact ⟨β, hlin.hasExactRepair, hbw⟩

/-- At `ε = 0`, a `0`-MSR code automatically satisfies `(t - k + 1) ∣ Fintype.card α` and is an
MSR code in the sense of `TauCeti.IsMSRCode`. -/
theorem IsEpsMSRCode.isMSRCode_of_zero {C : LinearArrayCode F ν α} {k t : ℕ}
    (h : IsEpsMSRCode C k t 0) :
    IsMSRCode C k t := by
  classical
  have h' := (isEpsMSRCode_def C k t 0).mp h
  rcases h' with ⟨hmds, hk, hkt, htn, -, hrep⟩
  have hs_pos : 0 < t - k + 1 := by omega
  have hdiv : (t - k + 1) ∣ Fintype.card α := by
    have ⟨j₀⟩ : Nonempty ν := Fintype.card_pos_iff.mp (by omega)
    have hcard_erase : t ≤ (Finset.univ.erase j₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
      omega
    obtain ⟨Dfin, hDsub, hDfin_card⟩ := Finset.exists_subset_card_eq hcard_erase
    let D : Set ν := (Dfin : Set ν)
    have hjD : j₀ ∉ D := fun hj ↦ (Finset.notMem_erase j₀ Finset.univ) (hDsub hj)
    have hD : D.ncard = t := by rw [Set.ncard_coe_finset, hDfin_card]
    obtain ⟨β, hlin, hbw⟩ := hrep j₀ D hjD hD
    have _ : Fintype D := Fintype.ofFinite D
    have hD_card : Fintype.card D = t := by rwa [Set.fintypeCard_eq_ncard]
    have h_each : ∀ i : D, (t - k + 1) * β i ≤ Fintype.card α := by
      intro i
      have hi := hbw i
      simp only [add_zero, one_mul] at hi
      have hs_posR : (0 : ℝ) < ((t - k + 1 : ℕ) : ℝ) := by exact_mod_cast hs_pos
      rw [le_div_iff₀ hs_posR, mul_comm] at hi
      exact_mod_cast hi
    have hsum_le : ∑ i : D, (t - k + 1) * β i ≤ ∑ _i : D, Fintype.card α :=
      Finset.sum_le_sum fun i _ ↦ h_each i
    have hsum_ge : ∑ _i : D, Fintype.card α ≤ ∑ i : D, (t - k + 1) * β i := by
      have hcut := hmds.linear_cutSet_bound hk hD hkt hlin
      rw [Finset.mul_sum] at hcut
      rw [Finset.sum_const, Finset.card_univ, hD_card, smul_eq_mul]
      exact hcut
    have hsum_eq : ∑ i : D, (t - k + 1) * β i = ∑ _i : D, Fintype.card α :=
      le_antisymm hsum_le hsum_ge
    have hall_eq :=
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ h_each i)).mp hsum_eq
    have ⟨i₀, hi₀⟩ : Dfin.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨β ⟨i₀, hi₀⟩, (hall_eq ⟨i₀, hi₀⟩ (Finset.mem_univ _)).symm⟩
  exact PaperLib.InformationTheory.IsEpsilonMSRCode.isMSRCode_of_zero_of_dvd h hdiv

/-- The `(T, T')`-repair property: for fixed `k ≤ T < n - 1` and
`s = T - k + 1`, an `(n, k)` MDS array code `C` of subpacketization `ℓ = Fintype.card α` has the
`(T, T')`-repair property with parameter `ε ≥ 0` if every node `j` admits a set of `T'`
compulsory helper nodes such that any `T` surviving nodes containing those `T'` compulsory
nodes can linearly exact-repair `j` by downloading at most `(1 + ε) * ℓ / s` symbols per
contacted helper node. The literal `\ell = s^n` text in `\label{Definition:torp}`
(`introduction.tex:32`) is omitted per Case-1 repair (see `README.md` `## Formalization Notes`),
as logarithmic-subpacketization codes satisfy `ℒ = N s^q ≠ s^𝒩`. -/
def HasTTPrimeRepair (C : LinearArrayCode F ν α) (k T T' : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ T ∧ T + 1 < Fintype.card ν ∧ T' ≤ T ∧ 0 ≤ ε ∧
    ∀ j : ν, ∃ compulsory : Set ν, j ∉ compulsory ∧ compulsory.ncard = T' ∧
      ∀ D : Set ν, j ∉ D → compulsory ⊆ D → D.ncard = T →
        ∃ β : D → ℕ, HasLinearRepair C j D β ∧
          ∀ i : D, (β i : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((T - k + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `HasTTPrimeRepair`. -/
theorem hasTTPrimeRepair_def (C : LinearArrayCode F ν α) (k T T' : ℕ) (ε : ℝ) :
    HasTTPrimeRepair C k T T' ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ T ∧ T + 1 < Fintype.card ν ∧ T' ≤ T ∧ 0 ≤ ε ∧
        ∀ j : ν, ∃ compulsory : Set ν, j ∉ compulsory ∧ compulsory.ncard = T' ∧
          ∀ D : Set ν, j ∉ D → compulsory ⊆ D → D.ncard = T →
            ∃ β : D → ℕ, HasLinearRepair C j D β ∧
              ∀ i : D,
                (β i : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((T - k + 1 : ℕ) : ℝ)) :=
  Iff.rfl

/-- Load-balanced `(T, T')`-repair property where every contacted helper node sends the exact
same number of symbols `b ≤ (1 + ε) * ℓ / s`. As in `HasTTPrimeRepair`, the literal `\ell = s^n`
text in `\label{Definition:torp}` (`introduction.tex:32`) is omitted per Case-1 repair (see
`README.md` `## Formalization Notes`), since logarithmic-subpacketization codes have
`ℒ = N s^q ≠ s^𝒩`. -/
def HasBalancedTTPrimeRepair (C : LinearArrayCode F ν α) (k T T' : ℕ) (ε : ℝ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ T ∧ T + 1 < Fintype.card ν ∧ T' ≤ T ∧ 0 ≤ ε ∧
    ∀ j : ν, ∃ compulsory : Set ν, j ∉ compulsory ∧ compulsory.ncard = T' ∧
      ∀ D : Set ν, j ∉ D → compulsory ⊆ D → D.ncard = T →
        ∃ b : ℕ, HasLinearRepair C j D (fun _ ↦ b) ∧
          (b : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((T - k + 1 : ℕ) : ℝ))

/-- Definitional unfolding of `HasBalancedTTPrimeRepair`. -/
theorem hasBalancedTTPrimeRepair_def (C : LinearArrayCode F ν α) (k T T' : ℕ) (ε : ℝ) :
    HasBalancedTTPrimeRepair C k T T' ε ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ T ∧ T + 1 < Fintype.card ν ∧ T' ≤ T ∧ 0 ≤ ε ∧
        ∀ j : ν, ∃ compulsory : Set ν, j ∉ compulsory ∧ compulsory.ncard = T' ∧
          ∀ D : Set ν, j ∉ D → compulsory ⊆ D → D.ncard = T →
            ∃ b : ℕ, HasLinearRepair C j D (fun _ ↦ b) ∧
              (b : ℝ) ≤ (1 + ε) * ((Fintype.card α : ℝ) / ((T - k + 1 : ℕ) : ℝ)) :=
  Iff.rfl

/-- A load-balanced `(T, T')`-repair scheme immediately yields `HasTTPrimeRepair`. -/
theorem HasBalancedTTPrimeRepair.hasTTPrimeRepair {C : LinearArrayCode F ν α}
    {k T T' : ℕ} {ε : ℝ} (h : HasBalancedTTPrimeRepair C k T T' ε) :
    HasTTPrimeRepair C k T T' ε := by
  rcases h with ⟨hmds, hk, hkt, htn, hTT', hε, hrep⟩
  refine ⟨hmds, hk, hkt, htn, hTT', hε, fun j ↦ ?_⟩
  obtain ⟨comp, hjc, hcc, hD⟩ := hrep j
  refine ⟨comp, hjc, hcc, fun D hjD hsub hDc ↦ ?_⟩
  obtain ⟨b, hlin, hb⟩ := hD D hjD hsub hDc
  exact ⟨fun _ ↦ b, hlin, fun _ ↦ hb⟩

/-- The `t`-optimal repair property: for fixed `k ≤ t < n - 1`,
`s = t - k + 1`, and subpacketization `ℓ = s ^ n`, an `(n, k)` MDS array code `C` has the
`t`-optimal repair property if every node `j` can be linearly exact-repaired from any `t`
helper nodes by downloading `ℓ / s` symbols from each contacted helper node. -/
def HasTOptimalRepair (C : LinearArrayCode F ν α) (k t : ℕ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ t ∧ t + 1 < Fintype.card ν ∧
    Fintype.card α = (t - k + 1) ^ Fintype.card ν ∧
      ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = t →
        HasLinearRepair C j D (fun _ ↦ Fintype.card α / (t - k + 1))

/-- Definitional unfolding of `HasTOptimalRepair`. -/
theorem hasTOptimalRepair_def (C : LinearArrayCode F ν α) (k t : ℕ) :
    HasTOptimalRepair C k t ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ t ∧ t + 1 < Fintype.card ν ∧
        Fintype.card α = (t - k + 1) ^ Fintype.card ν ∧
          ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = t →
            HasLinearRepair C j D (fun _ ↦ Fintype.card α / (t - k + 1)) :=
  Iff.rfl

/-- Every code with the `t`-optimal repair property is an MSR code (`TauCeti.IsMSRCode`). -/
theorem HasTOptimalRepair.isMSRCode {C : LinearArrayCode F ν α} {k t : ℕ}
    (h : HasTOptimalRepair C k t) : IsMSRCode C k t := by
  rcases h with ⟨hmds, hk, hkt, htn, hα, hrep⟩
  have hn_pos : 0 < Fintype.card ν := by omega
  have hdiv : (t - k + 1) ∣ Fintype.card α := by
    rw [hα]
    exact dvd_pow_self _ hn_pos.ne'
  refine ⟨hmds, hk, hkt, by omega, dvd_mul_of_dvd_right hdiv t, fun j D hjD hD ↦ ?_⟩
  refine ⟨fun _ ↦ Fintype.card α / (t - k + 1), hrep j D hjD hD, ?_⟩
  have _ : Fintype D := Fintype.ofFinite D
  have hD_card : Fintype.card D = t := by rwa [Set.fintypeCard_eq_ncard]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, hD_card, smul_eq_mul]
  calc
    (t - k + 1) * (t * (Fintype.card α / (t - k + 1)))
        = t * ((t - k + 1) * (Fintype.card α / (t - k + 1))) := by ring
    _ = t * Fintype.card α := by rw [Nat.mul_div_cancel' hdiv]

/-- Parity-check thick-column characterization of vector MDS codes:
a parity-check matrix `H : Matrix ρ (ν × α) F` with `(n - k) * ℓ` rows defines an `(n, k)`
MDS array code if and only if for every subset `S` of `n - k` nodes, the corresponding
thick-column submatrix is injective. -/
theorem isMDSArrayCode_arrayCheckedBy_iff {ρ : Type*} [Fintype ρ]
    (H : Matrix ρ (ν × α) F) (k : ℕ) (hk : k ≤ Fintype.card ν)
    (hρ : Fintype.card ρ = (Fintype.card ν - k) * Fintype.card α) :
    IsMDSArrayCode (arrayCheckedBy H) k ↔
      ∀ Fset : Finset ν, Fset.card = Fintype.card ν - k →
        Function.Injective
          (H.submatrix id (fun p : Fset × α ↦ (p.1.1, p.2))).mulVecLin :=
  isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective H k hk hρ

end Definitions

/-- Concrete counterexample showing that the literal subpacketization constraint `ℓ = s^n`
printed in `\label{Definition:torp}` (`introduction.tex:32`) fails on the RTGE--Ye--Barg
construction (`ℒ = N * s^q`, `𝒩 = M`): both on a small concrete parameter tuple
(`N = 3, q = 5, M = 5, s = 2`: `3 * 2^5 = 96 ≠ 32 = 2^5`, witnessed directly on the canonical
subpacketization carrier `Fin 3 × (Fin 5 → Fin 2)`) and whenever `N ≥ 2` and `s = 1`
(`N * 1^q = N ≠ 1 = 1^M`). -/
theorem ttPrimeSubpacket_typo_counterexample :
    Fintype.card (Fin 3 × (Fin 5 → Fin 2)) ≠ 2 ^ Fintype.card (Fin 5) ∧
    (3 * 2 ^ 5 ≠ 2 ^ 5) ∧
    ∀ (N q M : ℕ), 2 ≤ N → N * 1 ^ q ≠ 1 ^ M := by
  refine ⟨?_, by decide, fun N q M hN ↦ ?_⟩
  · simp [Fintype.card_prod, Fintype.card_fin]
  · simp only [one_pow, mul_one]
    omega

end Papers.arxiv_1807_01166
