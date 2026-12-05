module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis, "McShane-Whitney extensions
   in constructive analysis", arXiv:1804.06757 (v5), https://arxiv.org/abs/1804.06757, DOI:
   https://doi.org/10.23638/LMCS-16(1:18)2020. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1804_06757.LipschitzConstants

/-!
# McShane-Whitney Extensions, Pairs, and Constructive Metric Spaces

Formalization of the first half of Subsection 2.1 (`\label{S:MW}`, `\label{s:metric}`, lines
852--983, together with the classical nonemptiness characterization from lines 280--306) of Iosif
Petrakis, *"McShane-Whitney extensions in constructive analysis"* (`arXiv:1804.06757v5`), proved
under standard Lean axioms: lower and upper McShane--Whitney extensions, constructive
McShane--Whitney pairs and their `1`-Lipschitz characterization, Brouwerian reverse-mathematics
witnesses for McShane--Whitney extensions on `ℝ`, the constructive McShane--Whitney extension and
uniqueness theorem (together with its `IsLUB`/`IsGLB` counterpart), Bishop compactness, Bishop
boundedness, local compactness, local total boundedness, locatedness, and sufficient conditions for
McShane--Whitney pairs.

## Source correspondence (`Papers.arxiv_1804_06757`)

* Introduction (lines 280--306) & `\label{def: MW}` (Def. 2.1 & lines 863--873) — `mwLowerExt`,
  `mwUpperExt`, `mwLowerExt_domRestrict`, `mwUpperExt_domRestrict`,
  `mwUpperExt_eq_neg_mwLowerExt_neg`, `mwLowerExt_eq_neg_mwUpperExt_neg`, `IsMcShaneWhitneyPair`,
  `isMcShaneWhitneyPair_iff_lip_one`, `IsMcShaneWhitneyPair.isConstructiveSup_mwLowerExt`,
  `IsMcShaneWhitneyPair.isConstructiveInf_mwUpperExt`, `isMcShaneWhitneyPair_of_nonempty`,
  `isMcShaneWhitneyPair_iff_nonempty`, `not_isMcShaneWhitneyPair_empty`.
* `\label{rem: pem2}` (Rem. 2.2, lines 879--893) —
  `mwLowerExt_pemWitnessInclusion_two_eq_zero_iff`,
  `mwLowerExt_pemWitnessInclusion_two_eq_neg_two_iff`,
  `mwLowerExt_pemWitnessInclusion_two_dichotomy`, `em_of_forall_isMcShaneWhitneyPair_real`.
* `\label{thm: MW}` (Thm. 2.3 & lines 902--948) — `mcShaneWhitney_extension_of_isLUB_of_isGLB`,
  `mwLowerExt_isRealLipschitzWith`, `mwUpperExt_isRealLipschitzWith`, `mwLowerExt_coe`,
  `mwUpperExt_coe`, `mwLowerExt_le_of_extension`, `le_mwUpperExt_of_extension`,
  `mwLowerExt_le_and_le_mwUpperExt_of_extension`, `mwExt_pair_unique`,
  `mcShaneWhitney_extension`.
* `\label{def: compact}` (Def. 2.4, lines 954--960) — `IsBishopCompact`,
  `isBishopCompact_iff_isCompact`, `IsBishopBounded`, `IsBishopLocallyCompact`,
  `isBishopLocallyCompact_of_properSpace`, `isBishopLocallyCompact_iff_properSpace`,
  `IsLocallyTotallyBoundedSet`, `IsLocallyTotallyBounded`,
  `IsBishopLocallyCompact.isLocallyTotallyBounded`, `isLocallyTotallyBounded_iff_univ`,
  `IsLocated`, `IsLocated.isConstructiveInf_infDist`, `isLocated_iff_nonempty`.
* `\label{prp: examples}` (Prop. 2.5, lines 964--983) —
  `isMcShaneWhitneyPair_of_totallyBounded`,
  `isMcShaneWhitneyPair_of_totallyBounded_univ_of_isLocated`,
  `isMcShaneWhitneyPair_of_isLocallyTotallyBounded`,
  `isMcShaneWhitneyPair_of_isBishopLocallyCompact`.
-/

public section

namespace Papers.arxiv_1804_06757

open Metric Set
open scoped Pointwise

/-! ### McShane-Whitney extensions and McShane-Whitney pairs -/

section McShaneWhitneyDefs
variable {X : Type*} [PseudoMetricSpace X]

/-- Lower McShane--Whitney extension $g^* : X \to \mathbb{R}$ of `g : A → ℝ` at scale `σ`,
defined pointwise by $g^*(x) = \sup \{g(a) - \sigma \, \mathrm{dist}(x, a) \mid a \in A\}$. When
the range is empty or unbounded above, `sSup` evaluates to the totalized default `0`. -/
noncomputable def mwLowerExt (A : Set X) (σ : ℝ) (g : A → ℝ) (x : X) : ℝ :=
  sSup (Set.range fun a : A ↦ g a - σ * dist x a)

/-- Upper McShane--Whitney extension ${}^*g : X \to \mathbb{R}$ of `g : A → ℝ` at scale `σ`,
defined pointwise by ${}^*g(x) = \inf \{g(a) + \sigma \, \mathrm{dist}(x, a) \mid a \in A\}$. When
the range is empty or unbounded below, `sInf` evaluates to the totalized default `0`. -/
noncomputable def mwUpperExt (A : Set X) (σ : ℝ) (g : A → ℝ) (x : X) : ℝ :=
  sInf (Set.range fun a : A ↦ g a + σ * dist x a)

/-- Constructive McShane--Whitney pair predicate on `(X, A)`: for every `σ > 0`, every
`σ`-Lipschitz function `g : A → ℝ`, and every `x : X`, the lower and upper McShane--Whitney
defining sets admit constructive supremum and constructive infimum in `ℝ`, respectively. -/
def IsMcShaneWhitneyPair (A : Set X) : Prop :=
  ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsRealLipschitzWith σ g → ∀ x : X,
    (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a) s) ∧
    (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a) i)

lemma mwLowerExt_def (A : Set X) (σ : ℝ) (g : A → ℝ) :
    mwLowerExt A σ g = fun x : X ↦ sSup (Set.range fun a : A ↦ g a - σ * dist x a) := by rfl
lemma mwLowerExt_apply (A : Set X) (σ : ℝ) (g : A → ℝ) (x : X) :
    mwLowerExt A σ g x = sSup (Set.range fun a : A ↦ g a - σ * dist x a) := by rfl
lemma mwUpperExt_def (A : Set X) (σ : ℝ) (g : A → ℝ) :
    mwUpperExt A σ g = fun x : X ↦ sInf (Set.range fun a : A ↦ g a + σ * dist x a) := by rfl
lemma mwUpperExt_apply (A : Set X) (σ : ℝ) (g : A → ℝ) (x : X) :
    mwUpperExt A σ g x = sInf (Set.range fun a : A ↦ g a + σ * dist x a) := by rfl
lemma isMcShaneWhitneyPair_def (A : Set X) :
    IsMcShaneWhitneyPair A =
      ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsRealLipschitzWith σ g → ∀ x : X,
        (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a) s) ∧
        (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a) i) := by rfl
@[simp, grind =] lemma isMcShaneWhitneyPair_iff {A : Set X} :
    IsMcShaneWhitneyPair A ↔
      ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsRealLipschitzWith σ g → ∀ x : X,
        (∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a) s) ∧
        (∃ i : ℝ, IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a) i) := Iff.rfl

/-- For the restriction `A.domRestrict h` of an ambient function `h : X → ℝ`, `mwLowerExt`
coincides with `paschHausdorffUpperOn`. -/
theorem mwLowerExt_domRestrict (A : Set X) (σ : ℝ) (h : X → ℝ) :
    mwLowerExt A σ (A.domRestrict h) = paschHausdorffUpperOn σ A h := by
  ext x; rw [mwLowerExt_apply, paschHausdorffUpperOn_apply, Set.image_eq_range]; rfl
lemma mwLowerExt_domRestrict_apply (A : Set X) (σ : ℝ) (h : X → ℝ) (x : X) :
    mwLowerExt A σ (A.domRestrict h) x = paschHausdorffUpperOn σ A h x :=
  congr_fun (mwLowerExt_domRestrict A σ h) x

/-- For the restriction `A.domRestrict h` of an ambient function `h : X → ℝ`, `mwUpperExt`
coincides with `paschHausdorffLowerOn`. -/
theorem mwUpperExt_domRestrict (A : Set X) (σ : ℝ) (h : X → ℝ) :
    mwUpperExt A σ (A.domRestrict h) = paschHausdorffLowerOn σ A h := by
  ext x; rw [mwUpperExt_apply, paschHausdorffLowerOn_apply, Set.image_eq_range]; rfl
lemma mwUpperExt_domRestrict_apply (A : Set X) (σ : ℝ) (h : X → ℝ) (x : X) :
    mwUpperExt A σ (A.domRestrict h) x = paschHausdorffLowerOn σ A h x :=
  congr_fun (mwUpperExt_domRestrict A σ h) x

/-- Pointwise duality ${}^*g(x) = -((-g)^*(x))$ relating the upper and lower McShane--Whitney
extensions. -/
theorem mwUpperExt_eq_neg_mwLowerExt_neg (A : Set X) (σ : ℝ) (g : A → ℝ) (x : X) :
    mwUpperExt A σ g x = -mwLowerExt A σ (-g) x := by
  have hset : (Set.range fun a : A ↦ (-g) a - σ * dist x a) =
      -(Set.range fun a : A ↦ g a + σ * dist x a) := by
    ext r; simp only [Set.mem_range, Set.mem_neg, Pi.neg_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, ha⟩ ↦ ⟨a, by linarith⟩⟩
  rw [mwLowerExt_apply, hset, Real.sSup_neg, neg_neg, mwUpperExt_apply]

/-- Pointwise duality $g^*(x) = -({}^*(-g)(x))$ relating the lower and upper McShane--Whitney
extensions. -/
theorem mwLowerExt_eq_neg_mwUpperExt_neg (A : Set X) (σ : ℝ) (g : A → ℝ) (x : X) :
    mwLowerExt A σ g x = -mwUpperExt A σ (-g) x := by
  rw [mwUpperExt_eq_neg_mwLowerExt_neg, neg_neg, neg_neg]

/-- Reduction of the McShane--Whitney pair condition to `1`-Lipschitz lower extensions: `(X, A)`
is a McShane--Whitney pair if and only if for every `1`-Lipschitz `g : A → ℝ` and `x : X`, the
set `{g a - dist x a | a : A}` admits a constructive supremum in `ℝ`. -/
theorem isMcShaneWhitneyPair_iff_lip_one {A : Set X} :
    IsMcShaneWhitneyPair A ↔
      ∀ g : A → ℝ, IsRealLipschitzWith 1 g → ∀ x : X,
        ∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - dist x a) s := by
  constructor
  · intro hMW g hg x
    simpa only [one_mul] using (isMcShaneWhitneyPair_iff.mp hMW 1 zero_lt_one g hg x).1
  · intro h1
    have hlow : ∀ σ : ℝ, 0 < σ → ∀ g : A → ℝ, IsRealLipschitzWith σ g → ∀ x : X,
        ∃ s : ℝ, IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a) s := by
      intro σ hσ g hg x
      have hg1 : IsRealLipschitzWith 1 (σ⁻¹ • g) := by
        have hsm := hg.smul σ⁻¹
        rwa [abs_of_pos (inv_pos.mpr hσ), inv_mul_cancel₀ hσ.ne'] at hsm
      obtain ⟨s, hs⟩ := h1 (σ⁻¹ • g) hg1 x
      refine ⟨σ * s, ?_⟩
      rw [← Set.image_univ] at hs
      have hmul := (isConstructiveSup_image_mul_left_iff_of_pos hσ).mpr hs
      rw [Set.image_univ] at hmul
      have hfun : (fun a : A ↦ σ * ((σ⁻¹ • g) a - dist x a)) =
          fun a : A ↦ g a - σ * dist x a := by
        ext a; simp only [Pi.smul_apply, smul_eq_mul, mul_sub, ← mul_assoc,
          mul_inv_cancel₀ hσ.ne', one_mul]
      rwa [hfun] at hmul
    refine isMcShaneWhitneyPair_iff.mpr fun σ hσ g hg x ↦ ⟨hlow σ hσ g hg x, ?_⟩
    obtain ⟨s, hs⟩ := hlow σ hσ (-g) hg.neg x
    refine ⟨-s, ?_⟩
    have hfun : (Set.range fun a : A ↦ (-g) a - σ * dist x a) =
        (fun a : A ↦ -(g a + σ * dist x a)) '' Set.univ := by
      rw [Set.image_univ]; ext r; simp only [Set.mem_range, Pi.neg_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, ha⟩ ↦ ⟨a, by linarith⟩⟩
    rw [hfun, show s = -(-s) from (neg_neg s).symm] at hs
    have hinf := isConstructiveSup_image_neg_iff.mp hs
    rwa [Set.image_univ] at hinf

/-- Every McShane--Whitney pair `(X, A)` attains a constructive supremum equal to
`mwLowerExt A σ g x` for every `σ`-Lipschitz map `g : A → ℝ` (including `σ = 0`). -/
theorem IsMcShaneWhitneyPair.isConstructiveSup_mwLowerExt {A : Set X}
    (hMW : IsMcShaneWhitneyPair A) {σ : ℝ} {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    IsConstructiveSup (Set.range fun a : A ↦ g a - σ * dist x a) (mwLowerExt A σ g x) := by
  rcases eq_or_lt_of_le hg.nonneg with rfl | hσpos
  · obtain ⟨_, hs₀⟩ :=
      (isMcShaneWhitneyPair_iff.mp hMW 1 zero_lt_one (Function.const A 0)
        (isRealLipschitzWith_const zero_le_one 0) x).1
    obtain ⟨_, ⟨a₀, rfl⟩⟩ := hs₀.nonempty
    have hset : (Set.range fun a : A ↦ g a - 0 * dist x a) = {g a₀} := by
      ext r; simp only [Set.mem_range, zero_mul, sub_zero, Set.mem_singleton_iff]
      refine ⟨fun ⟨a, hr⟩ ↦ ?_, fun hr ↦ ⟨a₀, hr.symm⟩⟩
      have hd := hg.dist_le_mul a a₀
      rw [zero_mul, Real.dist_eq] at hd
      linarith [(abs_le.mp hd).1, (abs_le.mp hd).2]
    have hsing := isConstructiveSup_singleton (g a₀)
    rw [mwLowerExt_apply, hset, hsing.csSup_eq]
    exact hsing
  · obtain ⟨s, hs⟩ := (isMcShaneWhitneyPair_iff.mp hMW σ hσpos g hg x).1
    rwa [mwLowerExt_apply, hs.csSup_eq]

/-- Every McShane--Whitney pair `(X, A)` attains a constructive infimum equal to
`mwUpperExt A σ g x` for every `σ`-Lipschitz map `g : A → ℝ` (including `σ = 0`). -/
theorem IsMcShaneWhitneyPair.isConstructiveInf_mwUpperExt {A : Set X}
    (hMW : IsMcShaneWhitneyPair A) {σ : ℝ} {g : A → ℝ} (hg : IsRealLipschitzWith σ g) (x : X) :
    IsConstructiveInf (Set.range fun a : A ↦ g a + σ * dist x a) (mwUpperExt A σ g x) := by
  have hsup := hMW.isConstructiveSup_mwLowerExt hg.neg x
  have hfun : (Set.range fun a : A ↦ (-g) a - σ * dist x a) =
      (fun a : A ↦ -(g a + σ * dist x a)) '' Set.univ := by
    rw [Set.image_univ]; ext r; simp only [Set.mem_range, Pi.neg_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, ha⟩ ↦ ⟨a, by linarith⟩⟩
  rw [mwUpperExt_eq_neg_mwLowerExt_neg]
  rw [hfun, show mwLowerExt A σ (-g) x = -(-mwLowerExt A σ (-g) x) from (neg_neg _).symm] at hsup
  have hinf := isConstructiveSup_image_neg_iff.mp hsup
  rwa [Set.image_univ] at hinf

/-- Under standard Lean axioms, every nonempty subset `A ⊆ X` forms a McShane--Whitney pair
`(X, A)` via the upper bound $g(a') + \mathrm{dist}(x, a')$ for any fixed $a' \in A$. -/
theorem isMcShaneWhitneyPair_of_nonempty {A : Set X} (hA : A.Nonempty) :
    IsMcShaneWhitneyPair A := by
  obtain ⟨a₀, ha₀⟩ := hA
  let a' : A := ⟨a₀, ha₀⟩
  refine isMcShaneWhitneyPair_iff_lip_one.mpr fun g hg x ↦ ?_
  have hne : (Set.range fun a : A ↦ g a - dist x a).Nonempty := ⟨g a' - dist x a', a', rfl⟩
  have hbdd : BddAbove (Set.range fun a : A ↦ g a - dist x a) := by
    refine ⟨g a' + dist x a', ?_⟩
    rintro _ ⟨a, rfl⟩
    have hd := hg.dist_le_mul a a'
    rw [one_mul, Subtype.dist_eq, Real.dist_eq] at hd
    have htri : dist (a : X) (a' : X) ≤ dist x a + dist x a' :=
      dist_triangle_left (a : X) (a' : X) x
    linarith [(abs_le.mp hd).2]
  exact exists_isConstructiveSup_of_nonempty_of_bddAbove hne hbdd

/-- On a nonempty pseudometric space `X` (under standard Lean axioms), `(X, A)` is a
McShane--Whitney pair if and only if `A` is nonempty. -/
theorem isMcShaneWhitneyPair_iff_nonempty [Nonempty X] {A : Set X} :
    IsMcShaneWhitneyPair A ↔ A.Nonempty := by
  refine ⟨fun hMW ↦ ?_, isMcShaneWhitneyPair_of_nonempty⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨_, hs⟩ := isMcShaneWhitneyPair_iff_lip_one.mp hMW
    (Function.const A 0) (isRealLipschitzWith_const zero_le_one 0) x₀
  obtain ⟨_, a, _⟩ := hs.nonempty
  exact ⟨a.1, a.2⟩

/-- On a nonempty pseudometric space `X`, the empty set never forms a McShane--Whitney pair. -/
theorem not_isMcShaneWhitneyPair_empty [Nonempty X] :
    ¬ IsMcShaneWhitneyPair (∅ : Set X) := by
  rw [isMcShaneWhitneyPair_iff_nonempty]
  exact Set.not_nonempty_empty

end McShaneWhitneyDefs

/-! ### Brouwerian witness evaluation for McShane-Whitney extensions -/

section PemWitness

private lemma neg_two_mem_pemWitnessMWSet (P : Prop) :
    (-2 : ℝ) ∈ Set.range (fun a : pemWitnessSet P ↦
      pemWitnessInclusion P a - dist (2 : ℝ) a) := by
  refine ⟨⟨0, zero_mem_pemWitnessSet P⟩, ?_⟩
  dsimp only
  rw [pemWitnessInclusion_apply, Real.dist_eq]; norm_num

private lemma zero_mem_pemWitnessMWSet_of_prop {P : Prop} (hp : P) :
    (0 : ℝ) ∈ Set.range (fun a : pemWitnessSet P ↦
      pemWitnessInclusion P a - dist (2 : ℝ) a) := by
  refine ⟨⟨1, one_mem_pemWitnessSet_iff.mpr hp⟩, ?_⟩
  dsimp only
  rw [pemWitnessInclusion_apply, Real.dist_eq]; norm_num

private lemma zero_mem_upperBounds_pemWitnessMWSet (P : Prop) :
    (0 : ℝ) ∈ upperBounds (Set.range fun a : pemWitnessSet P ↦
      pemWitnessInclusion P a - dist (2 : ℝ) a) := by
  rintro _ ⟨a, rfl⟩
  dsimp only
  rcases mem_pemWitnessSet_iff.mp a.2 with ha0 | ⟨ha1, -⟩
  · rw [pemWitnessInclusion_apply, ha0, Real.dist_eq]; norm_num
  · rw [pemWitnessInclusion_apply, ha1, Real.dist_eq]; norm_num

private lemma neg_two_mem_upperBounds_pemWitnessMWSet_of_not {P : Prop} (hnp : ¬ P) :
    (-2 : ℝ) ∈ upperBounds (Set.range fun a : pemWitnessSet P ↦
      pemWitnessInclusion P a - dist (2 : ℝ) a) := by
  rintro _ ⟨a, rfl⟩
  dsimp only
  rcases mem_pemWitnessSet_iff.mp a.2 with ha0 | ⟨_, hp⟩
  · rw [pemWitnessInclusion_apply, ha0, Real.dist_eq]; norm_num
  · exact (hnp hp).elim

/-- On `pemWitnessSet P`, the `1`-Lipschitz lower McShane--Whitney extension of
`pemWitnessInclusion P` evaluated at `2` equals `0` if and only if `P` holds. -/
theorem mwLowerExt_pemWitnessInclusion_two_eq_zero_iff {P : Prop} :
    mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2 = 0 ↔ P := by
  rw [mwLowerExt_apply]
  simp only [one_mul]
  constructor
  · intro h0
    by_contra hnp
    have hle : sSup (Set.range fun a : pemWitnessSet P ↦
        pemWitnessInclusion P a - dist (2 : ℝ) a) ≤ -2 :=
      csSup_le ⟨-2, neg_two_mem_pemWitnessMWSet P⟩
        (neg_two_mem_upperBounds_pemWitnessMWSet_of_not hnp)
    linarith
  · intro hp
    exact le_antisymm
      (csSup_le ⟨-2, neg_two_mem_pemWitnessMWSet P⟩ (zero_mem_upperBounds_pemWitnessMWSet P))
      (le_csSup ⟨0, zero_mem_upperBounds_pemWitnessMWSet P⟩ (zero_mem_pemWitnessMWSet_of_prop hp))

/-- On `pemWitnessSet P`, the `1`-Lipschitz lower McShane--Whitney extension of
`pemWitnessInclusion P` evaluated at `2` equals `-2` if and only if `¬ P` holds. -/
theorem mwLowerExt_pemWitnessInclusion_two_eq_neg_two_iff {P : Prop} :
    mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2 = -2 ↔ ¬ P := by
  rw [mwLowerExt_apply]
  simp only [one_mul]
  constructor
  · intro hneg hp
    have hge : (0 : ℝ) ≤ sSup (Set.range fun a : pemWitnessSet P ↦
        pemWitnessInclusion P a - dist (2 : ℝ) a) :=
      le_csSup ⟨0, zero_mem_upperBounds_pemWitnessMWSet P⟩ (zero_mem_pemWitnessMWSet_of_prop hp)
    linarith
  · intro hnp
    exact le_antisymm
      (csSup_le ⟨-2, neg_two_mem_pemWitnessMWSet P⟩
        (neg_two_mem_upperBounds_pemWitnessMWSet_of_not hnp))
      (le_csSup ⟨0, zero_mem_upperBounds_pemWitnessMWSet P⟩ (neg_two_mem_pemWitnessMWSet P))

/-- Constructive cotransitivity evaluation for the McShane--Whitney lower extension on
`pemWitnessSet P` at `2` (proved without invoking `Classical.em`): if `s` is a constructive
supremum of `{a - dist 2 a | a : pemWitnessSet P}` and satisfies `-3 / 2 < s ∨ s < -1`, then
`(s = 0 ∧ P) ∨ (s = -2 ∧ ¬ P)` (hence `P ∨ ¬ P`). -/
theorem mwLowerExt_pemWitnessInclusion_two_dichotomy {P : Prop} {s : ℝ}
    (hs : IsConstructiveSup
      (Set.range fun a : pemWitnessSet P ↦ pemWitnessInclusion P a - dist (2 : ℝ) a) s)
    (htri : -3 / 2 < s ∨ s < -1) :
    (s = 0 ∧ P) ∨ (s = -2 ∧ ¬ P) := by
  rcases htri with hgt | hlt
  · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hs.exists_gt_of_lt hgt
    dsimp only at ha
    rcases mem_pemWitnessSet_iff.mp a.2 with ha0 | ⟨_, hp⟩
    · exfalso
      rw [pemWitnessInclusion_apply, ha0, Real.dist_eq] at ha
      norm_num at ha
    · exact Or.inl ⟨le_antisymm (hs.isLUB.2 (zero_mem_upperBounds_pemWitnessMWSet P))
        (hs.le_of_mem (zero_mem_pemWitnessMWSet_of_prop hp)), hp⟩
  · have hnp : ¬ P := fun hp ↦ by linarith [hs.le_of_mem (zero_mem_pemWitnessMWSet_of_prop hp)]
    exact Or.inr ⟨le_antisymm (hs.isLUB.2 (neg_two_mem_upperBounds_pemWitnessMWSet_of_not hnp))
      (hs.le_of_mem (neg_two_mem_pemWitnessMWSet P)), hnp⟩

/-- If every nonempty subset of `ℝ` forms a McShane--Whitney pair, then for every proposition `P`,
evaluating `mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2` yields either `0` together
with `P`, or `-2` together with `¬ P`. -/
theorem em_of_forall_isMcShaneWhitneyPair_real
    (hMW : ∀ A : Set ℝ, A.Nonempty → IsMcShaneWhitneyPair A) (P : Prop) :
    (mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2 = 0 ∧ P) ∨
      (mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2 = -2 ∧ ¬ P) := by
  have hsup := (hMW (pemWitnessSet P) (pemWitnessSet_nonempty P)).isConstructiveSup_mwLowerExt
    (isRealLipschitzWith_one_pemWitnessInclusion P) 2
  simp only [one_mul] at hsup
  have htri : -3 / 2 < mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2 ∨
      mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2 < -1 := by
    rcases le_total (mwLowerExt (pemWitnessSet P) 1 (pemWitnessInclusion P) 2) (-5 / 4) with h | h
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  exact mwLowerExt_pemWitnessInclusion_two_dichotomy hsup htri

end PemWitness

/-! ### The constructive McShane-Whitney extension theorem -/

section McShaneWhitneyTheorem

variable {X : Type*} [PseudoMetricSpace X]

private lemma isRealLipschitzWith_of_isLUB_mwLower {A : Set X} {σ : ℝ} (hσ : 0 ≤ σ) {g : A → ℝ}
    {l : X → ℝ} (hl : ∀ x : X, IsLUB (Set.range fun a : A ↦ g a - σ * dist x a) (l x)) :
    IsRealLipschitzWith σ l := by
  have hstep : ∀ x₁ x₂ : X, l x₁ ≤ l x₂ + σ * dist x₁ x₂ := fun x₁ x₂ ↦
    (hl x₁).2 <| by
      rintro _ ⟨a, rfl⟩
      have hmem : g a - σ * dist x₂ a ≤ l x₂ := (hl x₂).1 ⟨a, rfl⟩
      have htri : σ * dist x₂ a ≤ σ * (dist x₁ x₂ + dist x₁ a) :=
        mul_le_mul_of_nonneg_left (dist_triangle_left x₂ a x₁) hσ
      linarith
  refine isRealLipschitzWith_iff.mpr ⟨hσ, fun x₁ x₂ ↦ ?_⟩
  have h12 := hstep x₁ x₂
  have h21 := hstep x₂ x₁; rw [dist_comm] at h21
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma isRealLipschitzWith_of_isGLB_mwUpper {A : Set X} {σ : ℝ} (hσ : 0 ≤ σ) {g : A → ℝ}
    {u : X → ℝ} (hu : ∀ x : X, IsGLB (Set.range fun a : A ↦ g a + σ * dist x a) (u x)) :
    IsRealLipschitzWith σ u := by
  have hstep : ∀ x₁ x₂ : X, u x₁ - σ * dist x₁ x₂ ≤ u x₂ := fun x₁ x₂ ↦
    (hu x₂).2 <| by
      rintro _ ⟨a, rfl⟩
      have hmem : u x₁ ≤ g a + σ * dist x₁ a := (hu x₁).1 ⟨a, rfl⟩
      have htri : σ * dist x₁ a ≤ σ * (dist x₂ a + dist x₁ x₂) :=
        mul_le_mul_of_nonneg_left (by rw [add_comm]; exact dist_triangle x₁ x₂ a) hσ
      linarith
  refine isRealLipschitzWith_iff.mpr ⟨hσ, fun x₁ x₂ ↦ ?_⟩
  have h12 := hstep x₁ x₂
  have h21 := hstep x₂ x₁; rw [dist_comm] at h21
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

private lemma apply_coe_of_isLUB_mwLower {A : Set X} {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) {l : X → ℝ}
    (hl : ∀ x : X, IsLUB (Set.range fun a : A ↦ g a - σ * dist x a) (l x)) (a₀ : A) :
    l a₀ = g a₀ := by
  refine le_antisymm ((hl a₀).2 ?_) ?_
  · rintro _ ⟨a, rfl⟩
    have hd := hg.dist_le_mul a a₀
    rw [Subtype.dist_eq, Real.dist_eq, dist_comm (a : X) (a₀ : X)] at hd
    linarith [(abs_le.mp hd).2]
  · simpa only [dist_self, mul_zero, sub_zero] using (hl a₀).1 ⟨a₀, rfl⟩

private lemma apply_coe_of_isGLB_mwUpper {A : Set X} {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) {u : X → ℝ}
    (hu : ∀ x : X, IsGLB (Set.range fun a : A ↦ g a + σ * dist x a) (u x)) (a₀ : A) :
    u a₀ = g a₀ := by
  refine le_antisymm ?_ ((hu a₀).2 ?_)
  · simpa only [dist_self, mul_zero, add_zero] using (hu a₀).1 ⟨a₀, rfl⟩
  · rintro _ ⟨a, rfl⟩
    have hd := hg.dist_le_mul a₀ a
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    linarith [(abs_le.mp hd).2]

private lemma le_of_extension_of_isLUB_mwLower {A : Set X} {σ : ℝ} {g : A → ℝ} {l : X → ℝ}
    (hl : ∀ x : X, IsLUB (Set.range fun a : A ↦ g a - σ * dist x a) (l x)) {f : X → ℝ}
    (hf : IsRealLipschitzWith σ f) (hext : ∀ a : A, f a = g a) (x : X) :
    l x ≤ f x :=
  (hl x).2 <| by
    rintro _ ⟨a, rfl⟩
    have hd := hf.dist_le_mul a x
    rw [hext a, Real.dist_eq, dist_comm (a : X) x] at hd
    linarith [(abs_le.mp hd).2]

private lemma le_of_extension_of_isGLB_mwUpper {A : Set X} {σ : ℝ} {g : A → ℝ} {u : X → ℝ}
    (hu : ∀ x : X, IsGLB (Set.range fun a : A ↦ g a + σ * dist x a) (u x)) {f : X → ℝ}
    (hf : IsRealLipschitzWith σ f) (hext : ∀ a : A, f a = g a) (x : X) :
    f x ≤ u x :=
  (hu x).2 <| by
    rintro _ ⟨a, rfl⟩
    have hd := hf.dist_le_mul x a
    rw [hext a, Real.dist_eq] at hd
    linarith [(abs_le.mp hd).2]

/-- Least-upper-bound and greatest-lower-bound formulation of the McShane--Whitney extension
theorem: if `g : A → ℝ` is `σ`-Lipschitz and `l, u : X → ℝ` satisfy `IsLUB` and `IsGLB` for the
lower and upper McShane--Whitney sets at every `x : X`, then `(l, u)` is the unique pair of
`σ`-Lipschitz extensions of `g` bracketing all `σ`-Lipschitz extensions of `g`. -/
theorem mcShaneWhitney_extension_of_isLUB_of_isGLB {A : Set X} {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) {l u : X → ℝ}
    (hl : ∀ x : X, IsLUB (Set.range fun a : A ↦ g a - σ * dist x a) (l x))
    (hu : ∀ x : X, IsGLB (Set.range fun a : A ↦ g a + σ * dist x a) (u x)) :
    IsRealLipschitzWith σ l ∧
      IsRealLipschitzWith σ u ∧
      (∀ a : A, l a = g a) ∧
      (∀ a : A, u a = g a) ∧
      (∀ f : X → ℝ, IsRealLipschitzWith σ f → (∀ a : A, f a = g a) →
        ∀ x : X, l x ≤ f x ∧ f x ≤ u x) ∧
      (∀ h₁ h₂ : X → ℝ,
        IsRealLipschitzWith σ h₁ → IsRealLipschitzWith σ h₂ →
        (∀ a : A, h₁ a = g a) → (∀ a : A, h₂ a = g a) →
        (∀ f : X → ℝ, IsRealLipschitzWith σ f → (∀ a : A, f a = g a) →
          ∀ x : X, h₁ x ≤ f x ∧ f x ≤ h₂ x) →
        h₁ = l ∧ h₂ = u) := by
  have hl_lip := isRealLipschitzWith_of_isLUB_mwLower hg.nonneg hl
  have hu_lip := isRealLipschitzWith_of_isGLB_mwUpper hg.nonneg hu
  have hl_coe := apply_coe_of_isLUB_mwLower hg hl
  have hu_coe := apply_coe_of_isGLB_mwUpper hg hu
  have hbound : ∀ f : X → ℝ, IsRealLipschitzWith σ f → (∀ a : A, f a = g a) →
      ∀ x : X, l x ≤ f x ∧ f x ≤ u x := fun f hf hext x ↦
    ⟨le_of_extension_of_isLUB_mwLower hl hf hext x,
      le_of_extension_of_isGLB_mwUpper hu hf hext x⟩
  refine ⟨hl_lip, hu_lip, hl_coe, hu_coe, hbound, ?_⟩
  intro h₁ h₂ hh₁_lip hh₂_lip hh₁_coe hh₂_coe hh_bound
  exact ⟨funext fun x ↦ le_antisymm ((hh_bound l hl_lip hl_coe x).1)
      ((hbound h₁ hh₁_lip hh₁_coe x).1),
    funext fun x ↦ le_antisymm ((hbound h₂ hh₂_lip hh₂_coe x).2)
      ((hh_bound u hu_lip hu_coe x).2)⟩

/-- For any McShane--Whitney pair `(X, A)` and `σ`-Lipschitz map `g : A → ℝ`, the lower extension
`mwLowerExt A σ g` is globally `σ`-Lipschitz on `X`. -/
theorem mwLowerExt_isRealLipschitzWith {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) :
    IsRealLipschitzWith σ (mwLowerExt A σ g) :=
  isRealLipschitzWith_of_isLUB_mwLower hg.nonneg
    fun x ↦ (hMW.isConstructiveSup_mwLowerExt hg x).isLUB

/-- For any McShane--Whitney pair `(X, A)` and `σ`-Lipschitz map `g : A → ℝ`, the upper extension
`mwUpperExt A σ g` is globally `σ`-Lipschitz on `X`. -/
theorem mwUpperExt_isRealLipschitzWith {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) :
    IsRealLipschitzWith σ (mwUpperExt A σ g) :=
  isRealLipschitzWith_of_isGLB_mwUpper hg.nonneg
    fun x ↦ (hMW.isConstructiveInf_mwUpperExt hg x).isGLB

/-- The lower McShane--Whitney extension restricts to `g` on `A`. -/
theorem mwLowerExt_coe {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) (a : A) :
    mwLowerExt A σ g a = g a :=
  apply_coe_of_isLUB_mwLower hg (fun x ↦ (hMW.isConstructiveSup_mwLowerExt hg x).isLUB) a

/-- The upper McShane--Whitney extension restricts to `g` on `A`. -/
theorem mwUpperExt_coe {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) (a : A) :
    mwUpperExt A σ g a = g a :=
  apply_coe_of_isGLB_mwUpper hg (fun x ↦ (hMW.isConstructiveInf_mwUpperExt hg x).isGLB) a

/-- Minimality of the lower McShane--Whitney extension: `mwLowerExt A σ g` is a pointwise lower
bound for every `σ`-Lipschitz extension `f : X → ℝ` of `g`. -/
theorem mwLowerExt_le_of_extension {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {f : X → ℝ} (hf : IsRealLipschitzWith σ f)
    (hext : ∀ a : A, f a = g a) (x : X) :
    mwLowerExt A σ g x ≤ f x :=
  le_of_extension_of_isLUB_mwLower (fun y ↦ (hMW.isConstructiveSup_mwLowerExt hg y).isLUB)
    hf hext x

/-- Maximality of the upper McShane--Whitney extension: `mwUpperExt A σ g` is a pointwise upper
bound for every `σ`-Lipschitz extension `f : X → ℝ` of `g`. -/
theorem le_mwUpperExt_of_extension {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {f : X → ℝ} (hf : IsRealLipschitzWith σ f)
    (hext : ∀ a : A, f a = g a) (x : X) :
    f x ≤ mwUpperExt A σ g x :=
  le_of_extension_of_isGLB_mwUpper (fun y ↦ (hMW.isConstructiveInf_mwUpperExt hg y).isGLB)
    hf hext x

/-- Every `σ`-Lipschitz extension `f : X → ℝ` of `g : A → ℝ` is bracketed pointwise between
`mwLowerExt A σ g` and `mwUpperExt A σ g`. -/
theorem mwLowerExt_le_and_le_mwUpperExt_of_extension {A : Set X} (hMW : IsMcShaneWhitneyPair A)
    {σ : ℝ} {g : A → ℝ} (hg : IsRealLipschitzWith σ g) {f : X → ℝ}
    (hf : IsRealLipschitzWith σ f) (hext : ∀ a : A, f a = g a) (x : X) :
    mwLowerExt A σ g x ≤ f x ∧ f x ≤ mwUpperExt A σ g x :=
  ⟨mwLowerExt_le_of_extension hMW hg hf hext x, le_mwUpperExt_of_extension hMW hg hf hext x⟩

/-- Uniqueness of the extremal McShane--Whitney extension pair: `(mwLowerExt A σ g,
mwUpperExt A σ g)` is the unique pair `(h₁, h₂)` of `σ`-Lipschitz extensions of `g` bracketing
every `σ`-Lipschitz extension of `g`. -/
theorem mwExt_pair_unique {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ} {g : A → ℝ}
    (hg : IsRealLipschitzWith σ g) {h₁ h₂ : X → ℝ}
    (hh₁_lip : IsRealLipschitzWith σ h₁) (hh₂_lip : IsRealLipschitzWith σ h₂)
    (hh₁_ext : ∀ a : A, h₁ a = g a) (hh₂_ext : ∀ a : A, h₂ a = g a)
    (hh_bound : ∀ f : X → ℝ, IsRealLipschitzWith σ f → (∀ a : A, f a = g a) →
      ∀ x : X, h₁ x ≤ f x ∧ f x ≤ h₂ x) :
    h₁ = mwLowerExt A σ g ∧ h₂ = mwUpperExt A σ g :=
  (mcShaneWhitney_extension_of_isLUB_of_isGLB hg
    (fun x ↦ (hMW.isConstructiveSup_mwLowerExt hg x).isLUB)
    (fun x ↦ (hMW.isConstructiveInf_mwUpperExt hg x).isGLB)).2.2.2.2.2
    h₁ h₂ hh₁_lip hh₂_lip hh₁_ext hh₂_ext hh_bound

/-- Constructive McShane--Whitney extension theorem: for any McShane--Whitney pair `(X, A)` and
`σ`-Lipschitz map `g : A → ℝ`, `(mwLowerExt A σ g, mwUpperExt A σ g)` is the unique pair of
`σ`-Lipschitz extensions of `g` bracketing all `σ`-Lipschitz extensions of `g`. -/
theorem mcShaneWhitney_extension {A : Set X} (hMW : IsMcShaneWhitneyPair A) {σ : ℝ}
    {g : A → ℝ} (hg : IsRealLipschitzWith σ g) :
    IsRealLipschitzWith σ (mwLowerExt A σ g) ∧
      IsRealLipschitzWith σ (mwUpperExt A σ g) ∧
      (∀ a : A, mwLowerExt A σ g a = g a) ∧
      (∀ a : A, mwUpperExt A σ g a = g a) ∧
      (∀ f : X → ℝ, IsRealLipschitzWith σ f → (∀ a : A, f a = g a) →
        ∀ x : X, mwLowerExt A σ g x ≤ f x ∧ f x ≤ mwUpperExt A σ g x) ∧
      (∀ h₁ h₂ : X → ℝ,
        IsRealLipschitzWith σ h₁ → IsRealLipschitzWith σ h₂ →
        (∀ a : A, h₁ a = g a) → (∀ a : A, h₂ a = g a) →
        (∀ f : X → ℝ, IsRealLipschitzWith σ f → (∀ a : A, f a = g a) →
          ∀ x : X, h₁ x ≤ f x ∧ f x ≤ h₂ x) →
        h₁ = mwLowerExt A σ g ∧ h₂ = mwUpperExt A σ g) :=
  mcShaneWhitney_extension_of_isLUB_of_isGLB hg
    (fun x ↦ (hMW.isConstructiveSup_mwLowerExt hg x).isLUB)
    (fun x ↦ (hMW.isConstructiveInf_mwUpperExt hg x).isGLB)

end McShaneWhitneyTheorem

/-! ### Constructive metric notions: Bishop compactness, local total boundedness, locatedness -/

section ConstructiveMetricNotions

/-- Bishop compactness of a subset `K ⊆ X`: `K` is both complete and totally bounded. -/
def IsBishopCompact {X : Type*} [PseudoMetricSpace X] (K : Set X) : Prop :=
  IsComplete K ∧ TotallyBounded K

/-- Constructive (Bishop) boundedness of a subset `B ⊆ X`: `B` is inhabited (`B.Nonempty`) and
metrically bounded (`Bornology.IsBounded B`). -/
def IsBishopBounded {X : Type*} [PseudoMetricSpace X] (B : Set X) : Prop :=
  B.Nonempty ∧ Bornology.IsBounded B

/-- Bishop local compactness of a pseudometric space `X`: every Bishop-bounded subset of `X` is
contained in a Bishop-compact subset of `X`. -/
def IsBishopLocallyCompact (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ B : Set X, IsBishopBounded B → ∃ K : Set X, B ⊆ K ∧ IsBishopCompact K

/-- Local total boundedness of a subset `S ⊆ X`: every Bishop-bounded subset `B ⊆ S` is contained
in a totally bounded subset `T ⊆ S`. -/
def IsLocallyTotallyBoundedSet {X : Type*} [PseudoMetricSpace X] (S : Set X) : Prop :=
  ∀ B : Set X, B ⊆ S → IsBishopBounded B → ∃ T : Set X, B ⊆ T ∧ T ⊆ S ∧ TotallyBounded T

/-- Local total boundedness of a pseudometric space `X`: every Bishop-bounded subset of `X` is
contained in a totally bounded subset of `X`. -/
def IsLocallyTotallyBounded (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ B : Set X, IsBishopBounded B → ∃ T : Set X, B ⊆ T ∧ TotallyBounded T

/-- Constructive locatedness of a subset `A ⊆ X`: for every `x : X`, the point-to-set distance
family `{dist x a | a ∈ A}` admits a constructive infimum in `ℝ`. -/
def IsLocated {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  ∀ x : X, ∃ d : ℝ, IsConstructiveInf ((dist x) '' A) d

lemma isBishopLocallyCompact_def (X : Type*) [PseudoMetricSpace X] :
    IsBishopLocallyCompact X =
      ∀ B : Set X, IsBishopBounded B → ∃ K : Set X, B ⊆ K ∧ IsBishopCompact K := by rfl
lemma isLocallyTotallyBounded_def (X : Type*) [PseudoMetricSpace X] :
    IsLocallyTotallyBounded X =
      ∀ B : Set X, IsBishopBounded B → ∃ T : Set X, B ⊆ T ∧ TotallyBounded T := by rfl

/-- Every proper pseudometric space is Bishop locally compact. -/
theorem isBishopLocallyCompact_of_properSpace (X : Type*) [PseudoMetricSpace X] [ProperSpace X] :
    IsBishopLocallyCompact X := by
  intro B hB; obtain ⟨x₀, _⟩ := hB.1; obtain ⟨r, hr⟩ := hB.2.subset_closedBall x₀
  exact ⟨closedBall x₀ r, hr,
    (isCompact_iff_totallyBounded_isComplete.mp (isCompact_closedBall x₀ r)).symm⟩

section PseudoMetricProps
variable {X : Type*} [PseudoMetricSpace X]

lemma isBishopCompact_def (K : Set X) :
    IsBishopCompact K = (IsComplete K ∧ TotallyBounded K) := by rfl
@[simp, grind =] lemma isBishopCompact_iff {K : Set X} :
    IsBishopCompact K ↔ IsComplete K ∧ TotallyBounded K := Iff.rfl
lemma IsBishopCompact.isComplete {K : Set X} (hK : IsBishopCompact K) : IsComplete K := hK.1
lemma IsBishopCompact.totallyBounded {K : Set X} (hK : IsBishopCompact K) : TotallyBounded K :=
  hK.2

/-- Equivalence between `IsBishopCompact` and `IsCompact` in pseudometric spaces. -/
theorem isBishopCompact_iff_isCompact {K : Set X} : IsBishopCompact K ↔ IsCompact K := by
  rw [isBishopCompact_iff, isCompact_iff_totallyBounded_isComplete, and_comm]

lemma isBishopBounded_def (B : Set X) :
    IsBishopBounded B = (B.Nonempty ∧ Bornology.IsBounded B) := by rfl
@[simp, grind =] lemma isBishopBounded_iff {B : Set X} :
    IsBishopBounded B ↔ B.Nonempty ∧ Bornology.IsBounded B := Iff.rfl
lemma IsBishopBounded.nonempty {B : Set X} (hB : IsBishopBounded B) : B.Nonempty := hB.1
lemma IsBishopBounded.isBounded {B : Set X} (hB : IsBishopBounded B) : Bornology.IsBounded B :=
  hB.2
@[simp, grind =] lemma isBishopLocallyCompact_iff :
    IsBishopLocallyCompact X ↔
      ∀ B : Set X, IsBishopBounded B → ∃ K : Set X, B ⊆ K ∧ IsBishopCompact K := Iff.rfl

/-- Exact equivalence between `IsBishopLocallyCompact X` and `ProperSpace X`. -/
theorem isBishopLocallyCompact_iff_properSpace :
    IsBishopLocallyCompact X ↔ ProperSpace X := by
  refine ⟨fun hX ↦ ⟨fun x r ↦ ?_⟩, fun hP ↦ @isBishopLocallyCompact_of_properSpace X _ hP⟩
  rcases lt_or_ge r 0 with hr | hr
  · rw [closedBall_eq_empty.mpr hr]; exact isCompact_empty
  · obtain ⟨K, hsub, hK⟩ :=
      hX (closedBall x r) ⟨⟨x, mem_closedBall_self hr⟩, isBounded_closedBall⟩
    exact (isBishopCompact_iff_isCompact.mp hK).of_isClosed_subset isClosed_closedBall hsub

lemma isLocallyTotallyBoundedSet_def (S : Set X) :
    IsLocallyTotallyBoundedSet S =
      ∀ B : Set X, B ⊆ S → IsBishopBounded B →
        ∃ T : Set X, B ⊆ T ∧ T ⊆ S ∧ TotallyBounded T := by rfl
@[simp, grind =] lemma isLocallyTotallyBoundedSet_iff {S : Set X} :
    IsLocallyTotallyBoundedSet S ↔
      ∀ B : Set X, B ⊆ S → IsBishopBounded B →
        ∃ T : Set X, B ⊆ T ∧ T ⊆ S ∧ TotallyBounded T := Iff.rfl
@[simp, grind =] lemma isLocallyTotallyBounded_iff :
    IsLocallyTotallyBounded X ↔
      ∀ B : Set X, IsBishopBounded B → ∃ T : Set X, B ⊆ T ∧ TotallyBounded T := Iff.rfl

/-- Every Bishop locally compact pseudometric space is locally totally bounded. -/
theorem IsBishopLocallyCompact.isLocallyTotallyBounded (hX : IsBishopLocallyCompact X) :
    IsLocallyTotallyBounded X := by
  intro B hB; obtain ⟨K, hBK, hK⟩ := hX B hB; exact ⟨K, hBK, hK.totallyBounded⟩

/-- `X` is locally totally bounded if and only if `Set.univ : Set X` is a locally totally bounded
subset. -/
theorem isLocallyTotallyBounded_iff_univ :
    IsLocallyTotallyBounded X ↔ IsLocallyTotallyBoundedSet (Set.univ : Set X) := by
  simp only [isLocallyTotallyBounded_iff, isLocallyTotallyBoundedSet_iff, Set.subset_univ,
    true_and, forall_const]

lemma isLocated_def (A : Set X) :
    IsLocated A = ∀ x : X, ∃ d : ℝ, IsConstructiveInf ((dist x) '' A) d := by rfl
@[simp, grind =] lemma isLocated_iff {A : Set X} :
    IsLocated A ↔ ∀ x : X, ∃ d : ℝ, IsConstructiveInf ((dist x) '' A) d := Iff.rfl

/-- For any located subset `A ⊆ X` and point `x : X`, `Metric.infDist x A` is the constructive
infimum of `{dist x a | a ∈ A}`. -/
theorem IsLocated.isConstructiveInf_infDist {A : Set X} (hloc : IsLocated A) (x : X) :
    IsConstructiveInf ((dist x) '' A) (infDist x A) := by
  obtain ⟨d, hd⟩ := hloc x
  have hAne : A.Nonempty := hd.nonempty.of_image
  rwa [← hd.isGLB.unique (isGLB_infDist hAne)]

/-- On a nonempty pseudometric space `X` (under standard Lean axioms), a subset `A ⊆ X` is located
if and only if `A` is nonempty. -/
theorem isLocated_iff_nonempty [Nonempty X] {A : Set X} :
    IsLocated A ↔ A.Nonempty := by
  refine ⟨fun hloc ↦ ?_, fun hne x ↦ ?_⟩
  · obtain ⟨x⟩ := ‹Nonempty X›
    exact (hloc.isConstructiveInf_infDist x).nonempty.of_image
  · exact ⟨infDist x A,
      isConstructiveInf_iff_nonempty_and_isGLB.mpr ⟨hne.image _, isGLB_infDist hne⟩⟩

end PseudoMetricProps

end ConstructiveMetricNotions

/-! ### Sufficient conditions for McShane-Whitney pairs -/

section ExamplesOfMWPairs
variable {X : Type*} [PseudoMetricSpace X]

/-- Every nonempty totally bounded subset `A ⊆ X` forms a McShane--Whitney pair `(X, A)` (making
explicit Bishop's inhabitedness convention for totally bounded subsets, since `TotallyBounded ∅`
holds in Mathlib whereas `IsMcShaneWhitneyPair ∅` fails on nonempty spaces). -/
theorem isMcShaneWhitneyPair_of_totallyBounded {A : Set X} (hAne : A.Nonempty)
    (hAtb : TotallyBounded A) :
    IsMcShaneWhitneyPair A := by
  have hAtb_univ : TotallyBounded (Set.univ : Set A) := by
    have hpre : (Subtype.val : A → X) ⁻¹' A = Set.univ := Set.ext fun a ↦ iff_of_true a.2 trivial
    exact hpre ▸ totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing hAtb
  refine isMcShaneWhitneyPair_iff_lip_one.mpr fun g hg x ↦ ?_
  have hdf := isRealLipschitzWith_distFrom x
  rw [distFrom_def] at hdf
  have hdx : IsRealLipschitzWith 1 (fun a : A ↦ dist x a) :=
    isRealLipschitzOnWith_iff_restrict.mp (hdf.isRealLipschitzOnWith A)
  have hφ_uc : UniformContinuous (fun a : A ↦ g a - dist x a) :=
    (hg.sub hdx).uniformContinuous
  obtain ⟨M, _, hM⟩ :=
    (isBounded_range_of_totallyBounded_of_uniformContinuous hAtb_univ hφ_uc).exists_pos_norm_le
  have hbdd : BddAbove (Set.range fun a : A ↦ g a - dist x a) :=
    ⟨M, by rintro _ ⟨a, rfl⟩; exact le_of_abs_le (hM _ ⟨a, rfl⟩)⟩
  have hne : (Set.range fun a : A ↦ g a - dist x a).Nonempty :=
    Set.range_nonempty_iff_nonempty.mpr hAne.to_subtype
  exact exists_isConstructiveSup_of_nonempty_of_bddAbove hne hbdd

/-- On a totally bounded pseudometric space `X`, every located subset `A ⊆ X` forms a
McShane--Whitney pair `(X, A)`. -/
theorem isMcShaneWhitneyPair_of_totallyBounded_univ_of_isLocated
    (hX : TotallyBounded (Set.univ : Set X)) {A : Set X} (hloc : IsLocated A) :
    IsMcShaneWhitneyPair A :=
  isMcShaneWhitneyPair_iff.mpr fun σ hσ g hg x ↦
    have hAne : A.Nonempty := (hloc.isConstructiveInf_infDist x).nonempty.of_image
    isMcShaneWhitneyPair_iff.mp
      (isMcShaneWhitneyPair_of_totallyBounded hAne (hX.subset (Set.subset_univ A))) σ hσ g hg x

/-- On a locally totally bounded pseudometric space `X`, every metrically bounded and located
subset `A ⊆ X` forms a McShane--Whitney pair `(X, A)`. -/
theorem isMcShaneWhitneyPair_of_isLocallyTotallyBounded (hX : IsLocallyTotallyBounded X)
    {A : Set X} (hbdd : Bornology.IsBounded A) (hloc : IsLocated A) :
    IsMcShaneWhitneyPair A :=
  isMcShaneWhitneyPair_iff.mpr fun σ hσ g hg x ↦ by
    have hAne : A.Nonempty := (hloc.isConstructiveInf_infDist x).nonempty.of_image
    obtain ⟨T, hAT, hTtb⟩ := isLocallyTotallyBounded_iff.mp hX A ⟨hAne, hbdd⟩
    exact isMcShaneWhitneyPair_iff.mp
      (isMcShaneWhitneyPair_of_totallyBounded hAne (hTtb.subset hAT)) σ hσ g hg x

/-- On a Bishop locally compact pseudometric space `X`, every metrically bounded and located
subset `A ⊆ X` forms a McShane--Whitney pair `(X, A)`. -/
theorem isMcShaneWhitneyPair_of_isBishopLocallyCompact (hX : IsBishopLocallyCompact X)
    {A : Set X} (hbdd : Bornology.IsBounded A) (hloc : IsLocated A) :
    IsMcShaneWhitneyPair A :=
  isMcShaneWhitneyPair_of_isLocallyTotallyBounded hX.isLocallyTotallyBounded hbdd hloc

end ExamplesOfMWPairs

end Papers.arxiv_1804_06757
