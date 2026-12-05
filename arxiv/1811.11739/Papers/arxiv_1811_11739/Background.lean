module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Cruz, Margherita Maria Ferrari,
   Natasa Jonoska, Lukas Nabergall, Masahico Saito, "Insertions Yielding Equivalent Double
   Occurrence Words", arXiv:1811.11739, https://arxiv.org/abs/1811.11739. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_1811_11739.Defs

/-!
# Section 2 Background Lemmas and Five-Factor Insertion Reductions

Formalizes the three Section 2 core lemmas of Cruz, Ferrari, Jonoska, Nabergall, and Saito
(`arXiv:1811.11739`):

- Lemma `lem_L-S` (`Submission.tex:194-197`): generalized Lyndon–Schützenberger factorization for
  `f(sz) = zt`, together with the `z = []` boundary counterexample (see `README.md`), explicit
  empty case `lem_L_S_nil`, uniqueness, and SOW/disjointness propagation.
- Lemma `lem_short` (`Submission.tex:224-227`): length/disjointness lemma for simultaneous
  conjugacy equations.
- Lemma `lem_comp` (`Submission.tex:236-240`): compatibility of repeat and return words in a DOW,
  including counterexamples to the unrestricted first sentence (see `README.md`), its sharp
  prefix/suffix repair, and the full unweakened second ("Furthermore") statement.
- Five-factor decomposition lemmas (`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄`) reducing general equivalent
  insertions to their active window `z₁ ++ z₂ ++ z₃`.
-/

namespace Papers.arxiv_1811_11739

public section

/-! ### Lemma `lem_L-S`: Generalized Lyndon–Schützenberger Factorization -/

/-- Counterexample showing the literal `h = 0` (`z = ε`) formula of Lemma `lem_L-S`
(`Submission.tex:194-197`) fails: for `s = [0]`, `z = []`, `t = [1]`, and `f = swap 0 1`,
we have `(s ++ z).map f = z ++ t`, yet no split `s = s₁ ++ s₂` satisfies
`z = s₁.map (f^[0])` and `t = s₂.map (f^[0]) ++ s₁.map (f^[1])`. -/
theorem lem_L_S_nil_counterexample :
    ∃ (s t z : List ℕ) (f : Equiv.Perm ℕ),
      s ≠ [] ∧ (s ++ z).map f = z ++ t ∧
      let h := (z.length + s.length - 1) / s.length
      h = 0 ∧
      ¬ ∃ s₁ s₂ : List ℕ, s = s₁ ++ s₂ ∧
        z = (List.range' 1 (h - 1)).flatMap (fun i => s.map (f^[i])) ++ s₁.map (f^[h]) ∧
        t = s₂.map (f^[h]) ++ s₁.map (f^[h + 1]) := by
  refine ⟨[0], [1], [], Equiv.swap 0 1, by simp, by decide, rfl, ?_⟩
  rintro ⟨s₁, s₂, hs, hz, ht⟩
  have hs1_nil : s₁ = [] := by simpa using hz.symm
  subst hs1_nil
  have hs2_eq : s₂ = [0] := by simpa using hs.symm
  subst hs2_eq
  simp at ht

/-- Boundary case `z = []` of Lemma `lem_L-S` (`Submission.tex:194-197`):
`(s ++ []).map f = [] ++ t` simply yields `t = s.map f`. -/
theorem lem_L_S_nil {α : Type*} {s t : List α} {f : Equiv.Perm α}
    (heq : (s ++ []).map f = [] ++ t) : t = s.map f := by
  simpa using heq.symm

/-- Recursive helper for `lem_L_S`: unwinding `(s ++ z).map f = z ++ t` block by block when
`z ≠ []`. -/
private lemma lem_L_S_aux {α : Type*} (f : Equiv.Perm α) (s : List α) (hs : s ≠ []) :
    ∀ (n : ℕ) (z t : List α), z.length = n → z ≠ [] → (s ++ z).map f = z ++ t →
      let h := (z.length + s.length - 1) / s.length
      ∃ s₁ s₂ : List α, s = s₁ ++ s₂ ∧ s₁ ≠ [] ∧
        s₁.length = z.length - (h - 1) * s.length ∧
        z = (List.range' 1 (h - 1)).flatMap (fun i => s.map (f^[i])) ++ s₁.map (f^[h]) ∧
        t = s₂.map (f^[h]) ++ s₁.map (f^[h + 1]) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z t hzn hzne heq
    have hslen : 0 < s.length := List.length_pos_of_ne_nil hs
    have hzlen : 0 < z.length := List.length_pos_of_ne_nil hzne
    by_cases hle : z.length ≤ s.length
    · -- Base case: `h = 1`, `0 < |z| ≤ |s|`.
      have hh : (z.length + s.length - 1) / s.length = 1 := by
        rw [Nat.div_eq_of_lt_le] <;> omega
      let s₁ := s.take z.length
      let s₂ := s.drop z.length
      have hs_eq : s = s₁ ++ s₂ := (List.take_append_drop z.length s).symm
      have hs1_len : s₁.length = z.length := by simp [s₁]; omega
      have hs1_ne : s₁ ≠ [] := by intro h; simp [h] at hs1_len; omega
      have hmap_split : s₁.map f ++ (s₂.map f ++ z.map f) = z ++ t := by
        have h1 : (s ++ z).map f = s₁.map f ++ (s₂.map f ++ z.map f) := by
          conv_lhs => rw [hs_eq]
          simp [List.map_append, List.append_assoc]
        rwa [← h1]
      have hz_eq : s₁.map f = z :=
        List.append_inj_left hmap_split (by simp [hs1_len])
      have ht_eq : s₂.map f ++ z.map f = t :=
        List.append_inj_right hmap_split (by simp [hs1_len])
      refine ⟨s₁, s₂, hs_eq, hs1_ne, ?_, ?_, ?_⟩
      · rw [hh]; simp [hs1_len]
      · rw [hh]; simp [hz_eq]
      · rw [hh, ← ht_eq, ← hz_eq]
        simp [List.map_map, Function.comp_def]
    · -- Inductive step: `|z| > |s|`, peel off prefix `s.map f` of `z`.
      have hgt : s.length < z.length := Nat.lt_of_not_ge hle
      have h1 : s.map f ++ z.map f = z ++ t := by simpa [List.map_append] using heq
      let z' := z.drop s.length
      have hz_split : z = z.take s.length ++ z' := (List.take_append_drop s.length z).symm
      have hz_take_len : (z.take s.length).length = s.length := by simp; omega
      have hpref : s.map f = z.take s.length := by
        have h1' : s.map f ++ z.map f = z.take s.length ++ (z' ++ t) := by
          rw [h1, ← List.append_assoc, ← hz_split]
        exact List.append_inj_left h1' (by simp [hz_take_len])
      have hsuf : z.map f = z' ++ t := by
        have h1' : s.map f ++ z.map f = z.take s.length ++ (z' ++ t) := by
          rw [h1, ← List.append_assoc, ← hz_split]
        exact List.append_inj_right h1' (by simp [hz_take_len])
      have hz'_len : z'.length = z.length - s.length := List.length_drop
      have hz'_ne : z' ≠ [] := by intro h; simp [h] at hz'_len; omega
      have hstep : (s.map f ++ z').map f = z' ++ t := by
        rw [hpref, ← hz_split, hsuf]
      -- Pull back by `f` so we recurse on `s` and `z'' = z'.map f.symm`.
      let z'' := z'.map f.symm
      let t'' := t.map f.symm
      have hz''_len : z''.length = z.length - s.length := by simp [z'', hz'_len]
      have hz''_ne : z'' ≠ [] := fun h => hz'_ne (List.map_eq_nil_iff.mp h)
      have hrec_eq : (s ++ z'').map f = z'' ++ t'' := by
        have h2 := congrArg (List.map f.symm) hstep
        have hfs : ∀ l : List α, (l.map f).map f.symm = l := by
          intro l; simp [List.map_map]
        have hsf : ∀ l : List α, (l.map f.symm).map f = l := by
          intro l; simp [List.map_map]
        rw [hfs, List.map_append] at h2
        rw [List.map_append]
        simpa [z'', t'', hsf] using h2
      obtain ⟨s₁, s₂, hs_eq, hs1_ne, hs1_len, hz''_eq, ht''_eq⟩ :=
        ih z''.length (by omega) z'' t'' rfl hz''_ne hrec_eq
      set h' := (z''.length + s.length - 1) / s.length
      have hh'pos : 1 ≤ h' := by
        have : s.length ≤ z''.length + s.length - 1 := by omega
        exact Nat.div_pos this hslen
      have hh_eq : (z.length + s.length - 1) / s.length = h' + 1 := by
        have hadd : z.length + s.length - 1 = (z''.length + s.length - 1) + s.length := by omega
        rw [hadd, Nat.add_div_right _ hslen]
      have hmap_iter : ∀ (l : List α) (k : ℕ), (l.map (f^[k])).map f = l.map (f^[k + 1]) := by
        intro l k
        rw [List.map_map]
        congr 1; funext a; exact (Function.iterate_succ_apply' f k a).symm
      refine ⟨s₁, s₂, hs_eq, hs1_ne, ?_, ?_, ?_⟩
      · rw [hh_eq]; simp only [Nat.add_sub_cancel]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h' ≠ 0)
        have hmul : h' * s.length = (h' - 1) * s.length + s.length := by
          rw [hk]; simp [Nat.add_mul]
        omega
      · rw [hh_eq]; simp only [Nat.add_sub_cancel]
        have hz_re : z = s.map f ++ z''.map f := by
          rw [hz_split, ← hpref]
          simp [z'', List.map_map]
        rw [hz_re, hz''_eq, List.map_append, hmap_iter, List.map_flatMap]
        have hflat : (List.range' 1 (h' - 1)).flatMap (fun i => (s.map (f^[i])).map f) =
            (List.range' 2 (h' - 1)).flatMap (fun i => s.map (f^[i])) := by
          have hr : List.range' 2 (h' - 1) = (List.range' 1 (h' - 1)).map (1 + ·) := by
            rw [List.map_add_range']
          rw [hr, List.flatMap_map]
          apply List.flatMap_congr
          intro i _
          rw [Nat.add_comm 1 i]
          exact hmap_iter s i
        rw [hflat, ← List.append_assoc]
        congr 1
        have hr1 : List.range' 1 h' = 1 :: List.range' 2 (h' - 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h' ≠ 0)
          rw [hk]; simp [List.range'_succ]
        rw [hr1, List.flatMap_cons, Function.iterate_one]
      · rw [hh_eq]
        have ht_re : t = t''.map f := by simp [t'', List.map_map]
        rw [ht_re, ht''_eq, List.map_append, hmap_iter, hmap_iter]

/-- Lemma `lem_L-S` (`Submission.tex:194-197`, repaired for `z ≠ []`):
if `s, z ≠ []` and `(s ++ z).map f = z ++ t` for a bijection `f : Equiv.Perm α`, then
with `h = ⌈|z| / |s|⌉ = (|z| + |s| - 1) / |s| ≥ 1`, there is a factorization `s = s₁ ++ s₂`
(`s₁ ≠ []`, `|s₁| = |z| - (h - 1)|s|`) such that
`z = f(s) ++ f²(s) ++ ... ++ f^(h-1)(s) ++ f^h(s₁)` and `t = f^h(s₂) ++ f^(h+1)(s₁)`. -/
theorem lem_L_S {α : Type*} {s t z : List α} {f : Equiv.Perm α}
    (hs : s ≠ []) (hz : z ≠ []) (heq : (s ++ z).map f = z ++ t) :
    let h := (z.length + s.length - 1) / s.length
    ∃ s₁ s₂ : List α, s = s₁ ++ s₂ ∧ s₁ ≠ [] ∧
      s₁.length = z.length - (h - 1) * s.length ∧
      z = (List.range' 1 (h - 1)).flatMap (fun i => s.map (f^[i])) ++ s₁.map (f^[h]) ∧
      t = s₂.map (f^[h]) ++ s₁.map (f^[h + 1]) :=
  lem_L_S_aux f s hs z.length z t rfl hz heq

/-- Uniqueness for shift conjugacy `(s ++ z).map f = z ++ t`: given `f`, `s ≠ []`, and `|z|`,
both `z` and `t` are uniquely determined. -/
theorem shift_equiv_unique {α : Type*} {s z₁ z₂ t₁ t₂ : List α} {f : Equiv.Perm α}
    (hs : s ≠ []) (h₁ : (s ++ z₁).map f = z₁ ++ t₁) (h₂ : (s ++ z₂).map f = z₂ ++ t₂)
    (hlen : z₁.length = z₂.length) : z₁ = z₂ ∧ t₁ = t₂ := by
  have hz : z₁ = z₂ := by
    apply List.ext_getElem hlen
    intro i hi1 hi2
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hget : ∀ (z t : List α) (h : (s ++ z).map f = z ++ t) (hi : i < z.length),
          z[i]'hi = f ((s ++ z)[i]'(by simp; omega)) := by
        intro z t h hi
        have := congrArg (fun l => l[i]?) h
        have hi_sz : i < (s ++ z).length := by simp; omega
        have hi_zt : i < (z ++ t).length := by simp; omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hi_sz,
          List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at this
        exact (Option.some.inj this).symm
      rw [hget z₁ t₁ h₁ hi1, hget z₂ t₂ h₂ hi2]
      congr 1
      by_cases his : i < s.length
      · rw [List.getElem_append_left his, List.getElem_append_left his]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hslen : 0 < s.length := List.length_pos_of_ne_nil hs
        exact ih (i - s.length) (by omega) (by omega) (by omega)
  subst hz
  refine ⟨rfl, ?_⟩
  exact List.append_cancel_left (h₁.symm.trans h₂)

/-- SOW propagation under `(s ++ z).map f = z ++ t`: if `s` is a SOW disjoint from `z` and
`z ≠ []`, then `z` is also a SOW. -/
theorem isSOW_of_shift_equiv {α : Type*} {s z t : List α} {f : Equiv.Perm α}
    (hs : IsSOW s) (hz : z ≠ []) (hdisj : ∀ a ∈ s, a ∉ z)
    (heq : (s ++ z).map f = z ++ t) : IsSOW z := by
  rw [isSOW_iff]
  refine ⟨hz, ?_⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨p, hp⟩ ⟨q, hq⟩ hpq
  suffices h : p = q by exact Fin.ext h
  have hslen : 0 < s.length := isSOW_length_pos hs
  have hget : ∀ (k : ℕ) (hk : k < z.length),
      z[k]'hk = f ((s ++ z)[k]'(by simp; omega)) := by
    intro k hk
    have := congrArg (fun l => l[k]?) heq
    have hk_sz : k < (s ++ z).length := by simp; omega
    rw [List.getElem?_map, List.getElem?_eq_getElem hk_sz,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at this
    exact (Option.some.inj this).symm
  suffices hall : ∀ m p q (hp : p < z.length) (hq : q < z.length),
      p + q = m → z[p]'hp = z[q]'hq → p = q from
    hall (p + q) p q hp hq rfl hpq
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p q hp hq hm helem
    rw [hget p hp, hget q hq] at helem
    have hinj := f.injective helem
    by_cases hps : p < s.length <;> by_cases hqs : q < s.length
    · rw [List.getElem_append_left hps, List.getElem_append_left hqs] at hinj
      exact (List.Nodup.getElem_inj_iff (isSOW_iff.mp hs).2).mp hinj
    · rw [List.getElem_append_left hps, List.getElem_append_right (by omega)] at hinj
      exact absurd (hinj.symm ▸ List.getElem_mem (by omega : q - s.length < z.length))
        (hdisj s[p] (List.getElem_mem hps))
    · rw [List.getElem_append_right (by omega), List.getElem_append_left hqs] at hinj
      exact absurd (hinj ▸ List.getElem_mem (by omega : p - s.length < z.length))
        (hdisj s[q] (List.getElem_mem hqs))
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hinj
      have hsub := ih ((p - s.length) + (q - s.length)) (by omega)
        (p - s.length) (q - s.length) (by omega) (by omega) rfl hinj
      omega

/-- No fixed point of `f` can appear in `z` when `(s ++ z).map f = z ++ t` and `s` is disjoint
from `z`. -/
theorem not_mem_of_shift_equiv_fixed {α : Type*} {s z t : List α} {f : Equiv.Perm α}
    (hs : s ≠ []) (hdisj : ∀ a ∈ s, a ∉ z) (heq : (s ++ z).map f = z ++ t)
    {c : α} (hfix : f c = c) : c ∉ z := by
  have hslen : 0 < s.length := List.length_pos_of_ne_nil hs
  intro hmem
  obtain ⟨k, hk, hzk⟩ := List.getElem_of_mem hmem
  revert hk hzk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hzk
    have hget : z[k]'hk = f ((s ++ z)[k]'(by simp; omega)) := by
      have := congrArg (fun l => l[k]?) heq
      have hk_sz : k < (s ++ z).length := by simp; omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hk_sz,
        List.getElem?_append_left hk, List.getElem?_eq_getElem hk] at this
      exact (Option.some.inj this).symm
    have hfk : (s ++ z)[k]'(by simp; omega) = c :=
      f.injective (hget.symm.trans (hzk.trans hfix.symm))
    by_cases hks : k < s.length
    · rw [List.getElem_append_left hks] at hfk
      exact hdisj c (hfk ▸ List.getElem_mem hks) hmem
    · rw [List.getElem_append_right (by omega)] at hfk
      exact ih (k - s.length) (by omega) (by omega) hfk

/-! ### Lemma `lem_short` (`Submission.tex:224-227`) -/

/-- Lemma `lem_short` (`Submission.tex:224-227`):
suppose `x, y₁, y₂` are nonempty with `|y₁| = |y₂|` and `f` is an equivalence map such that
`f(x y₁) = y₁ x` and either `f(x^R y₂) = y₂ x^R` or `f(y₂ x) = x y₂`.
Then either `|x| ≤ |y₁|` or `x` and `y₂` share a symbol. -/
theorem lem_short {α : Type*} {x y₁ y₂ : List α} {f : Equiv.Perm α}
    (hx : x ≠ []) (hy₂ : y₂ ≠ []) (hlen : y₁.length = y₂.length)
    (h1 : (x ++ y₁).map f = y₁ ++ x)
    (h2 : (x.reverse ++ y₂).map f = y₂ ++ x.reverse ∨ (y₂ ++ x).map f = x ++ y₂) :
    x.length ≤ y₁.length ∨ ∃ c : α, c ∈ x ∧ c ∈ y₂ := by
  by_cases hle : x.length ≤ y₁.length
  · exact Or.inl hle
  · right
    have hgt : y₁.length < x.length := Nat.lt_of_not_ge hle
    have hy2_pos : 0 < y₂.length := List.length_pos_of_ne_nil hy₂
    have hx_pos : 0 < x.length := List.length_pos_of_ne_nil hx
    let a := x[x.length - 1]'(by omega)
    refine ⟨f a, ?_, ?_⟩
    · have hi1 : x.length - 1 < (x ++ y₁).length := by simp; omega
      have hi2 : x.length - 1 < (y₁ ++ x).length := by simp; omega
      have hget := congrArg (fun l => l[x.length - 1]?) h1
      rw [List.getElem?_map, List.getElem?_eq_getElem hi1,
        List.getElem?_eq_getElem hi2] at hget
      have hfa : f ((x ++ y₁)[x.length - 1]'hi1) = (y₁ ++ x)[x.length - 1]'hi2 :=
        Option.some.inj hget
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)] at hfa
      rw [hfa]
      exact List.getElem_mem _
    · rcases h2 with h2a | h2b
      · have h0a : 0 < (x.reverse ++ y₂).length := by simp; omega
        have h0b : 0 < (y₂ ++ x.reverse).length := by simp; omega
        have hget := congrArg (fun l => l[0]?) h2a
        rw [List.getElem?_map, List.getElem?_eq_getElem h0a,
          List.getElem?_eq_getElem h0b] at hget
        have hfa : f ((x.reverse ++ y₂)[0]'h0a) = (y₂ ++ x.reverse)[0]'h0b :=
          Option.some.inj hget
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hy2_pos,
          List.getElem_reverse] at hfa
        have : f a = y₂[0]'hy2_pos := by simpa [a] using hfa
        rw [this]
        exact List.getElem_mem hy2_pos
      · have hia : y₂.length + x.length - 1 < (y₂ ++ x).length := by simp; omega
        have hib : y₂.length + x.length - 1 < (x ++ y₂).length := by simp; omega
        have hget := congrArg (fun l => l[y₂.length + x.length - 1]?) h2b
        rw [List.getElem?_map, List.getElem?_eq_getElem hia,
          List.getElem?_eq_getElem hib] at hget
        have hfa : f ((y₂ ++ x)[y₂.length + x.length - 1]'hia) =
            (x ++ y₂)[y₂.length + x.length - 1]'hib := Option.some.inj hget
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hfa
        have hidx : y₂.length + x.length - 1 - y₂.length = x.length - 1 := by omega
        have : f a = y₂[y₂.length + x.length - 1 - x.length]'(by omega) := by
          simpa [a, hidx] using hfa
        rw [this]
        exact List.getElem_mem _

/-! ### Lemma `lem_comp` (`Submission.tex:236-240`): Counterexamples, Repair, and Second Part -/

/-- Counterexample to the literal first sentence of Lemma `lem_comp` (`Submission.tex:236-238`)
for repeat words: in the ascending DOW `w = [0, 1, 2, 0, 1, 2]` (`123123`), `x = [0, 1, 2]` and
`y = [1, 2]` give repeat words in `w` with common factor `u = [1]`, yet removing `u` from `x`
yields `[0, 2]`, which is not a repeat word (nor even a factor) in `w`. -/
theorem lem_comp_repeat_counterexample :
    let w := [0, 1, 2, 0, 1, 2]
    let x := [0, 1, 2]
    let y := [1, 2]
    let u := [1]
    IsDOW w ∧ IsAscendingOrder w ∧
    IsRepeatWordIn x w ∧ IsRepeatWordIn y w ∧
    u <:+: x ∧ u <:+: y ∧
    x = [0] ++ u ++ [2] ∧
    ¬ IsRepeatWordIn ([0] ++ [2]) w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [isDOW_iff]
    intro a
    rcases eq_or_ne a 0 with rfl | h0
    · right; decide
    rcases eq_or_ne a 1 with rfl | h1
    · right; decide
    rcases eq_or_ne a 2 with rfl | h2
    · right; decide
    left; simp [List.count_eq_zero, h0, h1, h2]
  · simp [isAscendingOrder_iff, isAscendingFrom_cons]
  · rw [isRepeatWordIn_iff]
    exact ⟨isSOW_iff.mpr ⟨by simp, by decide⟩, [], [], [], rfl⟩
  · rw [isRepeatWordIn_iff]
    exact ⟨isSOW_iff.mpr ⟨by simp, by decide⟩, [0], [0], [], rfl⟩
  · exact ⟨[0], [2], rfl⟩
  · exact ⟨[], [2], rfl⟩
  · rw [isRepeatWordIn_iff]
    rintro ⟨_, z₁, z₂, z₃, hw⟩
    have hinf : [0, 2] <:+: [0, 1, 2, 0, 1, 2] :=
      ⟨z₁, z₂ ++ [0, 2] ++ z₃, by simpa [List.append_assoc] using hw.symm⟩
    have : ¬ ([0, 2] <:+: [0, 1, 2, 0, 1, 2]) := by decide
    exact this hinf

/-- Counterexample to the literal first sentence of Lemma `lem_comp` (`Submission.tex:236-238`)
for return words: in the ascending DOW `w = [0, 1, 2, 2, 1, 0]` (`123321`), `x = [0, 1, 2]` and
`y = [1, 2]` give return words in `w` with common factor `u = [1]`, yet `[0, 2]` is not a return
word in `w`. -/
theorem lem_comp_return_counterexample :
    let w := [0, 1, 2, 2, 1, 0]
    let x := [0, 1, 2]
    let y := [1, 2]
    let u := [1]
    IsDOW w ∧ IsAscendingOrder w ∧
    IsReturnWordIn x w ∧ IsReturnWordIn y w ∧
    u <:+: x ∧ u <:+: y ∧
    x = [0] ++ u ++ [2] ∧
    ¬ IsReturnWordIn ([0] ++ [2]) w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [isDOW_iff]
    intro a
    rcases eq_or_ne a 0 with rfl | h0
    · right; decide
    rcases eq_or_ne a 1 with rfl | h1
    · right; decide
    rcases eq_or_ne a 2 with rfl | h2
    · right; decide
    left; simp [List.count_eq_zero, h0, h1, h2]
  · simp [isAscendingOrder_iff, isAscendingFrom_cons]
  · rw [isReturnWordIn_iff]
    exact ⟨isSOW_iff.mpr ⟨by simp, by decide⟩, [], [], [], rfl⟩
  · rw [isReturnWordIn_iff]
    exact ⟨isSOW_iff.mpr ⟨by simp, by decide⟩, [0], [], [0], rfl⟩
  · exact ⟨[0], [2], rfl⟩
  · exact ⟨[], [2], rfl⟩
  · rw [isReturnWordIn_iff]
    rintro ⟨_, z₁, z₂, z₃, hw⟩
    have hinf : [0, 2] <:+: [0, 1, 2, 2, 1, 0] :=
      ⟨z₁, z₂ ++ [2, 0] ++ z₃, by simpa [List.append_assoc] using hw.symm⟩
    have : ¬ ([0, 2] <:+: [0, 1, 2, 2, 1, 0]) := by decide
    exact this hinf

/-- Sharp repair of the first sentence of Lemma `lem_comp` (`Submission.tex:236-238`) for repeat
words when `u` is a proper prefix or proper suffix of `x`. -/
theorem lem_comp_repeat_repair {α : Type*} {w x u r : List α}
    (hx : IsRepeatWordIn x w) (hr : r ≠ [])
    (hsplit : x = u ++ r ∨ x = r ++ u) : IsRepeatWordIn r w := by
  rw [isRepeatWordIn_iff] at hx ⊢
  rcases hx with ⟨hs, z₁, z₂, z₃, rfl⟩
  obtain ⟨_, hnd⟩ := isSOW_iff.mp hs
  rcases hsplit with rfl | rfl
  · refine ⟨isSOW_iff.mpr ⟨hr, (List.nodup_append.mp hnd).2.1⟩, z₁ ++ u, z₂ ++ u, z₃, ?_⟩
    simp [List.append_assoc]
  · refine ⟨isSOW_iff.mpr ⟨hr, (List.nodup_append.mp hnd).1⟩, z₁, u ++ z₂, u ++ z₃, ?_⟩
    simp [List.append_assoc]

/-- Sharp repair of the first sentence of Lemma `lem_comp` (`Submission.tex:236-238`) for return
words when `u` is a proper prefix or proper suffix of `x`. -/
theorem lem_comp_return_repair {α : Type*} {w x u r : List α}
    (hx : IsReturnWordIn x w) (hr : r ≠ [])
    (hsplit : x = u ++ r ∨ x = r ++ u) : IsReturnWordIn r w := by
  rw [isReturnWordIn_iff] at hx ⊢
  rcases hx with ⟨hs, z₁, z₂, z₃, rfl⟩
  obtain ⟨_, hnd⟩ := isSOW_iff.mp hs
  rcases hsplit with rfl | rfl
  · refine ⟨isSOW_iff.mpr ⟨hr, (List.nodup_append.mp hnd).2.1⟩, z₁ ++ u, z₂, u.reverse ++ z₃, ?_⟩
    simp [List.append_assoc]
  · refine ⟨isSOW_iff.mpr ⟨hr, (List.nodup_append.mp hnd).1⟩, z₁, u ++ z₂ ++ u.reverse, z₃, ?_⟩
    simp [List.append_assoc]

/-- Helper: in `w = p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃` (a DOW with `a ≠ b`), every occurrence of
`a` is at `p₁.length` or `p₁.length + 2 + p₂.length`, and every occurrence of `b` is at
`p₁.length + 1` or `p₁.length + 2 + p₂.length + 1`. -/
private lemma idx_in_double_pair {α : Type*} [DecidableEq α] {w p₁ p₂ p₃ : List α} {a b : α}
    (hw : IsDOW w) (hab : a ≠ b) (hw1 : w = p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃) :
    (∀ (i : ℕ), w[i]? = some a → i = p₁.length ∨ i = p₁.length + 2 + p₂.length) ∧
    (∀ (i : ℕ), w[i]? = some b → i = p₁.length + 1 ∨ i = p₁.length + 2 + p₂.length + 1) := by
  have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hab.symm
  have hab_b : (a == b) = false := beq_eq_false_iff_ne.mpr hab
  have hca_w : w.count a = 2 := (isDOW_iff_forall_mem.mp hw) a (by rw [hw1]; simp)
  have hcb_w : w.count b = 2 := (isDOW_iff_forall_mem.mp hw) b (by rw [hw1]; simp)
  have hca_parts : p₁.count a = 0 ∧ p₂.count a = 0 ∧ p₃.count a = 0 := by
    have := congrArg (List.count a) hw1
    simp only [List.count_append, List.count_cons, beq_self_eq_true, hba,
      List.count_nil, Bool.false_eq_true, ↓reduceIte] at this
    omega
  have hcb_parts : p₁.count b = 0 ∧ p₂.count b = 0 ∧ p₃.count b = 0 := by
    have := congrArg (List.count b) hw1
    simp only [List.count_append, List.count_cons, beq_self_eq_true, hab_b,
      List.count_nil, Bool.false_eq_true, ↓reduceIte] at this
    omega
  have hget_block : ∀ (i : ℕ) (x : α), w[i]? = some x →
      (i < p₁.length ∧ x ∈ p₁) ∨ (i = p₁.length ∧ x = a) ∨ (i = p₁.length + 1 ∧ x = b) ∨
      (p₁.length + 2 ≤ i ∧ i < p₁.length + 2 + p₂.length ∧ x ∈ p₂) ∨
      (i = p₁.length + 2 + p₂.length ∧ x = a) ∨ (i = p₁.length + 2 + p₂.length + 1 ∧ x = b) ∨
      (p₁.length + 2 + p₂.length + 2 ≤ i ∧ x ∈ p₃) := by
    intro i x hwi
    rw [hw1] at hwi
    by_cases h1 : i < p₁.length
    · left
      have : p₁[i]? = some x := by
        simpa [List.append_assoc, List.getElem?_append_left h1] using hwi
      exact ⟨h1, List.mem_of_getElem? this⟩
    · by_cases h2 : i < p₁.length + 2
      · have : ([a, b])[i - p₁.length]? = some x := by
          have hrw : p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃ =
              p₁ ++ ([a, b] ++ (p₂ ++ [a, b] ++ p₃)) := by simp [List.append_assoc]
          rw [hrw, List.getElem?_append_right (by omega),
            List.getElem?_append_left (by simp; omega)] at hwi
          exact hwi
        rcases (show i = p₁.length ∨ i = p₁.length + 1 by omega) with rfl | rfl
        · right; left; simp at this; exact ⟨rfl, this.symm⟩
        · right; right; left; simp at this; exact ⟨rfl, this.symm⟩
      · by_cases h3 : i < p₁.length + 2 + p₂.length
        · right; right; right; left
          have : p₂[i - (p₁.length + 2)]? = some x := by
            have hrw : p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃ =
                (p₁ ++ [a, b]) ++ (p₂ ++ ([a, b] ++ p₃)) := by simp [List.append_assoc]
            rw [hrw, List.getElem?_append_right (by simp; omega),
              List.getElem?_append_left (by simp; omega)] at hwi
            simpa [List.length_append] using hwi
          exact ⟨by omega, h3, List.mem_of_getElem? this⟩
        · by_cases h4 : i < p₁.length + 2 + p₂.length + 2
          · have : ([a, b])[i - (p₁.length + 2 + p₂.length)]? = some x := by
              have hrw : p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃ =
                  (p₁ ++ [a, b] ++ p₂) ++ ([a, b] ++ p₃) := by simp [List.append_assoc]
              have hlen : (p₁ ++ [a, b] ++ p₂).length = p₁.length + 2 + p₂.length := by
                simp; omega
              rw [hrw, List.getElem?_append_right (by omega), hlen,
                List.getElem?_append_left (by simp; omega)] at hwi
              exact hwi
            rcases (show i = p₁.length + 2 + p₂.length ∨
                i = p₁.length + 2 + p₂.length + 1 by omega) with rfl | rfl
            · right; right; right; right; left
              have hsub : p₁.length + 2 + p₂.length - (p₁.length + 2 + p₂.length) = 0 := by omega
              rw [hsub] at this; simp at this; exact ⟨rfl, this.symm⟩
            · right; right; right; right; right; left
              have hsub : p₁.length + 2 + p₂.length + 1 - (p₁.length + 2 + p₂.length) = 1 := by
                omega
              rw [hsub] at this; simp at this; exact ⟨rfl, this.symm⟩
          · right; right; right; right; right; right
            have : p₃[i - (p₁.length + 2 + p₂.length + 2)]? = some x := by
              have hrw : p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃ =
                  (p₁ ++ [a, b] ++ p₂ ++ [a, b]) ++ p₃ := by simp [List.append_assoc]
              have hlen : (p₁ ++ [a, b] ++ p₂ ++ [a, b]).length =
                  p₁.length + 2 + p₂.length + 2 := by simp; omega
              rw [hrw, List.getElem?_append_right (by omega), hlen] at hwi
              exact hwi
            exact ⟨by omega, List.mem_of_getElem? this⟩
  constructor
  · intro i hwi
    rcases hget_block i a hwi with ⟨_, hm⟩ | ⟨hi, _⟩ | ⟨_, heq⟩ | ⟨_, _, hm⟩ | ⟨hi, _⟩ |
        ⟨_, heq⟩ | ⟨_, hm⟩
    · exact absurd hm (List.count_eq_zero.mp hca_parts.1)
    · exact Or.inl hi
    · exact absurd heq hab
    · exact absurd hm (List.count_eq_zero.mp hca_parts.2.1)
    · exact Or.inr hi
    · exact absurd heq hab
    · exact absurd hm (List.count_eq_zero.mp hca_parts.2.2)
  · intro i hwi
    rcases hget_block i b hwi with ⟨_, hm⟩ | ⟨_, heq⟩ | ⟨hi, _⟩ | ⟨_, _, hm⟩ | ⟨_, heq⟩ |
        ⟨hi, _⟩ | ⟨_, hm⟩
    · exact absurd hm (List.count_eq_zero.mp hcb_parts.1)
    · exact absurd heq hab.symm
    · exact Or.inl hi
    · exact absurd hm (List.count_eq_zero.mp hcb_parts.2.1)
    · exact absurd heq hab.symm
    · exact Or.inr hi
    · exact absurd hm (List.count_eq_zero.mp hcb_parts.2.2)

/-- Helper: in a DOW `w`, two disjoint factors `[a, b]` and `[b, a]` cannot coexist when
`a ≠ b` and `[a, b]` appears twice disjointly. -/
private lemma no_disjoint_ab_ba_of_double_ab {α : Type*} [DecidableEq α] {w : List α}
    {a b : α} (hw : IsDOW w) (hab : a ≠ b)
    (hrep : ∃ p₁ p₂ p₃ : List α, w = p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃)
    (hret : ∃ q₁ q₂ q₃ : List α,
      w = q₁ ++ [a, b] ++ q₂ ++ [b, a] ++ q₃ ∨ w = q₁ ++ [b, a] ++ q₂ ++ [a, b] ++ q₃) :
    False := by
  rcases hrep with ⟨p₁, p₂, p₃, hw1⟩
  obtain ⟨ha_idx, hb_idx⟩ := idx_in_double_pair hw hab hw1
  rcases hret with ⟨q₁, q₂, q₃, hq | hq⟩
  · have ha1 : w[q₁.length]? = some a := by
      rw [hq, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (le_refl _)]
      simp
    have hb2 : w[q₁.length + 2 + q₂.length]? = some b := by
      have hrw : q₁ ++ [a, b] ++ q₂ ++ [b, a] ++ q₃ =
          (q₁ ++ [a, b] ++ q₂) ++ ([b, a] ++ q₃) := by simp [List.append_assoc]
      have hlen : (q₁ ++ [a, b] ++ q₂).length = q₁.length + 2 + q₂.length := by simp; omega
      rw [hq, hrw, List.getElem?_append_right (by omega), hlen]
      simp
    have ha2 : w[q₁.length + 2 + q₂.length + 1]? = some a := by
      have hrw : q₁ ++ [a, b] ++ q₂ ++ [b, a] ++ q₃ =
          (q₁ ++ [a, b] ++ q₂) ++ ([b, a] ++ q₃) := by simp [List.append_assoc]
      have hlen : (q₁ ++ [a, b] ++ q₂).length = q₁.length + 2 + q₂.length := by simp; omega
      rw [hq, hrw, List.getElem?_append_right (by omega), hlen]
      have hsub : q₁.length + 2 + q₂.length + 1 - (q₁.length + 2 + q₂.length) = 1 := by omega
      rw [hsub]; simp
    have h1 := ha_idx _ ha1
    have h2 := hb_idx _ hb2
    have h3 := ha_idx _ ha2
    omega
  · have hb1 : w[q₁.length]? = some b := by
      rw [hq, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (le_refl _)]
      simp
    have ha1 : w[q₁.length + 1]? = some a := by
      rw [hq, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by omega)]
      have hsub : q₁.length + 1 - q₁.length = 1 := by omega
      rw [hsub]; simp
    have ha2 : w[q₁.length + 2 + q₂.length]? = some a := by
      have hrw : q₁ ++ [b, a] ++ q₂ ++ [a, b] ++ q₃ =
          (q₁ ++ [b, a] ++ q₂) ++ ([a, b] ++ q₃) := by simp [List.append_assoc]
      have hlen : (q₁ ++ [b, a] ++ q₂).length = q₁.length + 2 + q₂.length := by simp; omega
      rw [hq, hrw, List.getElem?_append_right (by omega), hlen]
      simp
    have h1 := hb_idx _ hb1
    have h2 := ha_idx _ ha1
    have h3 := ha_idx _ ha2
    omega

/-- Helper: if `a ∈ u` and `u.length ≥ 2`, then `a` has a neighbor `b` in `u` (`[a, b] <:+: u`
or `[b, a] <:+: u`). -/
private lemma exists_neighbor_in_list {α : Type*} {u : List α} {a : α}
    (ha : a ∈ u) (hlen : 2 ≤ u.length) :
    ∃ b : α, [a, b] <:+: u ∨ [b, a] <:+: u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  by_cases hi1 : i + 1 < u.length
  · refine ⟨u[i + 1]'hi1, Or.inl ?_⟩
    refine ⟨u.take i, u.drop (i + 2), ?_⟩
    have h1 : u.take i ++ [u[i]'hi] = u.take (i + 1) :=
      (List.take_succ_eq_append_getElem hi).symm
    have h2 : u.take (i + 1) ++ [u[i + 1]'hi1] = u.take (i + 2) :=
      (List.take_succ_eq_append_getElem hi1).symm
    calc u.take i ++ [u[i]'hi, u[i + 1]'hi1] ++ u.drop (i + 2)
        = ((u.take i ++ [u[i]'hi]) ++ [u[i + 1]'hi1]) ++ u.drop (i + 2) := by
          simp [List.append_assoc]
      _ = u.take (i + 2) ++ u.drop (i + 2) := by rw [h1, h2]
      _ = u := List.take_append_drop (i + 2) u
  · have hi_pos : 0 < i := by omega
    refine ⟨u[i - 1]'(by omega), Or.inr ?_⟩
    refine ⟨u.take (i - 1), u.drop (i + 1), ?_⟩
    have h1 : u.take (i - 1) ++ [u[i - 1]'(by omega)] = u.take i := by
      have := (List.take_succ_eq_append_getElem (l := u) (i := i - 1) (by omega)).symm
      have heq : i - 1 + 1 = i := by omega
      rwa [heq] at this
    have h2 : u.take i ++ [u[i]'hi] = u.take (i + 1) :=
      (List.take_succ_eq_append_getElem hi).symm
    calc u.take (i - 1) ++ [u[i - 1]'(by omega), u[i]'hi] ++ u.drop (i + 1)
        = ((u.take (i - 1) ++ [u[i - 1]'(by omega)]) ++ [u[i]'hi]) ++ u.drop (i + 1) := by
          simp only [List.append_assoc, List.cons_append, List.nil_append]
      _ = u.take (i + 1) ++ u.drop (i + 1) := by rw [h1, h2]
      _ = u := List.take_append_drop (i + 1) u

/-- Helper: if `[a, b]` appears twice disjointly in a DOW `w` (`a ≠ b`), then any factor `[a, c]`
of `w` must satisfy `c = b`. -/
private lemma eq_of_infix_pair_of_double {α : Type*} [DecidableEq α] {w : List α}
    {a b c : α} (hw : IsDOW w) (hab : a ≠ b)
    (hrep : ∃ p₁ p₂ p₃ : List α, w = p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃)
    (hinf : [a, c] <:+: w) : c = b := by
  rcases hrep with ⟨p₁, p₂, p₃, hw1⟩
  rcases hinf with ⟨q₁, q₂, hq⟩
  obtain ⟨ha_idx, _⟩ := idx_in_double_pair hw hab hw1
  have hwa : w[q₁.length]? = some a := by
    rw [← hq, List.append_assoc, List.getElem?_append_right (le_refl _)]; simp
  have hwc : w[q₁.length + 1]? = some c := by
    rw [← hq, List.append_assoc, List.getElem?_append_right (by omega)]
    have hsub : q₁.length + 1 - q₁.length = 1 := by omega
    rw [hsub]; simp
  rcases ha_idx q₁.length hwa with heq | heq
  · have hwb : w[q₁.length + 1]? = some b := by
      rw [hw1, heq, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by omega)]
      have hsub : p₁.length + 1 - p₁.length = 1 := by omega
      rw [hsub]; simp
    exact Option.some.inj (hwc.symm.trans hwb)
  · have hwb : w[q₁.length + 1]? = some b := by
      have hrw : p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃ =
          (p₁ ++ [a, b] ++ p₂) ++ ([a, b] ++ p₃) := by simp [List.append_assoc]
      have hlen : (p₁ ++ [a, b] ++ p₂).length = p₁.length + 2 + p₂.length := by simp; omega
      rw [hw1, hrw, heq, List.getElem?_append_right (by omega), hlen]
      have hsub : p₁.length + 2 + p₂.length + 1 - (p₁.length + 2 + p₂.length) = 1 := by omega
      rw [hsub]; simp
    exact Option.some.inj (hwc.symm.trans hwb)

/-- Lemma `lem_comp` ("Furthermore" clause, `Submission.tex:239-240`):
if `x ++ x` is a repeat word and `y ++ y.reverse` is a return word in a DOW `w`, then any common
factor `u` of `x` and `y` is empty unless `|x| = 1` or `|y| = 1`. -/
theorem lem_comp_repeat_return {α : Type*} [DecidableEq α] {w x y u : List α}
    (hw : IsDOW w) (hx : IsRepeatWordIn x w) (hy : IsReturnWordIn y w)
    (hux : u <:+: x) (huy : u <:+: y) :
    u = [] ∨ x.length = 1 ∨ y.length = 1 := by
  by_contra h
  push Not at h
  rcases h with ⟨hu_ne, hx1, hy1⟩
  have hx_len : 2 ≤ x.length := by
    have := isSOW_length_pos ((isRepeatWordIn_iff.mp hx).1); omega
  have hy_len : 2 ≤ y.length := by
    have := isSOW_length_pos ((isReturnWordIn_iff.mp hy).1); omega
  obtain ⟨a, ha_u⟩ := List.exists_mem_of_ne_nil u hu_ne
  have ha_x : a ∈ x := hux.subset ha_u
  have ha_y : a ∈ y := huy.subset ha_u
  have core : ∀ {w' x' y' : List α}, IsDOW w' → IsRepeatWordIn x' w' → IsReturnWordIn y' w' →
      2 ≤ y'.length → a ∈ y' → ∀ b, [a, b] <:+: x' → False := by
    intro w' x' y' hw' hx' hy' hy'2 hay' b habx
    have hx'_iff := isRepeatWordIn_iff.mp hx'
    have hy'_iff := isReturnWordIn_iff.mp hy'
    have hab : a ≠ b := by
      rcases habx with ⟨l₁, l₂, hl⟩
      have hnd := (isSOW_iff.mp hx'_iff.1).2
      rw [← hl] at hnd
      have := (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1
      exact fun h => (List.nodup_cons.mp this).1 (by simp [h])
    rcases hx'_iff with ⟨_, z₁, z₂, z₃, hw'x⟩
    rcases habx with ⟨l₁, l₂, hlx⟩
    have hrep : ∃ p₁ p₂ p₃, w' = p₁ ++ [a, b] ++ p₂ ++ [a, b] ++ p₃ := by
      refine ⟨z₁ ++ l₁, l₂ ++ z₂ ++ l₁, l₂ ++ z₃, ?_⟩
      rw [hw'x, ← hlx]
      simp [List.append_assoc]
    obtain ⟨c, hcy⟩ := exists_neighbor_in_list hay' hy'2
    rcases hy'_iff with ⟨_, r₁, r₂, r₃, hw'y⟩
    rcases hcy with ⟨m₁, m₂, hmy⟩ | ⟨m₁, m₂, hmy⟩
    · have hinf_ac : [a, c] <:+: w' := ⟨r₁ ++ m₁, m₂ ++ r₂ ++ y'.reverse ++ r₃, by
        have : r₁ ++ (m₁ ++ [a, c] ++ m₂) ++ r₂ ++ y'.reverse ++ r₃ = w' := by rw [hmy, hw'y]
        simpa [List.append_assoc] using this⟩
      have hcb : c = b := eq_of_infix_pair_of_double hw' hab hrep hinf_ac
      subst hcb
      apply no_disjoint_ab_ba_of_double_ab hw' hab hrep
      refine ⟨r₁ ++ m₁, m₂ ++ r₂ ++ m₂.reverse, m₁.reverse ++ r₃, Or.inl ?_⟩
      rw [hw'y]
      conv_lhs => rw [← hmy]
      simp [List.append_assoc]
    · have hinf_ac : [a, c] <:+: w' := ⟨r₁ ++ y' ++ r₂ ++ m₂.reverse, m₁.reverse ++ r₃, by
        have : r₁ ++ y' ++ r₂ ++ (m₁ ++ [c, a] ++ m₂).reverse ++ r₃ = w' := by rw [hmy, hw'y]
        simpa [List.append_assoc] using this⟩
      have hcb : c = b := eq_of_infix_pair_of_double hw' hab hrep hinf_ac
      subst hcb
      apply no_disjoint_ab_ba_of_double_ab hw' hab hrep
      refine ⟨r₁ ++ m₁, m₂ ++ r₂ ++ m₂.reverse, m₁.reverse ++ r₃, Or.inr ?_⟩
      rw [hw'y]
      conv_lhs => rw [← hmy]
      simp [List.append_assoc]
  obtain ⟨b, habx | hbax⟩ := exists_neighbor_in_list ha_x hx_len
  · exact core hw hx hy hy_len ha_y b habx
  · have hwr : IsDOW w.reverse := isDOW_reverse.mpr hw
    have hxr : IsRepeatWordIn x.reverse w.reverse := by
      rw [isRepeatWordIn_iff] at hx ⊢
      rcases hx with ⟨hs, z₁, z₂, z₃, rfl⟩
      refine ⟨isSOW_reverse.mpr hs, z₃.reverse, z₂.reverse, z₁.reverse, ?_⟩
      simp [List.append_assoc]
    have hyr : IsReturnWordIn y w.reverse := by
      rw [isReturnWordIn_iff] at hy ⊢
      rcases hy with ⟨hs, z₁, z₂, z₃, rfl⟩
      refine ⟨hs, z₃.reverse, z₂.reverse, z₁.reverse, ?_⟩
      simp [List.append_assoc]
    have hab_xr : [a, b] <:+: x.reverse := by
      rcases hbax with ⟨l₁, l₂, hl⟩
      exact ⟨l₂.reverse, l₁.reverse, by rw [← hl]; simp [List.append_assoc]⟩
    exact core hwr hxr hyr hy_len ha_y b hab_xr

/-! ### Five-Factor Decomposition (`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄`) -/

/-- General five-factor decomposition of `w` at four sorted 1-based positions
`1 ≤ p₁ ≤ p₂ ≤ p₃ ≤ p₄ ≤ |w| + 1`. -/
lemma word_five_split {α : Type*} (w : List α) {p₁ p₂ p₃ p₄ : ℕ}
    (h1 : 1 ≤ p₁) (h12 : p₁ ≤ p₂) (h23 : p₂ ≤ p₃) (h34 : p₃ ≤ p₄) (h4 : p₄ ≤ w.length + 1) :
    ∃ z₀ z₁ z₂ z₃ z₄ : List α,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = p₁ - 1 ∧
      z₁.length = p₂ - p₁ ∧
      z₂.length = p₃ - p₂ ∧
      z₃.length = p₄ - p₃ ∧
      z₄.length = w.length - (p₄ - 1) := by
  refine ⟨w.take (p₁ - 1),
    (w.drop (p₁ - 1)).take (p₂ - p₁),
    (w.drop (p₂ - 1)).take (p₃ - p₂),
    (w.drop (p₃ - 1)).take (p₄ - p₃),
    w.drop (p₄ - 1), ?_, by simp; omega, by simp; omega, by simp; omega, by simp; omega, by simp⟩
  have s1 : (w.drop (p₃ - 1)).take (p₄ - p₃) ++ w.drop (p₄ - 1) = w.drop (p₃ - 1) := by
    have : w.drop (p₄ - 1) = (w.drop (p₃ - 1)).drop (p₄ - p₃) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  have s2 : (w.drop (p₂ - 1)).take (p₃ - p₂) ++ w.drop (p₃ - 1) = w.drop (p₂ - 1) := by
    have : w.drop (p₃ - 1) = (w.drop (p₂ - 1)).drop (p₃ - p₂) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  have s3 : (w.drop (p₁ - 1)).take (p₂ - p₁) ++ w.drop (p₂ - 1) = w.drop (p₁ - 1) := by
    have : w.drop (p₂ - 1) = (w.drop (p₁ - 1)).drop (p₂ - p₁) := by
      rw [List.drop_drop]; congr 1; omega
    rw [this, List.take_append_drop]
  simp only [List.append_assoc, s1, s2, s3, List.take_append_drop]

private lemma nodup_length_le_of_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ a ∈ l₁, a ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub x (by simp)
    have hsub' : ∀ a ∈ xs, a ∈ l₂.erase x := by
      intro a ha
      have hne : a ≠ x := fun h => hnd.1 (h ▸ ha)
      exact (List.mem_erase_of_ne hne).mpr (hsub a (by simp [ha]))
    have hle := ih hnd.2 hsub'
    have her : (l₂.erase x).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem hx]
      have := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

/-- In a DOW `w`, if `w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄` and `z₁, z₃` are SOWs disjoint from
`z₀, z₂, z₄`, then `|z₁| = |z₃|` and `∀ a, a ∈ z₁ ↔ a ∈ z₃`. -/
lemma eq_length_of_disjoint_SOW_pair {α : Type*} [DecidableEq α]
    {z₀ z₁ z₂ z₃ z₄ : List α}
    (hw : IsDOW (z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄))
    (hs1 : IsSOW z₁) (hs3 : IsSOW z₃)
    (hd1 : ∀ a ∈ z₁, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄)
    (hd3 : ∀ a ∈ z₃, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄) :
    z₁.length = z₃.length ∧ ∀ a, a ∈ z₁ ↔ a ∈ z₃ := by
  have hmem : ∀ a, a ∈ z₁ ↔ a ∈ z₃ := by
    intro a
    constructor
    · intro ha1
      have hcw : (z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄).count a = 2 :=
        (isDOW_iff_forall_mem.mp hw) a (by simp [ha1])
      obtain ⟨h0, h2, h4⟩ := hd1 a ha1
      have hc0 : z₀.count a = 0 := List.count_eq_zero.mpr h0
      have hc2 : z₂.count a = 0 := List.count_eq_zero.mpr h2
      have hc4 : z₄.count a = 0 := List.count_eq_zero.mpr h4
      have hc1 : z₁.count a = 1 := isSOW_count_eq_one hs1 ha1
      simp only [List.count_append, hc0, hc1, hc2, hc4] at hcw
      have hc3 : 0 < z₃.count a := by omega
      exact List.count_pos_iff.mp hc3
    · intro ha3
      have hcw : (z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄).count a = 2 :=
        (isDOW_iff_forall_mem.mp hw) a (by simp [ha3])
      obtain ⟨h0, h2, h4⟩ := hd3 a ha3
      have hc0 : z₀.count a = 0 := List.count_eq_zero.mpr h0
      have hc2 : z₂.count a = 0 := List.count_eq_zero.mpr h2
      have hc4 : z₄.count a = 0 := List.count_eq_zero.mpr h4
      have hc3 : z₃.count a = 1 := isSOW_count_eq_one hs3 ha3
      simp only [List.count_append, hc0, hc3, hc2, hc4] at hcw
      have hc1 : 0 < z₁.count a := by omega
      exact List.count_pos_iff.mp hc1
  refine ⟨?_, hmem⟩
  have hle1 : z₁.length ≤ z₃.length :=
    nodup_length_le_of_subset (isSOW_iff.mp hs1).2 (fun a ha => (hmem a).mp ha)
  have hle2 : z₃.length ≤ z₁.length :=
    nodup_length_le_of_subset (isSOW_iff.mp hs3).2 (fun a ha => (hmem a).mpr ha)
  omega

/-- If a list is fixed by `List.map f`, then every element of the list is a fixed point of `f`. -/
private lemma fix_of_map_eq {α : Type*} {f : Equiv.Perm α} {l : List α}
    (hl : l.map f = l) {a : α} (ha : a ∈ l) : f a = a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := congrArg (fun m => m[i]?) hl
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at this
  exact Option.some.inj this

/-- General interleaving reduction (`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄`):
extracts `(u ++ z₁).map f = z₁ ++ u`, `(u₁' ++ z₃).map f = z₃ ++ u₂'`, `z₁, z₃` SOWs of equal
length disjoint from `z₀, z₂, z₄, u`, and `f` fixing `z₀, z₂, z₄`. -/
theorem interleaving_five_split {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hint : I₁.Interleaving I₂) (hf : (insertWord w I₁).map f = insertWord w I₂) :
    let u := freshSOW w I₁.len
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₂.k - I₁.k ∧
      z₂.length = I₁.l - I₂.k ∧
      z₃.length = I₂.l - I₁.l ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      z₀.map f = z₀ ∧ z₂.map f = z₂ ∧ z₄.map f = z₄ ∧
      (u ++ z₁).map f = z₁ ++ u ∧
      (I₁.kind.applySecond u ++ z₃).map f = z₃ ++ I₂.kind.applySecond u ∧
      IsSOW z₁ ∧ IsSOW z₃ ∧ z₁.length = z₃.length := by
  have hlen : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ (wordEquiv_iff.mpr ⟨f, hf⟩)
  rw [insertion_validFor_iff] at h₁ h₂
  rw [insertion_interleaving_iff] at hint
  rcases h₁ with ⟨hν, hk1, hkl1, hl1⟩
  rcases h₂ with ⟨_, hk2, hkl2, hl2⟩
  rcases hint with ⟨hk12, hk2l1, hl12⟩
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4⟩ :=
    word_five_split w hk1 (by omega) hk2l1 (by omega) hl2
  set u := freshSOW w I₁.len
  have hu2 : freshSOW w I₂.len = u := by simp [u, hlen]
  have hw1 : insertWord w I₁ =
      z₀ ++ u ++ z₁ ++ z₂ ++ I₁.kind.applySecond u ++ z₃ ++ z₄ := by
    have hsplit1 : w = z₀ ++ (z₁ ++ z₂) ++ (z₃ ++ z₄) := by simp [hw_eq, List.append_assoc]
    rw [insertWord_eq_of_split hsplit1 hk1 hz0.symm (by simp [hz0, hz1, hz2]; omega) hkl1]
    simp [u, List.append_assoc]
  have hw2 : insertWord w I₂ =
      z₀ ++ z₁ ++ u ++ z₂ ++ z₃ ++ I₂.kind.applySecond u ++ z₄ := by
    have hsplit2 : w = (z₀ ++ z₁) ++ (z₂ ++ z₃) ++ z₄ := by simp [hw_eq, List.append_assoc]
    rw [insertWord_eq_of_split hsplit2 hk2 (by simp [hz0, hz1]; omega)
      (by simp [hz0, hz1, hz2, hz3]; omega) hkl2, hu2]
    simp [List.append_assoc]
  rw [hw1, hw2] at hf
  have hmap_all : z₀.map f ++ ((u ++ z₁).map f ++ (z₂.map f ++
      ((I₁.kind.applySecond u ++ z₃).map f ++ z₄.map f))) =
      z₀ ++ ((z₁ ++ u) ++ (z₂ ++ ((z₃ ++ I₂.kind.applySecond u) ++ z₄))) := by
    simpa [List.map_append, List.append_assoc] using hf
  have hfz0 : z₀.map f = z₀ := List.append_inj_left hmap_all (by simp)
  have hrem1 := List.append_inj_right hmap_all (by simp)
  have hfuz1 : (u ++ z₁).map f = z₁ ++ u := List.append_inj_left hrem1 (by simp; omega)
  have hrem2 := List.append_inj_right hrem1 (by simp; omega)
  have hfz2 : z₂.map f = z₂ := List.append_inj_left hrem2 (by simp)
  have hrem3 := List.append_inj_right hrem2 (by simp)
  have hfuz3 : (I₁.kind.applySecond u ++ z₃).map f = z₃ ++ I₂.kind.applySecond u :=
    List.append_inj_left hrem3 (by simp; omega)
  have hfz4 : z₄.map f = z₄ := List.append_inj_right hrem3 (by simp; omega)
  have hu_sow : IsSOW u := freshSOW_isSOW w hν
  have hu1_sow : IsSOW (I₁.kind.applySecond u) := by
    cases I₁.kind
    · rw [applySecond_rep]; exact hu_sow
    · rw [applySecond_ret]; exact isSOW_reverse.mpr hu_sow
  have hz1_ne : z₁ ≠ [] := by intro h; simp [h] at hz1; omega
  have hz3_ne : z₃ ≠ [] := by intro h; simp [h] at hz3; omega
  have hdisj_u_z1 : ∀ a ∈ u, a ∉ z₁ := fun a ha h1 =>
    freshSOW_disjoint w I₁.len ha (by rw [hw_eq]; simp [h1])
  have hdisj_u1_z3 : ∀ a ∈ I₁.kind.applySecond u, a ∉ z₃ := fun a ha h3 =>
    freshSOW_disjoint w I₁.len ((applySecond_mem _ _ _).mp ha) (by rw [hw_eq]; simp [h3])
  have hsow1 : IsSOW z₁ := isSOW_of_shift_equiv hu_sow hz1_ne hdisj_u_z1 hfuz1
  have hsow3 : IsSOW z₃ := isSOW_of_shift_equiv hu1_sow hz3_ne hdisj_u1_z3 hfuz3
  have hu_ne : u ≠ [] := (isSOW_iff.mp hu_sow).1
  have hu1_ne : I₁.kind.applySecond u ≠ [] := (isSOW_iff.mp hu1_sow).1
  have hd1 : ∀ a ∈ z₁, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄ := by
    intro a ha
    exact ⟨fun h0 =>
        not_mem_of_shift_equiv_fixed hu_ne hdisj_u_z1 hfuz1 (fix_of_map_eq hfz0 h0) ha,
      fun h2 =>
        not_mem_of_shift_equiv_fixed hu_ne hdisj_u_z1 hfuz1 (fix_of_map_eq hfz2 h2) ha,
      fun h4 =>
        not_mem_of_shift_equiv_fixed hu_ne hdisj_u_z1 hfuz1 (fix_of_map_eq hfz4 h4) ha⟩
  have hd3 : ∀ a ∈ z₃, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄ := by
    intro a ha
    exact ⟨fun h0 =>
        not_mem_of_shift_equiv_fixed hu1_ne hdisj_u1_z3 hfuz3 (fix_of_map_eq hfz0 h0) ha,
      fun h2 =>
        not_mem_of_shift_equiv_fixed hu1_ne hdisj_u1_z3 hfuz3 (fix_of_map_eq hfz2 h2) ha,
      fun h4 =>
        not_mem_of_shift_equiv_fixed hu1_ne hdisj_u1_z3 hfuz3 (fix_of_map_eq hfz4 h4) ha⟩
  have heq_len := (eq_length_of_disjoint_SOW_pair (hw_eq ▸ hw) hsow1 hsow3 hd1 hd3).1
  exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
    hfz0, hfz2, hfz4, hfuz1, hfuz3, hsow1, hsow3, heq_len⟩

/-- General nested reduction (`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄`):
extracts `(u ++ z₁).map f = z₁ ++ u`, `(z₃ ++ u₁').map f = u₂' ++ z₃`, `z₁, z₃` SOWs of equal
length disjoint from `z₀, z₂, z₄, u`, and `f` fixing `z₀, z₂, z₄`. -/
theorem nested_five_split {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hnest : I₁.Nested I₂) (hf : (insertWord w I₁).map f = insertWord w I₂) :
    let u := freshSOW w I₁.len
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₂.k - I₁.k ∧
      z₂.length = I₂.l - I₂.k ∧
      z₃.length = I₁.l - I₂.l ∧
      z₄.length = w.length - (I₁.l - 1) ∧
      z₀.map f = z₀ ∧ z₂.map f = z₂ ∧ z₄.map f = z₄ ∧
      (u ++ z₁).map f = z₁ ++ u ∧
      (z₃ ++ I₁.kind.applySecond u).map f = I₂.kind.applySecond u ++ z₃ ∧
      IsSOW z₁ ∧ IsSOW z₃ ∧ z₁.length = z₃.length := by
  have hlen : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ (wordEquiv_iff.mpr ⟨f, hf⟩)
  rw [insertion_validFor_iff] at h₁ h₂
  rw [insertion_nested_iff] at hnest
  rcases h₁ with ⟨hν, hk1, hkl1, hl1⟩
  rcases h₂ with ⟨_, hk2, hkl2, hl2⟩
  rcases hnest with ⟨hk12, hk2l2, hl21⟩
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4⟩ :=
    word_five_split w hk1 (by omega) hk2l2 (by omega) hl1
  set u := freshSOW w I₁.len
  have hu2 : freshSOW w I₂.len = u := by simp [u, hlen]
  have hw1 : insertWord w I₁ =
      z₀ ++ u ++ z₁ ++ z₂ ++ z₃ ++ I₁.kind.applySecond u ++ z₄ := by
    have hsplit1 : w = z₀ ++ (z₁ ++ z₂ ++ z₃) ++ z₄ := by simp [hw_eq, List.append_assoc]
    rw [insertWord_eq_of_split hsplit1 hk1 hz0.symm (by simp [hz0, hz1, hz2, hz3]; omega) hkl1]
    simp [u, List.append_assoc]
  have hw2 : insertWord w I₂ =
      z₀ ++ z₁ ++ u ++ z₂ ++ I₂.kind.applySecond u ++ z₃ ++ z₄ := by
    have hsplit2 : w = (z₀ ++ z₁) ++ z₂ ++ (z₃ ++ z₄) := by simp [hw_eq, List.append_assoc]
    rw [insertWord_eq_of_split hsplit2 hk2 (by simp [hz0, hz1]; omega)
      (by simp [hz0, hz1, hz2]; omega) hkl2, hu2]
    simp [List.append_assoc]
  rw [hw1, hw2] at hf
  have hmap_all : z₀.map f ++ ((u ++ z₁).map f ++ (z₂.map f ++
      ((z₃ ++ I₁.kind.applySecond u).map f ++ z₄.map f))) =
      z₀ ++ ((z₁ ++ u) ++ (z₂ ++ ((I₂.kind.applySecond u ++ z₃) ++ z₄))) := by
    simpa [List.map_append, List.append_assoc] using hf
  have hfz0 : z₀.map f = z₀ := List.append_inj_left hmap_all (by simp)
  have hrem1 := List.append_inj_right hmap_all (by simp)
  have hfuz1 : (u ++ z₁).map f = z₁ ++ u := List.append_inj_left hrem1 (by simp; omega)
  have hrem2 := List.append_inj_right hrem1 (by simp; omega)
  have hfz2 : z₂.map f = z₂ := List.append_inj_left hrem2 (by simp)
  have hrem3 := List.append_inj_right hrem2 (by simp)
  have hfz3u : (z₃ ++ I₁.kind.applySecond u).map f = I₂.kind.applySecond u ++ z₃ :=
    List.append_inj_left hrem3 (by simp; omega)
  have hfz4 : z₄.map f = z₄ := List.append_inj_right hrem3 (by simp; omega)
  have hfz3r : ((I₁.kind.applySecond u).reverse ++ z₃.reverse).map f =
      z₃.reverse ++ (I₂.kind.applySecond u).reverse := by
    have := congrArg List.reverse hfz3u
    simpa [List.map_reverse] using this
  have hu_sow : IsSOW u := freshSOW_isSOW w hν
  have hu1r_sow : IsSOW (I₁.kind.applySecond u).reverse := by
    cases I₁.kind
    · rw [applySecond_rep]; exact isSOW_reverse.mpr hu_sow
    · rw [applySecond_ret, List.reverse_reverse]; exact hu_sow
  have hz1_ne : z₁ ≠ [] := by intro h; simp [h] at hz1; omega
  have hz3_ne : z₃ ≠ [] := by intro h; simp [h] at hz3; omega
  have hdisj_u_z1 : ∀ a ∈ u, a ∉ z₁ := fun a ha h1 =>
    freshSOW_disjoint w I₁.len ha (by rw [hw_eq]; simp [h1])
  have hdisj_u1r_z3r : ∀ a ∈ (I₁.kind.applySecond u).reverse, a ∉ z₃.reverse := fun a ha h3 => by
    rw [List.mem_reverse] at ha h3
    exact freshSOW_disjoint w I₁.len ((applySecond_mem _ _ _).mp ha) (by rw [hw_eq]; simp [h3])
  have hsow1 : IsSOW z₁ := isSOW_of_shift_equiv hu_sow hz1_ne hdisj_u_z1 hfuz1
  have hsow3 : IsSOW z₃ := isSOW_reverse.mp
    (isSOW_of_shift_equiv hu1r_sow (by simpa using hz3_ne) hdisj_u1r_z3r hfz3r)
  have hu_ne : u ≠ [] := (isSOW_iff.mp hu_sow).1
  have hu1r_ne : (I₁.kind.applySecond u).reverse ≠ [] := (isSOW_iff.mp hu1r_sow).1
  have hd1 : ∀ a ∈ z₁, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄ := by
    intro a ha
    exact ⟨fun h0 =>
        not_mem_of_shift_equiv_fixed hu_ne hdisj_u_z1 hfuz1 (fix_of_map_eq hfz0 h0) ha,
      fun h2 =>
        not_mem_of_shift_equiv_fixed hu_ne hdisj_u_z1 hfuz1 (fix_of_map_eq hfz2 h2) ha,
      fun h4 =>
        not_mem_of_shift_equiv_fixed hu_ne hdisj_u_z1 hfuz1 (fix_of_map_eq hfz4 h4) ha⟩
  have hd3 : ∀ a ∈ z₃, a ∉ z₀ ∧ a ∉ z₂ ∧ a ∉ z₄ := by
    intro a ha
    have har : a ∈ z₃.reverse := List.mem_reverse.mpr ha
    exact ⟨fun h0 =>
        not_mem_of_shift_equiv_fixed hu1r_ne hdisj_u1r_z3r hfz3r (fix_of_map_eq hfz0 h0) har,
      fun h2 =>
        not_mem_of_shift_equiv_fixed hu1r_ne hdisj_u1r_z3r hfz3r (fix_of_map_eq hfz2 h2) har,
      fun h4 =>
        not_mem_of_shift_equiv_fixed hu1r_ne hdisj_u1r_z3r hfz3r (fix_of_map_eq hfz4 h4) har⟩
  have heq_len := (eq_length_of_disjoint_SOW_pair (hw_eq ▸ hw) hsow1 hsow3 hd1 hd3).1
  exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4,
    hfz0, hfz2, hfz4, hfuz1, hfz3u, hsow1, hsow3, heq_len⟩

/-- General sequential reduction (`w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄`):
extracts `(u ++ z₁ ++ u₁' ++ z₂ ++ z₃).map f = z₁ ++ z₂ ++ u ++ z₃ ++ u₂'` and proves that
the active window `z₁ ++ z₂ ++ z₃` is itself a DOW disjoint from `z₀` and `z₄`. -/
theorem sequential_five_split {w : List ℕ} {I₁ I₂ : Insertion} {f : Equiv.Perm ℕ}
    (hw : IsDOW w) (h₁ : I₁.ValidFor w) (h₂ : I₂.ValidFor w)
    (hseq : I₁.Sequential I₂) (hf : (insertWord w I₁).map f = insertWord w I₂) :
    let u := freshSOW w I₁.len
    ∃ z₀ z₁ z₂ z₃ z₄ : List ℕ,
      w = z₀ ++ z₁ ++ z₂ ++ z₃ ++ z₄ ∧
      z₀.length = I₁.k - 1 ∧
      z₁.length = I₁.l - I₁.k ∧
      z₂.length = I₂.k - I₁.l ∧
      z₃.length = I₂.l - I₂.k ∧
      z₄.length = w.length - (I₂.l - 1) ∧
      z₀.map f = z₀ ∧ z₄.map f = z₄ ∧
      (u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃).map f =
        z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u ∧
      IsDOW (z₁ ++ z₂ ++ z₃) := by
  have hlen : I₁.len = I₂.len := eq_len_of_insertWord_equiv h₁ h₂ (wordEquiv_iff.mpr ⟨f, hf⟩)
  rw [insertion_validFor_iff] at h₁ h₂
  rw [insertion_sequential_iff] at hseq
  rcases h₁ with ⟨hν, hk1, hkl1, hl1⟩
  rcases h₂ with ⟨_, hk2, hkl2, hl2⟩
  rcases hseq with ⟨_, hl1k2, _⟩
  obtain ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4⟩ :=
    word_five_split w hk1 hkl1 (by omega) hkl2 hl2
  set u := freshSOW w I₁.len
  have hu2 : freshSOW w I₂.len = u := by simp [u, hlen]
  have hw1 : insertWord w I₁ =
      z₀ ++ (u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃) ++ z₄ := by
    have hsplit1 : w = z₀ ++ z₁ ++ (z₂ ++ z₃ ++ z₄) := by simp [hw_eq, List.append_assoc]
    rw [insertWord_eq_of_split hsplit1 hk1 hz0.symm (by simp [hz0, hz1]; omega) hkl1]
    simp [u, List.append_assoc]
  have hw2 : insertWord w I₂ =
      z₀ ++ (z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u) ++ z₄ := by
    have hsplit2 : w = (z₀ ++ z₁ ++ z₂) ++ z₃ ++ z₄ := by simp [hw_eq, List.append_assoc]
    rw [insertWord_eq_of_split hsplit2 hk2 (by simp [hz0, hz1, hz2]; omega)
      (by simp [hz0, hz1, hz2, hz3]; omega) hkl2, hu2]
    simp [List.append_assoc]
  rw [hw1, hw2] at hf
  have hmap_all : z₀.map f ++ ((u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃).map f ++ z₄.map f) =
      z₀ ++ ((z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u) ++ z₄) := by
    simpa [List.map_append, List.append_assoc] using hf
  have hfz0 : z₀.map f = z₀ := List.append_inj_left hmap_all (by simp)
  have hrem1 := List.append_inj_right hmap_all (by simp)
  have hfmid : (u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃).map f =
      z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u :=
    List.append_inj_left hrem1 (by simp; omega)
  have hfz4 : z₄.map f = z₄ := List.append_inj_right hrem1 (by simp; omega)
  have hdisj : ∀ a ∈ z₁ ++ z₂ ++ z₃, a ∉ z₀ ∧ a ∉ z₄ := by
    intro a ha
    have hnot_fix : f a ≠ a := by
      intro hfa
      set L := u ++ z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃
      set R := z₁ ++ z₂ ++ u ++ z₃ ++ I₂.kind.applySecond u
      have hau : a ∉ u := fun hu =>
        freshSOW_disjoint w I₁.len hu (by rw [hw_eq]; simp only [List.mem_append] at ha ⊢; tauto)
      have hidx_eq : ∀ i : ℕ, L[i]? = some a ↔ R[i]? = some a := by
        intro i
        have := congrArg (fun m => m[i]?) hfmid
        rw [List.getElem?_map] at this
        constructor
        · intro hL; rw [← this, hL]; simp [hfa]
        · intro hR
          rw [hR] at this
          cases hL : L[i]? with
          | none => simp [hL] at this
          | some b =>
            simp only [hL, Option.map_some, Option.some.injEq] at this
            have : b = a := f.injective (this.trans hfa.symm)
            rw [this]
      have hu_len : u.length = I₁.len := freshSOW_length w I₁.len
      have hu1_len : (I₁.kind.applySecond u).length = I₁.len := by simp [hu_len]
      have hno_mem : ∀ j, j < (z₁ ++ z₂ ++ z₃).length → (z₁ ++ z₂ ++ z₃)[j]? = some a → False := by
        intro j
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          intro hj hzj
          by_cases hj12 : j < (z₁ ++ z₂).length
          · have hRj : R[j]? = some a := by
              have h1 : (z₁ ++ z₂ ++ z₃)[j]? = (z₁ ++ z₂)[j]? := List.getElem?_append_left hj12
              have h2 : R[j]? = (z₁ ++ z₂)[j]? := by
                have hrw : R = (z₁ ++ z₂) ++ (u ++ z₃ ++ I₂.kind.applySecond u) := by
                  simp [R, List.append_assoc]
                rw [hrw, List.getElem?_append_left hj12]
              rw [h2, ← h1]; exact hzj
            have hLj : L[j]? = some a := (hidx_eq j).mpr hRj
            by_cases hju : j < u.length
            · have : u[j]? = some a := by
                have : L[j]? = u[j]? := by
                  have hrw : L = u ++ (z₁ ++ I₁.kind.applySecond u ++ z₂ ++ z₃) := by
                    simp [L, List.append_assoc]
                  rw [hrw, List.getElem?_append_left hju]
                rw [← this, hLj]
              exact hau (List.mem_of_getElem? this)
            · by_cases hj_z1 : j < u.length + z₁.length
              · have hsub : (z₁ ++ z₂ ++ z₃)[j - u.length]? = some a := by
                  have hL' : L[j]? = z₁[j - u.length]? := by
                    have hrw : L = (u ++ z₁) ++ (I₁.kind.applySecond u ++ z₂ ++ z₃) := by
                      simp [L, List.append_assoc]
                    rw [hrw, List.getElem?_append_left (by simp; omega),
                      List.getElem?_append_right (by omega)]
                  have hz' : (z₁ ++ z₂ ++ z₃)[j - u.length]? = z₁[j - u.length]? := by
                    rw [List.append_assoc, List.getElem?_append_left (by omega)]
                  rw [hz', ← hL', hLj]
                exact ih (j - u.length) (by omega) (by omega) hsub
              · by_cases hj_u1 : j < u.length + z₁.length + u.length
                · have : (I₁.kind.applySecond u)[j - (u.length + z₁.length)]? = some a := by
                    have hrw : L = ((u ++ z₁) ++ I₁.kind.applySecond u) ++ (z₂ ++ z₃) := by
                      simp [L, List.append_assoc]
                    rw [← hLj, hrw, List.getElem?_append_left (by simp [hu1_len]; omega),
                      List.getElem?_append_right (by simp; omega)]
                    simp [List.length_append]
                  exact hau ((applySecond_mem _ _ _).mp (List.mem_of_getElem? this))
                · have hsub : (z₁ ++ z₂ ++ z₃)[j - 2 * u.length]? = some a := by
                    have hL' : L[j]? = (z₂ ++ z₃)[j - (u.length + z₁.length + u.length)]? := by
                      have hrw : L = (u ++ z₁ ++ I₁.kind.applySecond u) ++ (z₂ ++ z₃) := by
                        simp [L, List.append_assoc]
                      rw [hrw, List.getElem?_append_right (by simp [hu1_len]; omega)]
                      simp only [List.length_append, hu1_len]; congr 1; omega
                    have hz' : (z₁ ++ z₂ ++ z₃)[j - 2 * u.length]? =
                        (z₂ ++ z₃)[j - (u.length + z₁.length + u.length)]? := by
                      rw [List.append_assoc, List.getElem?_append_right (by omega)]
                      congr 1; omega
                    rw [hz', ← hL', hLj]
                  exact ih (j - 2 * u.length) (by omega) (by omega) hsub
          · have hj' : j < z₁.length + z₂.length + z₃.length := by
              simp only [List.length_append] at hj; omega
            have hj12' : z₁.length + z₂.length ≤ j := by
              have : ¬ j < z₁.length + z₂.length := by simpa [List.length_append] using hj12
              omega
            have hRj : R[j + u.length]? = some a := by
              have hrw : R = ((z₁ ++ z₂ ++ u) ++ z₃) ++ I₂.kind.applySecond u := by
                simp [R, List.append_assoc]
              have h1 : (z₁ ++ z₂ ++ z₃)[j]? = z₃[j - (z₁ ++ z₂).length]? :=
                List.getElem?_append_right (by omega)
              have h2 : R[j + u.length]? = z₃[j - (z₁ ++ z₂).length]? := by
                rw [hrw, List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_right (by simp; omega)]
                congr 1; simp; omega
              rw [h2, ← h1]; exact hzj
            have hLj : L[j + u.length]? = some a := (hidx_eq (j + u.length)).mpr hRj
            by_cases hj_u1 : j + u.length < u.length + z₁.length + u.length
            · have : (I₁.kind.applySecond u)[j + u.length - (u.length + z₁.length)]? = some a := by
                have hrw : L = ((u ++ z₁) ++ I₁.kind.applySecond u) ++ (z₂ ++ z₃) := by
                  simp [L, List.append_assoc]
                rw [← hLj, hrw, List.getElem?_append_left (by simp [hu1_len]; omega),
                  List.getElem?_append_right (by simp; omega)]
                simp [List.length_append]
              exact hau ((applySecond_mem _ _ _).mp (List.mem_of_getElem? this))
            · have hsub : (z₁ ++ z₂ ++ z₃)[j - u.length]? = some a := by
                have hL' : L[j + u.length]? =
                    (z₂ ++ z₃)[j + u.length - (u.length + z₁.length + u.length)]? := by
                  have hrw : L = (u ++ z₁ ++ I₁.kind.applySecond u) ++ (z₂ ++ z₃) := by
                    simp [L, List.append_assoc]
                  rw [hrw, List.getElem?_append_right (by simp [hu1_len]; omega)]
                  simp only [List.length_append, hu1_len]; congr 1; omega
                have hz' : (z₁ ++ z₂ ++ z₃)[j - u.length]? =
                    (z₂ ++ z₃)[j + u.length - (u.length + z₁.length + u.length)]? := by
                  rw [List.append_assoc, List.getElem?_append_right (by omega)]
                  congr 1; omega
                rw [hz', ← hL', hLj]
              exact ih (j - u.length) (by omega) (by omega) hsub
      obtain ⟨j, hj, hzj⟩ := List.getElem_of_mem ha
      exact hno_mem j hj (by rw [List.getElem?_eq_getElem hj, hzj])
    exact ⟨fun h0 => hnot_fix (fix_of_map_eq hfz0 h0),
      fun h4 => hnot_fix (fix_of_map_eq hfz4 h4)⟩
  have hdow_mid : IsDOW (z₁ ++ z₂ ++ z₃) := by
    rw [isDOW_iff_forall_mem]
    intro a ha
    obtain ⟨h0, h4⟩ := hdisj a ha
    have hcw : w.count a = 2 := (isDOW_iff_forall_mem.mp hw) a
      (by rw [hw_eq]; simp only [List.mem_append] at ha ⊢; tauto)
    have hc0 : z₀.count a = 0 := List.count_eq_zero.mpr h0
    have hc4 : z₄.count a = 0 := List.count_eq_zero.mpr h4
    rw [hw_eq] at hcw
    simp only [List.count_append, hc0, hc4] at hcw
    simp only [List.count_append]
    omega
  exact ⟨z₀, z₁, z₂, z₃, z₄, hw_eq, hz0, hz1, hz2, hz3, hz4, hfz0, hfz4, hfmid, hdow_mid⟩

end

end Papers.arxiv_1811_11739
