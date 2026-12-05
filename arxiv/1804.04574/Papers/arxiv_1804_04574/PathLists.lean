module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gregory Berkolaiko, Nick Duffield, Mahmood Ettehad, and Kyriakos Manousakis,
"Graph Reconstruction from Path Correlation Data", arXiv:1804.04574v2,
https://arxiv.org/abs/1804.04574 (DOI 10.1088/1361-6420/aae798). Original paper copyright (c) 2018
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Vertex-List Arc Extraction and Weighted Path Lengths

This module provides directed arc extraction (`pathArcs`), weighted path lengths (`pathLength`),
and prefix/suffix vertex cuts (`prefixTo`, `suffixFrom`, `prefixLen`, `suffixLen`) along simple
vertex lists, together with strict monotonicity and injectivity of cumulative distances under
positive arc weights.

## Main declarations

- **Arc extraction and weighted path length**: `pathArcs`, `pathLength`, `pathLength_append_cons`,
  `pathLength_pos_of_length_ge_two`, `pathLength_reverse_flip`, `pathLength_reverse_eq`.
- **Prefix/suffix cuts and cumulative distances**: `prefixTo`, `suffixFrom`, `prefixLen`,
  `suffixLen`, `prefixLen_add_suffixLen`, `prefixLen_lt_of_before`, `suffixLen_lt_of_before`,
  `prefixLen_inj_of_nodup`, `suffixLen_inj_of_nodup`, `prefixLen_pos_and_lt_of_internal`.

## Source correspondence

- `section2.tex` (`arXiv:1804.04574v2`, Section 2.1): path lengths, prefix and suffix distances
  along simple routing paths.
- `section4.tex` (Section 4.3): path-reversal distance identities under symmetric weights.

## Formalization notes

None. See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1804_04574

section PathLists

variable {V W : Type*}

/-- Extract consecutive directed vertex pairs (arcs) from a list of vertices. -/
def pathArcs : List V → List (V × V)
  | [] => [] | [_] => [] | u :: v :: rest => (u, v) :: pathArcs (v :: rest)
lemma pathArcs_def (l : List V) : pathArcs l = match l with
    | [] => [] | [_] => [] | u :: v :: rest => (u, v) :: pathArcs (v :: rest) := by
  cases l with | nil => rfl | cons _ tl => cases tl <;> rfl
@[simp] theorem pathArcs_nil : pathArcs ([] : List V) = [] := rfl
@[simp] theorem pathArcs_singleton (u : V) : pathArcs [u] = [] := rfl
@[simp] theorem pathArcs_cons_cons (u v : V) (rest : List V) :
    pathArcs (u :: v :: rest) = (u, v) :: pathArcs (v :: rest) := rfl

/-- The number of arcs in a list of vertices is `l.length - 1`. -/
theorem length_pathArcs (l : List V) : (pathArcs l).length = l.length - 1 := by
  induction l with | nil => rfl | cons _ tl ih => cases tl with | nil => rfl | cons _ _ => simp [ih]
/-- Both endpoints of any arc in `pathArcs l` belong to `l`. -/
theorem mem_of_mem_pathArcs {l : List V} {e : V × V} (he : e ∈ pathArcs l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  induction l with | nil => simp at he | cons u tl ih => cases tl with
    | nil => simp at he | cons _ _ =>
      rw [pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | hr
      · exact ⟨by simp, by simp⟩
      · exact ⟨List.mem_cons_of_mem u (ih hr).1, List.mem_cons_of_mem u (ih hr).2⟩
/-- Splitting `pathArcs` at an intermediate vertex `x`. -/
theorem pathArcs_append_cons (p : List V) (x : V) (s : List V) :
    pathArcs (p ++ x :: s) = pathArcs (p ++ [x]) ++ pathArcs (x :: s) := by
  induction p with | nil => simp | cons a tl ih => cases tl with
    | nil => simp | cons b rest =>
      change pathArcs (a :: b :: (rest ++ x :: s)) =
        pathArcs (a :: b :: (rest ++ [x])) ++ pathArcs (x :: s)
      rw [pathArcs_cons_cons, pathArcs_cons_cons, List.cons_append]; exact congrArg ((a, b) :: ·) ih
/-- If `l₁` is a prefix of `l₂`, every arc of `l₁` is an arc of `l₂`. -/
theorem pathArcs_subset_of_prefix {l₁ l₂ : List V} (h : l₁ <+: l₂) :
    pathArcs l₁ ⊆ pathArcs l₂ := by
  obtain ⟨t, rfl⟩ := h; cases t with | nil => simp | cons _ _ => cases l₁ with
    | nil => simp | cons a l₁' =>
      have hsp := (List.dropLast_append_getLast (List.cons_ne_nil a l₁')).symm
      conv_lhs => rw [hsp]
      conv_rhs => rw [hsp, List.append_assoc, List.singleton_append, pathArcs_append_cons]
      exact List.subset_append_left _ _
/-- If `l₁` is a suffix of `l₂`, every arc of `l₁` is an arc of `l₂`. -/
theorem pathArcs_subset_of_suffix {l₁ l₂ : List V} (h : l₁ <:+ l₂) :
    pathArcs l₁ ⊆ pathArcs l₂ := by
  obtain ⟨i, rfl⟩ := h; cases i with | nil => simp | cons _ _ => cases l₁ with
    | nil => simp | cons _ _ => rw [pathArcs_append_cons]; exact List.subset_append_right _ _
/-- Arcs of `l.reverse` are the reversed arcs of `l`, in reverse order. -/
theorem pathArcs_reverse (l : List V) :
    pathArcs l.reverse = (pathArcs l).reverse.map Prod.swap := by
  induction l with | nil => rfl | cons a tl ih => cases tl with
    | nil => rfl | cons b rest =>
      have hrev : (b :: rest).reverse = rest.reverse ++ [b] := List.reverse_cons
      rw [List.reverse_cons, pathArcs_cons_cons]
      conv_lhs => rw [hrev, List.append_assoc, List.singleton_append, pathArcs_append_cons]
      rw [← hrev, ih]; simp
@[simp] theorem pathArcs_map (f : V → W) (l : List V) :
    pathArcs (l.map f) = (pathArcs l).map (fun e ↦ (f e.1, f e.2)) := by
  induction l with
  | nil => rfl
  | cons _ tl ih => cases tl with
    | nil => rfl | cons _ _ => simp only [List.map_cons, pathArcs_cons_cons] at ih ⊢; rw [ih]
/-- An ordered pair `(u, v)` appears in `pathArcs l` iff `l = p ++ u :: v :: s`. -/
theorem mem_pathArcs_iff_exists_append {l : List V} {u v : V} :
    (u, v) ∈ pathArcs l ↔ ∃ p s : List V, l = p ++ u :: v :: s := by
  refine ⟨fun he ↦ ?_, fun ⟨p, s, hp⟩ ↦ ?_⟩
  · induction l with | nil => simp at he | cons a tl ih => cases tl with
      | nil => simp at he | cons _ _ =>
        rw [pathArcs_cons_cons, List.mem_cons] at he; rcases he with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨[], _, rfl⟩
        · obtain ⟨p, s, hp⟩ := ih h; exact ⟨a :: p, s, by rw [hp]; rfl⟩
  · subst hp; rw [pathArcs_append_cons, pathArcs_cons_cons, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inl rfl)
/-- A vertex list satisfies `List.IsChain R` iff every arc in `pathArcs l` satisfies `R`. -/
theorem isChain_iff_forall_mem_pathArcs {R : V → V → Prop} {l : List V} :
    l.IsChain R ↔ ∀ e ∈ pathArcs l, R e.1 e.2 := by
  induction l with
  | nil => simp
  | cons _ tl ih => cases tl with
    | nil => simp
    | cons _ _ => rw [List.isChain_cons_cons, pathArcs_cons_cons, List.forall_mem_cons, ih]

/-- Weighted length of a vertex list under edge weight `w : V → V → ℝ`. -/
def pathLength (w : V → V → ℝ) (l : List V) : ℝ := ((pathArcs l).map fun e ↦ w e.1 e.2).sum
lemma pathLength_def (w : V → V → ℝ) (l : List V) :
    pathLength w l = ((pathArcs l).map fun e ↦ w e.1 e.2).sum := rfl
@[simp] theorem pathLength_nil (w : V → V → ℝ) : pathLength w [] = 0 := rfl
@[simp] theorem pathLength_singleton (w : V → V → ℝ) (u : V) : pathLength w [u] = 0 := rfl
@[simp] theorem pathLength_cons_cons (w : V → V → ℝ) (u v : V) (rest : List V) :
    pathLength w (u :: v :: rest) = w u v + pathLength w (v :: rest) := rfl
/-- Path length adds across concatenation at a shared junction vertex `x`. -/
theorem pathLength_append_cons (w : V → V → ℝ) (p : List V) (x : V) (s : List V) :
    pathLength w (p ++ x :: s) = pathLength w (p ++ [x]) + pathLength w (x :: s) := by
  rw [pathLength_def, pathArcs_append_cons, List.map_append, List.sum_append]; rfl
@[simp] theorem pathLength_map (w : W → W → ℝ) (f : V → W) (l : List V) :
    pathLength w (l.map f) = pathLength (fun u v ↦ w (f u) (f v)) l := by
  simp [pathLength_def, List.map_map, Function.comp_def]
/-- Path length is nonnegative when every traversed arc has nonnegative weight. -/
theorem pathLength_nonneg {w : V → V → ℝ} {l : List V}
    (hw : ∀ e ∈ pathArcs l, 0 ≤ w e.1 e.2) : 0 ≤ pathLength w l := by
  rw [pathLength_def]
  exact List.sum_nonneg fun r hr ↦ by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr; exact hw e he
/-- Path length is strictly positive when `2 ≤ l.length` and every arc has positive weight. -/
theorem pathLength_pos_of_length_ge_two {w : V → V → ℝ} {l : List V}
    (hlen : 2 ≤ l.length) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2) : 0 < pathLength w l := by
  rcases l with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · rw [pathLength_cons_cons]; have huv : 0 < w u v := hw (u, v) (by simp)
    have hrest : 0 ≤ pathLength w (v :: rest) :=
      pathLength_nonneg fun e he ↦ (hw e (by simp [he])).le
    linarith
/-- Reversing a vertex list flips the weight arguments along each arc. -/
theorem pathLength_reverse_flip (w : V → V → ℝ) (l : List V) :
    pathLength (fun u v ↦ w v u) l.reverse = pathLength w l := by
  rw [pathLength_def, pathArcs_reverse, List.map_map, List.map_reverse, List.sum_reverse,
    pathLength_def]; rfl
/-- Reversing a vertex list preserves `pathLength` when weights are symmetric on its arcs. -/
theorem pathLength_reverse_eq {w : V → V → ℝ} {l : List V}
    (hsym : ∀ e ∈ pathArcs l, w e.1 e.2 = w e.2 e.1) :
    pathLength w l.reverse = pathLength w l := by
  rw [← pathLength_reverse_flip w l, pathLength_def, pathLength_def]; congr 1
  refine List.map_congr_left fun e he ↦ ?_
  rw [pathArcs_reverse, List.mem_map] at he
  obtain ⟨e', he', rfl⟩ := he; rw [List.mem_reverse] at he'; exact (hsym e' he').symm

/-- Prefix of a list `l` up to and including the first occurrence of `x` (or `[]` if `x ∉ l`). -/
def prefixTo [DecidableEq V] : List V → V → List V
  | [], _ => [] | y :: ys, x => if y = x then [y] else y :: prefixTo ys x
lemma prefixTo_def [DecidableEq V] (l : List V) (x : V) : prefixTo l x = match l with
    | [] => [] | y :: ys => if y = x then [y] else y :: prefixTo ys x := by cases l <;> rfl
@[simp] theorem prefixTo_nil [DecidableEq V] (x : V) : prefixTo ([] : List V) x = [] := rfl
@[simp] theorem prefixTo_cons [DecidableEq V] (y : V) (ys : List V) (x : V) :
    prefixTo (y :: ys) x = if y = x then [y] else y :: prefixTo ys x := rfl

/-- Suffix of a list `l` starting at the first occurrence of `x` (or `[]` if `x ∉ l`). -/
def suffixFrom [DecidableEq V] : List V → V → List V
  | [], _ => [] | y :: ys, x => if y = x then y :: ys else suffixFrom ys x
lemma suffixFrom_def [DecidableEq V] (l : List V) (x : V) : suffixFrom l x = match l with
    | [] => [] | y :: ys => if y = x then y :: ys else suffixFrom ys x := by cases l <;> rfl
@[simp] theorem suffixFrom_nil [DecidableEq V] (x : V) : suffixFrom ([] : List V) x = [] := rfl
@[simp] theorem suffixFrom_cons [DecidableEq V] (y : V) (ys : List V) (x : V) :
    suffixFrom (y :: ys) x = if y = x then y :: ys else suffixFrom ys x := rfl

/-- When `x ∉ p`, `prefixTo (p ++ x :: s) x = p ++ [x]`. -/
theorem prefixTo_append_cons [DecidableEq V] {p s : List V} {x : V} (hx : x ∉ p) :
    prefixTo (p ++ x :: s) x = p ++ [x] := by
  induction p with
  | nil => simp
  | cons y _ ih =>
    have hyx : y ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    simp [hyx, ih fun h ↦ hx (List.mem_cons_of_mem y h)]
/-- When `x ∉ p`, `suffixFrom (p ++ x :: s) x = x :: s`. -/
theorem suffixFrom_append_cons [DecidableEq V] {p s : List V} {x : V} (hx : x ∉ p) :
    suffixFrom (p ++ x :: s) x = x :: s := by
  induction p with
  | nil => simp
  | cons y _ ih =>
    have hyx : y ≠ x := fun h ↦ hx (h ▸ List.mem_cons_self)
    simp [hyx, ih fun h ↦ hx (List.mem_cons_of_mem y h)]
/-- Taking the prefix of `l` up to its head yields `[l.head hne]`. -/
theorem prefixTo_head [DecidableEq V] {l : List V} (hne : l ≠ []) :
    prefixTo l (l.head hne) = [l.head hne] := by
  cases l with | nil => contradiction | cons _ _ => simp
/-- Taking the suffix of a nodup list from its last vertex yields `[l.getLast hne]`. -/
theorem suffixFrom_getLast [DecidableEq V] {l : List V} (hnd : l.Nodup) (hne : l ≠ []) :
    suffixFrom l (l.getLast hne) = [l.getLast hne] := by
  induction l with | nil => contradiction | cons y ys ih => cases ys with
    | nil => simp | cons z zs =>
      have hne' : y ≠ (z :: zs).getLast (by simp) :=
        fun h ↦ (List.nodup_cons.1 hnd).1 (h ▸ List.getLast_mem (by simp))
      rw [List.getLast_cons (by simp), suffixFrom_cons]
      split_ifs with h
      · exact (hne' h).elim
      · exact ih hnd.of_cons (by simp)
/-- `prefixTo l x` is always a prefix of `l`. -/
theorem prefixTo_isPrefix [DecidableEq V] (l : List V) (x : V) : prefixTo l x <+: l := by
  induction l with | nil => simp | cons y _ ih => by_cases h : y = x <;> simp [h, ih]
/-- `suffixFrom l x` is always a suffix of `l`. -/
theorem suffixFrom_isSuffix [DecidableEq V] (l : List V) (x : V) : suffixFrom l x <:+ l := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    by_cases h : y = x
    · simp [h]
    · simp only [suffixFrom_cons]; split_ifs; exact ih.trans (List.suffix_cons y ys)
/-- For `x ∈ l` on a nodup list, reversing `prefixTo l x` gives `suffixFrom l.reverse x`. -/
theorem prefixTo_reverse [DecidableEq V] {l : List V} (hnd : l.Nodup) {x : V} (hx : x ∈ l) :
    (prefixTo l x).reverse = suffixFrom l.reverse x := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx; rw [List.nodup_append] at hnd
  have hxp : x ∉ p := fun h ↦ hnd.2.2 x h x List.mem_cons_self rfl
  have hxs_rev : x ∉ s.reverse := by simpa using (List.nodup_cons.1 hnd.2.1).1
  rw [prefixTo_append_cons hxp, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append,
    suffixFrom_append_cons hxs_rev]
/-- For `x ∈ l` on a nodup list, reversing `suffixFrom l x` gives `prefixTo l.reverse x`. -/
theorem suffixFrom_reverse [DecidableEq V] {l : List V} (hnd : l.Nodup) {x : V} (hx : x ∈ l) :
    (suffixFrom l x).reverse = prefixTo l.reverse x := by
  have h := prefixTo_reverse (List.nodup_reverse.2 hnd) (List.mem_reverse.2 hx)
  rw [List.reverse_reverse] at h; exact (congrArg List.reverse h).symm.trans (by simp)
/-- Injectivity of `f` lets `prefixTo` commute with `List.map`. -/
theorem prefixTo_map [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (l : List V) (x : V) : prefixTo (l.map f) (f x) = (prefixTo l x).map f := by
  induction l with | nil => simp | cons y _ ih => by_cases h : y = x <;> simp [h, hf.ne, ih]
/-- Injectivity of `f` lets `suffixFrom` commute with `List.map`. -/
theorem suffixFrom_map [DecidableEq V] [DecidableEq W] {f : V → W} (hf : Function.Injective f)
    (l : List V) (x : V) : suffixFrom (l.map f) (f x) = (suffixFrom l x).map f := by
  induction l with | nil => simp | cons y _ ih => by_cases h : y = x <;> simp [h, hf.ne, ih]
/-- When `x ∈ l`, `x ∈ prefixTo l x`. -/
theorem mem_prefixTo_self [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) : x ∈ prefixTo l x := by
  obtain ⟨p, s, rfl⟩ := List.mem_iff_append.1 hx
  induction p with | nil => simp | cons y _ ih => by_cases hy : y = x <;> simp [hy, ih]
/-- When `x ∈ l`, `x ∈ suffixFrom l x`. -/
theorem mem_suffixFrom_self [DecidableEq V] {l : List V} {x : V} (hx : x ∈ l) :
    x ∈ suffixFrom l x := by
  obtain ⟨p, s, rfl⟩ := List.mem_iff_append.1 hx
  induction p with | nil => simp | cons y _ ih => by_cases hy : y = x <;> simp [hy, ih]

/-- Distance along `l` from its start to the first occurrence of `x`. -/
def prefixLen [DecidableEq V] (w : V → V → ℝ) (l : List V) (x : V) : ℝ :=
  pathLength w (prefixTo l x)
lemma prefixLen_def [DecidableEq V] (w : V → V → ℝ) (l : List V) (x : V) :
    prefixLen w l x = pathLength w (prefixTo l x) := rfl
/-- Distance along `l` from the first occurrence of `x` to its end. -/
def suffixLen [DecidableEq V] (w : V → V → ℝ) (l : List V) (x : V) : ℝ :=
  pathLength w (suffixFrom l x)
lemma suffixLen_def [DecidableEq V] (w : V → V → ℝ) (l : List V) (x : V) :
    suffixLen w l x = pathLength w (suffixFrom l x) := rfl
@[simp] theorem prefixLen_map [DecidableEq V] [DecidableEq W] (w : W → W → ℝ) {f : V → W}
    (hf : Function.Injective f) (l : List V) (x : V) :
    prefixLen w (l.map f) (f x) = prefixLen (fun u v ↦ w (f u) (f v)) l x := by
  simp [prefixLen_def, prefixTo_map hf]
@[simp] theorem suffixLen_map [DecidableEq V] [DecidableEq W] (w : W → W → ℝ) {f : V → W}
    (hf : Function.Injective f) (l : List V) (x : V) :
    suffixLen w (l.map f) (f x) = suffixLen (fun u v ↦ w (f u) (f v)) l x := by
  simp [suffixLen_def, suffixFrom_map hf]
/-- For a vertex `x` on a nodup list `l`, `prefixLen` and `suffixLen` sum to `pathLength w l`. -/
theorem prefixLen_add_suffixLen [DecidableEq V] (w : V → V → ℝ) {l : List V} (hnd : l.Nodup)
    {x : V} (hx : x ∈ l) : prefixLen w l x + suffixLen w l x = pathLength w l := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  have hxp : x ∉ p := fun h ↦ (List.nodup_append.1 hnd).2.2 x h x List.mem_cons_self rfl
  rw [prefixLen_def, suffixLen_def, prefixTo_append_cons hxp, suffixFrom_append_cons hxp]
  exact (pathLength_append_cons w p x s).symm
/-- Nonnegativity of `prefixLen` along a list whose arcs have nonnegative weights. -/
theorem prefixLen_nonneg [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hw : ∀ e ∈ pathArcs l, 0 ≤ w e.1 e.2) (x : V) : 0 ≤ prefixLen w l x :=
  pathLength_nonneg fun e he ↦ hw e (pathArcs_subset_of_prefix (prefixTo_isPrefix l x) he)
/-- Nonnegativity of `suffixLen` along a list whose arcs have nonnegative weights. -/
theorem suffixLen_nonneg [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hw : ∀ e ∈ pathArcs l, 0 ≤ w e.1 e.2) (x : V) : 0 ≤ suffixLen w l x :=
  pathLength_nonneg fun e he ↦ hw e (pathArcs_subset_of_suffix (suffixFrom_isSuffix l x) he)
/-- Strict monotonicity of `prefixLen`: if `x` strictly precedes `y` in a nodup positive-weight
list `l`, then `prefixLen w l x < prefixLen w l y`. -/
theorem prefixLen_lt_of_before [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2)
    {p m s : List V} {x y : V} (hl : l = p ++ x :: m ++ y :: s) :
    prefixLen w l x < prefixLen w l y := by
  subst hl
  have hxp : x ∉ p := fun h ↦ (List.nodup_append.1 (by
    simpa [List.append_assoc] using hnd : (p ++ x :: (m ++ y :: s)).Nodup)).2.2
    x h x List.mem_cons_self rfl
  have hypm : y ∉ p ++ x :: m := fun h ↦ (List.nodup_append.1 hnd).2.2 y h y List.mem_cons_self rfl
  have hlen : pathLength w ((p ++ x :: m) ++ [y]) =
      pathLength w (p ++ [x]) + pathLength w (x :: (m ++ [y])) := by
    rw [List.append_assoc, List.cons_append, pathLength_append_cons]
  rw [prefixLen_def, prefixLen_def, (by rw [List.append_assoc]; exact prefixTo_append_cons hxp :
    prefixTo (p ++ x :: m ++ y :: s) x = p ++ [x]), prefixTo_append_cons hypm, hlen]
  have hpos : 0 < pathLength w (x :: (m ++ [y])) := by
    refine pathLength_pos_of_length_ge_two (by simp) fun e he ↦ hw e ?_
    have harcs : pathArcs (p ++ x :: m ++ y :: s) =
        pathArcs (p ++ [x]) ++ (pathArcs (x :: (m ++ [y])) ++ pathArcs (y :: s)) := by
      rw [List.append_assoc, List.cons_append, pathArcs_append_cons]
      congr 1; rw [show x :: (m ++ y :: s) = (x :: m) ++ y :: s by simp, pathArcs_append_cons,
        List.cons_append]
    rw [harcs, List.mem_append, List.mem_append]; exact Or.inr (Or.inl he)
  linarith
/-- Strict anti-monotonicity of `suffixLen`: if `x` strictly precedes `y` in a nodup
positive-weight list `l`, then `suffixLen w l y < suffixLen w l x`. -/
theorem suffixLen_lt_of_before [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2)
    {p m s : List V} {x y : V} (hl : l = p ++ x :: m ++ y :: s) :
    suffixLen w l y < suffixLen w l x := by
  have hlt := prefixLen_lt_of_before hnd hw hl
  have hsumx := prefixLen_add_suffixLen w hnd (hl ▸ (by simp : x ∈ p ++ x :: m ++ y :: s))
  have hsumy := prefixLen_add_suffixLen w hnd (hl ▸ (by simp : y ∈ p ++ x :: m ++ y :: s))
  linarith
/-- On a positive-weight simple path, `prefixLen` is injective on vertices of `l`. -/
theorem prefixLen_inj_of_nodup [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) (heq : prefixLen w l x = prefixLen w l y) : x = y := by
  by_contra hne; obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  simp only [List.mem_append, List.mem_cons] at hy; rcases hy with hyp | rfl | hys
  · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hyp
    have := prefixLen_lt_of_before hnd hw (p := p₁) (m := p₂) (s := s) (x := y) (y := x)
      (by simp [List.append_assoc]); linarith
  · exact hne rfl
  · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hys
    have := prefixLen_lt_of_before hnd hw (p := p) (m := s₁) (s := s₂) (x := x) (y := y)
      (by simp [List.append_assoc]); linarith
/-- On a positive-weight simple path, `suffixLen` is injective on vertices of `l`. -/
theorem suffixLen_inj_of_nodup [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2)
    {x y : V} (hx : x ∈ l) (hy : y ∈ l) (heq : suffixLen w l x = suffixLen w l y) : x = y := by
  have hsumx := prefixLen_add_suffixLen w hnd hx; have hsumy := prefixLen_add_suffixLen w hnd hy
  exact prefixLen_inj_of_nodup hnd hw hx hy (by linarith)
@[simp] theorem prefixLen_head [DecidableEq V] (w : V → V → ℝ) {l : List V} (hne : l ≠ []) :
    prefixLen w l (l.head hne) = 0 := by rw [prefixLen_def, prefixTo_head hne, pathLength_singleton]
@[simp] theorem suffixLen_getLast [DecidableEq V] (w : V → V → ℝ) {l : List V} (hnd : l.Nodup)
    (hne : l ≠ []) : suffixLen w l (l.getLast hne) = 0 := by
  rw [suffixLen_def, suffixFrom_getLast hnd hne, pathLength_singleton]
/-- `prefixLen` at the last element of a nodup list equals `pathLength w l`. -/
theorem prefixLen_getLast [DecidableEq V] (w : V → V → ℝ) {l : List V} (hnd : l.Nodup)
    (hne : l ≠ []) : prefixLen w l (l.getLast hne) = pathLength w l := by
  have hsum := prefixLen_add_suffixLen w hnd (List.getLast_mem hne)
  rw [suffixLen_getLast w hnd hne, add_zero] at hsum; exact hsum
/-- `prefixLen w l x = 0` iff `x` is the head of `l`. -/
theorem prefixLen_eq_zero_iff [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2) {x : V} (hx : x ∈ l) :
    prefixLen w l x = 0 ↔ l.head? = some x := by
  rcases l with _ | ⟨b, tl⟩
  · simp at hx
  · refine ⟨fun h0 ↦ ?_, fun hh ↦ ?_⟩
    · have hxb := prefixLen_inj_of_nodup hnd hw hx List.mem_cons_self
        (h0.trans (prefixLen_head w (by simp) : prefixLen w (b :: tl) b = 0).symm)
      simp [hxb]
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh; exact prefixLen_head w (by simp)
/-- `prefixLen w l x = pathLength w l` iff `x` is the last vertex of `l`. -/
theorem prefixLen_eq_pathLength_iff [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2) {x : V} (hx : x ∈ l) :
    prefixLen w l x = pathLength w l ↔ l.getLast? = some x := by
  have hne : l ≠ [] := List.ne_nil_of_mem hx
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
  refine ⟨fun hlen ↦ (prefixLen_inj_of_nodup hnd hw hx (List.getLast_mem hne)
    (hlen.trans (prefixLen_getLast w hnd hne).symm)).symm, ?_⟩
  rintro rfl; exact prefixLen_getLast w hnd hne
/-- Any strictly internal vertex `x ∈ l` has `0 < prefixLen w l x < pathLength w l`. -/
theorem prefixLen_pos_and_lt_of_internal [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hw : ∀ e ∈ pathArcs l, 0 < w e.1 e.2) {x : V} (hx : x ∈ l)
    (hnot_head : l.head? ≠ some x) (hnot_last : l.getLast? ≠ some x) :
    0 < prefixLen w l x ∧ prefixLen w l x < pathLength w l := by
  have hpos := prefixLen_nonneg (fun e he ↦ (hw e he).le) x
  have hsuf := suffixLen_nonneg (fun e he ↦ (hw e he).le) x
  have hsum := prefixLen_add_suffixLen w hnd hx
  have hne0 : prefixLen w l x ≠ 0 := fun h0 ↦ hnot_head ((prefixLen_eq_zero_iff hnd hw hx).1 h0)
  have hnelen : prefixLen w l x ≠ pathLength w l :=
    fun hlen ↦ hnot_last ((prefixLen_eq_pathLength_iff hnd hw hx).1 hlen)
  exact ⟨lt_of_le_of_ne hpos (Ne.symm hne0), lt_of_le_of_ne (by linarith) hnelen⟩
/-- For `x ∈ l` on a nodup list, `prefixLen` with flipped weights along `l.reverse` equals
`suffixLen w l x`. -/
theorem prefixLen_reverse_flip [DecidableEq V] (w : V → V → ℝ) {l : List V} (hnd : l.Nodup)
    {x : V} (hx : x ∈ l) : prefixLen (fun u v ↦ w v u) l.reverse x = suffixLen w l x := by
  rw [prefixLen_def, suffixLen_def, ← suffixFrom_reverse hnd hx, pathLength_reverse_flip]
/-- For symmetric arc weights, `prefixLen` along `l.reverse` equals `suffixLen` along `l`. -/
theorem prefixLen_reverse_eq_suffixLen [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hsym : ∀ e ∈ pathArcs l, w e.1 e.2 = w e.2 e.1)
    {x : V} (hx : x ∈ l) : prefixLen w l.reverse x = suffixLen w l x := by
  rw [prefixLen_def, suffixLen_def, ← suffixFrom_reverse hnd hx]
  exact pathLength_reverse_eq fun e he ↦
    hsym e (pathArcs_subset_of_suffix (suffixFrom_isSuffix l x) he)
/-- For symmetric arc weights, `suffixLen` along `l.reverse` equals `prefixLen` along `l`. -/
theorem suffixLen_reverse_eq_prefixLen [DecidableEq V] {w : V → V → ℝ} {l : List V}
    (hnd : l.Nodup) (hsym : ∀ e ∈ pathArcs l, w e.1 e.2 = w e.2 e.1)
    {x : V} (hx : x ∈ l) : suffixLen w l.reverse x = prefixLen w l x := by
  have hsym_rev : ∀ e ∈ pathArcs l.reverse, w e.1 e.2 = w e.2 e.1 := by
    intro e he; rw [pathArcs_reverse, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he; rw [List.mem_reverse] at he'; exact (hsym e' he').symm
  simpa using (prefixLen_reverse_eq_suffixLen (List.nodup_reverse.2 hnd) hsym_rev
    (List.mem_reverse.2 hx)).symm

end PathLists

end Papers.arxiv_1804_04574
