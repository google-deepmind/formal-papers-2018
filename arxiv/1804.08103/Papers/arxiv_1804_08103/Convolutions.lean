module

public import PaperLib.NumberTheory.ArithmeticFunction.JordanTotient
public import PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution
public import Mathlib.Analysis.Matrix.Normed

/-!
# Non-Commutative Arithmetic Convolutions, Idempotent Multiplicativity, and CRT

This module formalizes arithmetic functions into a (generally non-commutative) associative algebra
or ring from `arXiv:1804.08103v1` (Sections 1, 2.1, 2.2, and 4): `IsWeaklyMultiplicative`,
`primePowProd`, lcm convolution (`Nat.lcmDivisorsAntidiagonal`, `lcmMul`, `lcmPow`, `lcmCount`),
the Lehmer–von Sterneck identity, $J_r = \varphi^{\square r}$, $\zeta^{\square s} = M_s$,
two-sided Dirichlet inverses over rings, unit conjugation, `normFun`, `detFun`, and `Nat.crtSol`.

## Main declarations

- `ArithmeticFunction.IsWeaklyMultiplicative`, `ArithmeticFunction.primePowProd`.
- `Nat.lcmDivisorsAntidiagonal`, `ArithmeticFunction.lcmMul`, `ArithmeticFunction.lcmPow`,
  `ArithmeticFunction.lcmCount`, `ArithmeticFunction.conjUnits`, `ArithmeticFunction.normFun`,
  `ArithmeticFunction.detFun`, `Nat.crtSol`.

## Source correspondence

- `arXiv:1804.08103v1`, Section 2.1: `IsWeaklyMultiplicative`, `isWeaklyMultiplicative_iff_pos`,
  `IsWeaklyMultiplicative.isIdempotentElem_one`, `IsWeaklyMultiplicative.commute_of_coprime`,
  `primePowProd`, `IsWeaklyMultiplicative.eq_primePowProd`,
  `isWeaklyMultiplicative_iff_eq_primePowProd`,
  `isMultiplicative_iff_commute_prime_pow_and_eq_primePowProd`, `Nat.lcmDivisorsAntidiagonal`,
  `lcmMul`, `lcmMul_assoc`, `IsWeaklyMultiplicative.commute_apply_of_prime_pow`,
  `dirichletInverse_mul_self_of_ring`, `isUnit_iff_isUnit_apply_one_of_ring`,
  `existsUnique_dirichlet_inv`, `conjUnits`, `IsWeaklyMultiplicative.mul_of_commute`, `normFun`,
  `IsWeaklyMultiplicative.normFun_mul_le_of_coprime`, `IsWeaklyMultiplicative.normFun`,
  `exists_isMultiplicative_not_isWeaklyMultiplicative_normFun`, `detFun`.
- `arXiv:1804.08103v1`, Sections 2.2 & 4: `zeta_mul_lcmMul_apply`, `zeta_mul_lcmPow_apply`,
  `jordanTotient_eq_lcmPow_totient`, `coe_jordanTotient_complex_eq_lcmPow_totient`, `lcmCount`,
  `lcmPow_zeta_eq_lcmCount`, `Int.exists_modEq_and_modEq_iff`, `Int.modEq_lcm_of_modEq_and_modEq`,
  `Int.exists_ne_modEq_solutions_modEq_lcm`, `Nat.crtSol`, `Nat.eq_crtSol_of_modEq`.

## Formalization Notes

- **Section 2.1 (`arXiv:1804.08103v1`)**: `primePowProd` at $1$ is $1$ whereas $f(1)$ need only be
  idempotent; over $M_2(\mathbb{C})$, prime-power factorization needs commuting prime powers,
  convolution commutativity needs weak multiplicativity, $f * g$ needs coprime commutativity, and
  algebra norms are submultiplicative without `NormMulClass`.
- **Section 2.2 (`arXiv:1804.08103v1`)**: Lemma 2.6 writes "incongruent" in place of "congruent"
  modulo $\mathrm{lcm}(n, m)$ (`Int.exists_ne_modEq_solutions_modEq_lcm`).
-/
public section
open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius ArithmeticFunction.sigma
  ArithmeticFunction.Unitary
namespace Papers.arxiv_1804_08103
namespace ArithmeticFunction
open _root_.ArithmeticFunction
private abbrev e01Mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
private abbrev e10Mat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
private theorem e01Mat_mul_e10Mat_ne : e01Mat * e10Mat ≠ e10Mat * e01Mat := fun h ↦ by
  have h00 := congr_fun (congr_fun h 0) 0; simp [e01Mat, e10Mat] at h00
/-! ### Weak (idempotent-level) multiplicativity on non-commutative algebras -/
section WeakMultiplicativity
section MulZeroClass
variable {A : Type*} [MulZeroClass A] {f : ArithmeticFunction A}
/-- Coprime multiplicativity `f (m * n) = f m * f n` without requiring `f 1 = 1`. -/
def IsWeaklyMultiplicative (f : ArithmeticFunction A) : Prop :=
  ∀ ⦃m n : ℕ⦄, m.Coprime n → f (m * n) = f m * f n
theorem isWeaklyMultiplicative_def (f : ArithmeticFunction A) :
    IsWeaklyMultiplicative f = ∀ ⦃m n : ℕ⦄, m.Coprime n → f (m * n) = f m * f n := by rfl
@[simp, grind =] theorem isWeaklyMultiplicative_iff :
    IsWeaklyMultiplicative f ↔ ∀ ⦃m n : ℕ⦄, m.Coprime n → f (m * n) = f m * f n := by rfl
/-- Weak multiplicativity on `ℕ` is equivalent to its restriction to positive coprime integers. -/
theorem isWeaklyMultiplicative_iff_pos : IsWeaklyMultiplicative f ↔
    ∀ ⦃m n : ℕ⦄, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n := by
  refine ⟨fun hf m n _ _ h ↦ hf h, fun hf m n h ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  exact hf (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) h
/-- The zero arithmetic function is weakly multiplicative. -/
theorem isWeaklyMultiplicative_zero : IsWeaklyMultiplicative (0 : ArithmeticFunction A) :=
  fun _ _ _ ↦ by simp
/-- If `f` is weakly multiplicative, then `f 1` is idempotent (`f 1 * f 1 = f 1`). -/
theorem IsWeaklyMultiplicative.isIdempotentElem_one (hf : IsWeaklyMultiplicative f) :
    IsIdempotentElem (f 1) :=
  isIdempotentElem_iff.mpr (by simpa using (hf (Nat.coprime_one_left 1)).symm)
/-- If `f` is weakly multiplicative, `f 1` acts as a left identity on every value `f n`. -/
theorem IsWeaklyMultiplicative.one_mul_apply (hf : IsWeaklyMultiplicative f) (n : ℕ) :
    f 1 * f n = f n := by simpa using (hf (Nat.coprime_one_left n)).symm
/-- If `f` is weakly multiplicative, `f 1` acts as a right identity on every value `f n`. -/
theorem IsWeaklyMultiplicative.mul_one_apply (hf : IsWeaklyMultiplicative f) (n : ℕ) :
    f n * f 1 = f n := by simpa using (hf (Nat.coprime_one_right n)).symm
/-- A weakly multiplicative function sends coprime integers `m, n` to commuting elements of `A`. -/
theorem IsWeaklyMultiplicative.commute_of_coprime (hf : IsWeaklyMultiplicative f) {m n : ℕ}
    (h : m.Coprime n) : Commute (f m) (f n) := by
  rw [Commute, SemiconjBy, ← hf h, mul_comm m n, hf h.symm]
end MulZeroClass
/-- `IsMultiplicative` is equivalent to `f 1 = 1` and `IsWeaklyMultiplicative`. -/
theorem isMultiplicative_iff_map_one_and_isWeaklyMultiplicative {A : Type*} [MonoidWithZero A]
    {f : ArithmeticFunction A} : f.IsMultiplicative ↔ f 1 = 1 ∧ IsWeaklyMultiplicative f :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ h ↦ h2 h⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 h⟩⟩
/-- Every multiplicative arithmetic function is weakly multiplicative. -/
theorem IsMultiplicative.isWeaklyMultiplicative {A : Type*} [MonoidWithZero A]
    {f : ArithmeticFunction A} (hf : f.IsMultiplicative) : IsWeaklyMultiplicative f :=
  fun _ _ h ↦ hf.map_mul_of_coprime h
/-- Pointwise multiplication preserves weak multiplicativity under coprime commutativity. -/
theorem IsWeaklyMultiplicative.pmul_of_commute {A : Type*} [SemigroupWithZero A]
    {f g : ArithmeticFunction A} (hf : IsWeaklyMultiplicative f) (hg : IsWeaklyMultiplicative g)
    (hcomm : ∀ ⦃m n : ℕ⦄, m.Coprime n → Commute (f m) (g n)) :
    IsWeaklyMultiplicative (f.pmul g) := fun m n h ↦ by
  rw [pmul_apply, pmul_apply, pmul_apply, hf h, hg h]
  exact (hcomm h.symm).mul_mul_mul_comm (f m) (g n)
end WeakMultiplicativity
/-! ### Standard-form prime-power product and non-commutative characterizations -/
section PrimePowProd
variable {A : Type*} [MonoidWithZero A]
/-- Ordered product $\prod_{p \mid n} f(p^{v_p(n)})$ along sorted prime divisors of $n$. -/
def primePowProd (f : ArithmeticFunction A) (n : ℕ) : A :=
  ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ f (p ^ n.factorization p)).prod
theorem primePowProd_def (f : ArithmeticFunction A) (n : ℕ) : primePowProd f n =
    ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ f (p ^ n.factorization p)).prod := by rfl
@[simp] theorem primePowProd_one (f : ArithmeticFunction A) : primePowProd f 1 = 1 := by
  simp [primePowProd_def]
@[simp] theorem primePowProd_prime_pow (f : ArithmeticFunction A) {p a : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) : primePowProd f (p ^ a) = f (p ^ a) := by
  rw [primePowProd_def, Nat.primeFactors_prime_pow ha hp, Finset.sort_singleton, List.map_singleton,
    List.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
private theorem coprime_pow_list_prod {p a : ℕ} (hp : p.Prime) {L : List ℕ}
    (hq : ∀ q ∈ L, q.Prime) (hne : ∀ q ∈ L, p ≠ q) (e : ℕ → ℕ) :
    (p ^ a).Coprime ((L.map fun q ↦ q ^ e q).prod) := by
  induction L with
  | nil => simp
  | cons q _ ih =>
    exact (((Nat.coprime_primes hp (hq q List.mem_cons_self)).mpr
      (hne q List.mem_cons_self)).pow a (e q)).mul_right
      (ih (fun r hr ↦ hq r (by simp [hr])) (fun r hr ↦ hne r (by simp [hr])))
private theorem map_list_prod_prime_pow_of_ne_nil {f : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) {L : List ℕ} (hne : L ≠ []) (hp : ∀ p ∈ L, p.Prime)
    (hd : L.Nodup) (e : ℕ → ℕ) :
    f ((L.map fun p ↦ p ^ e p).prod) = (L.map fun p ↦ f (p ^ e p)).prod := by
  induction L with
  | nil => contradiction
  | cons p ps ih =>
    rcases ps with _ | ⟨q, tail⟩; · simp
    obtain ⟨hp_not_mem, hd_ps⟩ := List.nodup_cons.mp hd
    have hcop := coprime_pow_list_prod (a := e p) (hp p List.mem_cons_self)
      (fun r hr ↦ hp r (by simp [hr])) (fun r hr hpr ↦ hp_not_mem (hpr ▸ hr)) e
    rw [List.map_cons, List.prod_cons, hf hcop,
      ih (List.cons_ne_nil q tail) (fun r hr ↦ hp r (by simp [hr])) hd_ps]
    simp only [List.map_cons, List.prod_cons]
private theorem sort_primeFactors_ne_nil {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.sort (· ≤ ·) ≠ [] := fun hnil ↦ by
  have hemp : n.primeFactors = ∅ := by ext p; rw [← Finset.mem_sort (r := (· ≤ ·)), hnil]; simp
  rcases Nat.primeFactors_eq_empty.mp hemp with rfl | rfl <;> omega
/-- For any weakly multiplicative function `f` and any `n ≥ 2`, `f n = f.primePowProd n`. -/
theorem IsWeaklyMultiplicative.eq_primePowProd {f : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) {n : ℕ} (hn : 2 ≤ n) : f n = primePowProd f n := by
  have hprod := map_list_prod_prime_pow_of_ne_nil hf (sort_primeFactors_ne_nil hn)
    (fun p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp))
    (n.primeFactors.sort_nodup (· ≤ ·)) n.factorization
  have hself : ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ p ^ n.factorization p).prod = n := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, n.primeFactors.sort_eq (· ≤ ·),
      ← Finset.prod_eq_multiset_prod, ← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self (by omega)
  rwa [hself] at hprod
/-- For any normalized multiplicative function `f` and `n > 0`, `f n = f.primePowProd n`. -/
theorem IsMultiplicative.eq_primePowProd {f : ArithmeticFunction A} (hf : f.IsMultiplicative)
    {n : ℕ} (hn : 0 < n) : f n = primePowProd f n := by
  rcases eq_or_ne n 1 with rfl | hn1; · rw [hf.map_one, primePowProd_one]
  exact (IsMultiplicative.isWeaklyMultiplicative hf).eq_primePowProd (by omega)
private theorem list_perm_map_prod_eq_of_commute {M : Type*} [Monoid M] {α : Type*} (g : α → M)
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (hc : l₁.Pairwise fun x y ↦ Commute (g x) (g y)) :
    (l₁.map g).prod = (l₂.map g).prod := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.prod_cons]; rw [ih (List.pairwise_cons.mp hc).2]
  | swap y _ _ =>
    simp only [List.map_cons, List.prod_cons]
    rw [← mul_assoc, ((List.pairwise_cons.mp hc).1 y List.mem_cons_self).eq, mul_assoc]
  | trans hp₁ _ ih₁ ih₂ =>
    exact (ih₁ hc).trans
      (ih₂ ((hp₁.pairwise_iff fun {a b} (h : Commute (g a) (g b)) ↦ h.symm).mp hc))
private theorem mul_one_list_prod_of_ne_nil {M : Type*} [Monoid M] {e : M} {L : List M}
    (hne : L ≠ []) (hr : ∀ x ∈ L, x * e = x) : L.prod * e = L.prod := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    rcases xs with _ | ⟨y, ys⟩; · simp [hr x List.mem_cons_self]
    rw [List.prod_cons, mul_assoc, ih (List.cons_ne_nil y ys) (fun z hz ↦ hr z (by simp [hz]))]
private theorem map_sort_primeFactors_mul_left (f : ArithmeticFunction A) {m n : ℕ} (hm : m ≠ 0)
    (hn : n ≠ 0) (hmn : m.Coprime n) :
    ((m.primeFactors.sort (· ≤ ·)).map fun p ↦ f (p ^ m.factorization p)) =
      (m.primeFactors.sort (· ≤ ·)).map fun p ↦ f (p ^ (m * n).factorization p) := by
  refine List.map_congr_left fun p hp ↦ ?_
  have hp_mem : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
  have hpn : ¬ p ∣ n := fun hdiv ↦ (Nat.prime_of_mem_primeFactors hp_mem).not_dvd_one
    (hmn.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp_mem) hdiv)
  simp [Nat.factorization_mul hm hn, Nat.factorization_eq_zero_of_not_dvd hpn]
private theorem primePowProd_mul_of_coprime (f : ArithmeticFunction A)
    (hcomm : ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → p ≠ q → ∀ a b : ℕ, 0 < a → 0 < b →
      Commute (f (p ^ a)) (f (q ^ b)))
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : m.Coprime n) :
    primePowProd f (m * n) = primePowProd f m * primePowProd f n := by
  set Sm := m.primeFactors.sort (· ≤ ·); set Sn := n.primeFactors.sort (· ≤ ·)
  set Smn := (m * n).primeFactors.sort (· ≤ ·)
  let g : ℕ → A := fun p ↦ f (p ^ (m * n).factorization p)
  have hLm := map_sort_primeFactors_mul_left f hm hn hmn
  have hLn : (Sn.map fun p ↦ f (p ^ n.factorization p)) = Sn.map g := by
    simpa only [mul_comm n m] using map_sort_primeFactors_mul_left f hn hm hmn.symm
  have hnodup : (Sm ++ Sn).Nodup := List.nodup_append.mpr ⟨m.primeFactors.sort_nodup _,
    n.primeFactors.sort_nodup _, fun p hpm q hqn hpq ↦ by
      subst hpq; exact Finset.disjoint_left.mp hmn.disjoint_primeFactors
        ((Finset.mem_sort (· ≤ ·)).mp hpm) ((Finset.mem_sort (· ≤ ·)).mp hqn)⟩
  have hperm : Smn.Perm (Sm ++ Sn) :=
    (List.perm_ext_iff_of_nodup ((m * n).primeFactors.sort_nodup _) hnodup).mpr fun p ↦ by
      rw [List.mem_append, Finset.mem_sort, Finset.mem_sort, Finset.mem_sort,
        hmn.primeFactors_mul, Finset.mem_union]
  have hpw : Smn.Pairwise fun p q ↦ Commute (g p) (g q) := by
    refine List.Pairwise.imp_of_mem ?_ ((m * n).primeFactors.sort_nodup (· ≤ ·))
    intro p q hp hq hpq
    have hp_mem : p ∈ (m * n).primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hq_mem : q ∈ (m * n).primeFactors := (Finset.mem_sort (· ≤ ·)).mp hq
    exact hcomm (Nat.prime_of_mem_primeFactors hp_mem) (Nat.prime_of_mem_primeFactors hq_mem) hpq
      _ _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((m * n).support_factorization ▸ hp_mem)))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ((m * n).support_factorization ▸ hq_mem)))
  rw [primePowProd_def, primePowProd_def, primePowProd_def, hLm, hLn, ← List.prod_append,
    ← List.map_append]; exact list_perm_map_prod_eq_of_commute g hperm hpw
/-- Sharp characterization of weak multiplicativity over any monoid with zero. -/
theorem isWeaklyMultiplicative_iff_eq_primePowProd {f : ArithmeticFunction A} :
    IsWeaklyMultiplicative f ↔ IsIdempotentElem (f 1) ∧
      (∀ ⦃p : ℕ⦄, p.Prime → ∀ a : ℕ, 0 < a →
        f 1 * f (p ^ a) = f (p ^ a) ∧ f (p ^ a) * f 1 = f (p ^ a)) ∧
      (∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → p ≠ q → ∀ a b : ℕ, 0 < a → 0 < b →
        Commute (f (p ^ a)) (f (q ^ b))) ∧ ∀ n : ℕ, 2 ≤ n → f n = primePowProd f n := by
  refine ⟨fun hf ↦ ⟨hf.isIdempotentElem_one,
    fun _ _ _ _ ↦ ⟨hf.one_mul_apply _, hf.mul_one_apply _⟩, fun p q hp hq hpq a b _ _ ↦
      hf.commute_of_coprime (((Nat.coprime_primes hp hq).mpr hpq).pow a b),
    fun _ hn ↦ hf.eq_primePowProd hn⟩, fun ⟨hidem, hone, hcomm, hprod⟩ ↦ ?_⟩
  rw [isWeaklyMultiplicative_iff_pos]; intro m n hm hn hmn; rcases eq_or_ne m 1 with rfl | hm1
  · rcases eq_or_ne n 1 with rfl | hn1; · simpa using hidem.eq.symm
    have hn2 : 2 ≤ n := (by omega); rw [one_mul, hprod n hn2, primePowProd_def]
    obtain ⟨p, ps, hLn⟩ := List.exists_cons_of_ne_nil (sort_primeFactors_ne_nil hn2)
    have hp_mem : p ∈ n.primeFactors := by
      rw [← Finset.mem_sort (r := (· ≤ ·)), hLn]; exact List.mem_cons_self
    rw [hLn, List.map_cons, List.prod_cons, ← mul_assoc,
      (hone (Nat.prime_of_mem_primeFactors hp_mem) _
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (n.support_factorization ▸ hp_mem)))).1]
  · have hm2 : 2 ≤ m := (by omega); rcases eq_or_ne n 1 with rfl | hn1
    · rw [mul_one, hprod m hm2, primePowProd_def]
      have hne : ((m.primeFactors.sort (· ≤ ·)).map fun p ↦ f (p ^ m.factorization p)) ≠ [] := by
        simp [sort_primeFactors_ne_nil hm2]
      refine (mul_one_list_prod_of_ne_nil hne fun x hx ↦ ?_).symm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp_mem : p ∈ m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
      exact (hone (Nat.prime_of_mem_primeFactors hp_mem) _
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (m.support_factorization ▸ hp_mem)))).2
    · rw [hprod (m * n) (by nlinarith), hprod m hm2, hprod n (by omega)]
      exact primePowProd_mul_of_coprime f hcomm hm.ne' hn.ne' hmn
/-- Sharp characterization of `f.IsMultiplicative` over any monoid with zero. -/
theorem isMultiplicative_iff_commute_prime_pow_and_eq_primePowProd {f : ArithmeticFunction A} :
    f.IsMultiplicative ↔ (∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → p ≠ q → ∀ a b : ℕ, 0 < a → 0 < b →
      Commute (f (p ^ a)) (f (q ^ b))) ∧ ∀ n : ℕ, 0 < n → f n = primePowProd f n := by
  refine ⟨fun hf ↦ ⟨fun p q hp hq hpq a b _ _ ↦
      (IsWeaklyMultiplicative.commute_of_coprime (IsMultiplicative.isWeaklyMultiplicative hf)
        (((Nat.coprime_primes hp hq).mpr hpq).pow a b)),
      fun _ hn ↦ IsMultiplicative.eq_primePowProd hf hn⟩, fun ⟨hcomm, hprod⟩ ↦ ?_⟩
  have hf1 : f 1 = 1 := by rw [hprod 1 zero_lt_one, primePowProd_one]
  exact isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨hf1, isWeaklyMultiplicative_iff_eq_primePowProd.mpr ⟨by rw [hf1]; exact .one,
      fun _ _ _ _ ↦ by simp [hf1], hcomm, fun n hn ↦ hprod n (by omega)⟩⟩
end PrimePowProd
section PrimePowCounterexamples
/-- On `ℂ`, `0` is weakly multiplicative yet `(0 : ArithmeticFunction ℂ) 1 ≠ primePowProd 0 1`. -/
theorem zero_isWeaklyMultiplicative_and_apply_one_ne_primePowProd :
    IsWeaklyMultiplicative (0 : ArithmeticFunction ℂ) ∧
      (0 : ArithmeticFunction ℂ) 1 ≠ primePowProd (0 : ArithmeticFunction ℂ) 1 := by simp
/-- Setting `f 0 = f 1 = 0`, `f n = 1` (`n ≥ 2`) on `ℂ` satisfies `primePowProd` on `n ≥ 2`. -/
theorem exists_eq_primePowProd_of_two_le_not_isWeaklyMultiplicative :
    ∃ f : ArithmeticFunction ℂ, (∀ n : ℕ, 2 ≤ n → f n = primePowProd f n) ∧
      f (1 * 2) ≠ f 1 * f 2 ∧ ¬ IsWeaklyMultiplicative f := by
  let f : ArithmeticFunction ℂ := ⟨fun n ↦ if 2 ≤ n then 1 else 0, by simp⟩
  refine ⟨f, fun n hn ↦ ?_, by simp [f], fun hf ↦ ?_⟩
  · have hmap : ((n.primeFactors.sort (· ≤ ·)).map fun p ↦ f (p ^ n.factorization p)) =
        List.replicate (n.primeFactors.sort (· ≤ ·)).length 1 := by
      refine List.eq_replicate_iff.mpr ⟨List.length_map _, fun x hx ↦ ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp_mem : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
      have hge : 2 ≤ p ^ n.factorization p := le_trans (Nat.prime_of_mem_primeFactors hp_mem).two_le
        (Nat.le_self_pow (Finsupp.mem_support_iff.mp (n.support_factorization ▸ hp_mem)) p)
      simp [f, hge]
    rw [primePowProd_def, hmap, List.prod_replicate, one_pow]; simp [f, hn]
  · have h := hf (Nat.coprime_one_left 2); simp [f] at h
private theorem sort_pair_two_three : ({2, 3} : Finset ℕ).sort (· ≤ ·) = [2, 3] := by
  set L := ({2, 3} : Finset ℕ).sort (· ≤ ·)
  have hlen : L.length = 2 := by rw [Finset.length_sort]; decide
  have hpw : L.Pairwise (· ≤ ·) := ({2, 3} : Finset ℕ).pairwise_sort (· ≤ ·)
  have h2 : 2 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp)
  have h3 : 3 ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (by simp)
  rcases L with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · cases hlen
  · cases hlen
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2 h3
    have hab := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    obtain ⟨rfl, rfl⟩ : a = 2 ∧ b = 3 := (by omega); rfl
  · simp at hlen
/-- Non-commuting prime powers in `M₂(ℂ)` satisfy `primePowProd` for `n > 0` yet fail at `6`. -/
theorem exists_eq_primePowProd_of_pos_not_isWeaklyMultiplicative_matrix :
    ∃ f : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ), f 1 = 1 ∧
      (∀ n : ℕ, 0 < n → f n = primePowProd f n) ∧
        f (3 * 2) ≠ f 3 * f 2 ∧ ¬ IsWeaklyMultiplicative f := by
  let base : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun p ↦ if p = 2 then e01Mat else if p = 3 then e10Mat else 1
  let f : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun n ↦ if n = 0 then 0 else ((n.primeFactors.sort (· ≤ ·)).map base).prod, rfl⟩
  have hf_ppow : ∀ {p a : ℕ}, p.Prime → a ≠ 0 → f (p ^ a) = base p := fun {p a} hp ha ↦ by
    change (if p ^ a = 0 then 0 else (((p ^ a).primeFactors.sort (· ≤ ·)).map base).prod) = base p
    rw [ite_eq_right (pow_ne_zero a hp.ne_zero), Nat.primeFactors_prime_pow ha hp,
      Finset.sort_singleton, List.map_singleton, List.prod_singleton]
  have hneq : f (3 * 2) ≠ f 3 * f 2 := by
    have h6_pf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.Coprime.primeFactors_mul (by decide),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]; rfl
    have hf2 : f 2 = e01Mat := by simpa [base] using hf_ppow Nat.prime_two one_ne_zero
    have hf3 : f 3 = e10Mat := by simpa [base] using hf_ppow Nat.prime_three one_ne_zero
    have hf6 : f (3 * 2) = e01Mat * e10Mat := by
      change (if (6 : ℕ) = 0 then 0 else (((6 : ℕ).primeFactors.sort (· ≤ ·)).map base).prod) = _
      rw [ite_eq_right (by decide), h6_pf, sort_pair_two_three]; simp [base]
    rw [hf6, hf3, hf2]; exact e01Mat_mul_e10Mat_ne
  refine ⟨f, by simp [f], fun n hn ↦ ?_, hneq, fun hf_mult ↦ hneq (hf_mult (by decide))⟩
  rw [primePowProd_def]
  change (if n = 0 then 0 else ((n.primeFactors.sort (· ≤ ·)).map base).prod) = _
  rw [ite_eq_right hn.ne']; refine congr_arg List.prod (List.map_congr_left fun p hp ↦ ?_)
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
  exact (hf_ppow (Nat.prime_of_mem_primeFactors hp_mem)
    (Finsupp.mem_support_iff.mp (n.support_factorization ▸ hp_mem))).symm
end PrimePowCounterexamples
end ArithmeticFunction
/-! ### Least-common-multiple divisor antidiagonal -/
namespace Nat
open _root_.Nat
/-- Finite set of divisor pairs `(k, l)` of `n` satisfying `k.lcm l = n` (empty at `n = 0`). -/
def lcmDivisorsAntidiagonal (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun p ↦ p.1.lcm p.2 = n
theorem lcmDivisorsAntidiagonal_def (n : ℕ) :
    lcmDivisorsAntidiagonal n = (n.divisors ×ˢ n.divisors).filter fun p ↦ p.1.lcm p.2 = n := by rfl
@[simp, grind =] theorem mem_lcmDivisorsAntidiagonal {n : ℕ} {p : ℕ × ℕ} :
    p ∈ lcmDivisorsAntidiagonal n ↔ p.1.lcm p.2 = n ∧ n ≠ 0 := by
  rw [lcmDivisorsAntidiagonal_def, mem_filter, mem_product, mem_divisors, mem_divisors]
  exact ⟨fun ⟨⟨⟨_, hn⟩, _⟩, hlcm⟩ ↦ ⟨hlcm, hn⟩, fun ⟨hlcm, hn⟩ ↦
    ⟨⟨⟨hlcm ▸ Nat.dvd_lcm_left p.1 p.2, hn⟩, ⟨hlcm ▸ Nat.dvd_lcm_right p.1 p.2, hn⟩⟩, hlcm⟩⟩
@[simp] theorem lcmDivisorsAntidiagonal_zero : lcmDivisorsAntidiagonal 0 = ∅ := by ext; simp
@[simp] theorem lcmDivisorsAntidiagonal_one : lcmDivisorsAntidiagonal 1 = {(1, 1)} := by
  ext ⟨a, b⟩; simp [Nat.lcm_eq_one_iff]
/-- `Nat.lcmDivisorsAntidiagonal` is invariant under coordinate swapping. -/
theorem swap_mem_lcmDivisorsAntidiagonal {n : ℕ} {p : ℕ × ℕ} :
    p.swap ∈ lcmDivisorsAntidiagonal n ↔ p ∈ lcmDivisorsAntidiagonal n := by simp [Nat.lcm_comm]
end Nat
/-! ### Least-common-multiple convolution, Lehmer identity, Jordan totients, and $M_s(n)$ -/
namespace ArithmeticFunction
open _root_.ArithmeticFunction
/-- Least-common-multiple convolution $f \mathbin{\square} g$ over any semiring $A$. -/
def lcmMul {A : Type*} [Semiring A] (f g : ArithmeticFunction A) : ArithmeticFunction A :=
  ⟨fun n ↦ ∑ x ∈ Nat.lcmDivisorsAntidiagonal n, f x.1 * g x.2, by simp⟩
/-- Scoped infix notation `f □ g` for `ArithmeticFunction.lcmMul f g`. -/
scoped[Papers.arxiv_1804_08103.ArithmeticFunction.Lcm] infixl:70 " □ " =>
  Papers.arxiv_1804_08103.ArithmeticFunction.lcmMul
open scoped Papers.arxiv_1804_08103.ArithmeticFunction.Lcm
theorem lcmMul_def {A : Type*} [Semiring A] (f g : ArithmeticFunction A) :
    f □ g = ⟨fun n ↦ ∑ x ∈ Nat.lcmDivisorsAntidiagonal n, f x.1 * g x.2, by simp⟩ := by rfl
@[simp, grind =] theorem lcmMul_apply {A : Type*} [Semiring A] {f g : ArithmeticFunction A}
    {n : ℕ} : (f □ g) n = ∑ x ∈ Nat.lcmDivisorsAntidiagonal n, f x.1 * g x.2 := by rfl
section LcmMulSemiring
variable {A : Type*} [Semiring A]
@[simp] theorem lcmMul_zero (f : ArithmeticFunction A) : f □ 0 = 0 := by ext; simp
@[simp] theorem zero_lcmMul (f : ArithmeticFunction A) : 0 □ f = 0 := by ext; simp
/-- Left distributivity of lcm convolution over addition. -/
theorem lcmMul_add (f g h : ArithmeticFunction A) : f □ (g + h) = f □ g + f □ h := by
  ext; simp [mul_add, sum_add_distrib]
/-- Right distributivity of lcm convolution over addition. -/
theorem add_lcmMul (f g h : ArithmeticFunction A) : (f + g) □ h = f □ h + g □ h := by
  ext; simp [add_mul, sum_add_distrib]
@[simp] theorem one_lcmMul (f : ArithmeticFunction A) : 1 □ f = f := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [lcmMul_apply]; refine (Finset.sum_eq_single (1, n) ?_ ?_).trans (by simp)
  · rintro ⟨a, b⟩ hab hne; rw [Nat.mem_lcmDivisorsAntidiagonal] at hab
    simp [show a ≠ 1 from fun ha ↦ hne (Prod.ext ha (by simpa [ha] using hab.1))]
  · exact fun hnot ↦ (hnot (Nat.mem_lcmDivisorsAntidiagonal.mpr ⟨Nat.lcm_one_left n, hn⟩)).elim
@[simp] theorem lcmMul_one (f : ArithmeticFunction A) : f □ 1 = f := by
  ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [lcmMul_apply]; refine (Finset.sum_eq_single (n, 1) ?_ ?_).trans (by simp)
  · rintro ⟨a, b⟩ hab hne; rw [Nat.mem_lcmDivisorsAntidiagonal] at hab
    simp [show b ≠ 1 from fun hb ↦ hne (Prod.ext (by simpa [hb] using hab.1) hb)]
  · exact fun hnot ↦ (hnot (Nat.mem_lcmDivisorsAntidiagonal.mpr ⟨Nat.lcm_one_right n, hn⟩)).elim
/-- Associativity of lcm convolution over any semiring `A`. -/
theorem lcmMul_assoc (f g h : ArithmeticFunction A) : (f □ g) □ h = f □ (g □ h) := by
  ext n; simp only [lcmMul_apply, sum_mul, mul_sum, sum_sigma']
  refine Finset.sum_nbij' (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ ↦ ⟨(a, b.lcm c), (b, c)⟩)
    (fun ⟨⟨a, _⟩, ⟨b, c⟩⟩ ↦ ⟨(a.lcm b, c), (a, b)⟩) ?_ ?_ ?_ ?_
    (fun ⟨⟨_, c⟩, ⟨a, b⟩⟩ _ ↦ mul_assoc (f a) (g b) (h c))
  · rintro ⟨⟨x, c⟩, ⟨a, b⟩⟩ hx
    rw [mem_sigma, Nat.mem_lcmDivisorsAntidiagonal, Nat.mem_lcmDivisorsAntidiagonal] at hx ⊢
    obtain ⟨⟨hxc, hn0⟩, ⟨hab, _⟩⟩ := hx; dsimp only at hxc hab ⊢; subst hab
    exact ⟨⟨by rw [← Nat.lcm_assoc, hxc], hn0⟩, ⟨rfl, fun h0 ↦ hn0 (by
      rw [Nat.lcm_assoc, h0, Nat.lcm_zero_right] at hxc; exact hxc.symm)⟩⟩
  · rintro ⟨⟨a, y⟩, ⟨b, c⟩⟩ hy
    rw [mem_sigma, Nat.mem_lcmDivisorsAntidiagonal, Nat.mem_lcmDivisorsAntidiagonal] at hy ⊢
    obtain ⟨⟨hay, hn0⟩, ⟨hbc, _⟩⟩ := hy; dsimp only at hay hbc ⊢; subst hbc
    exact ⟨⟨by rw [Nat.lcm_assoc, hay], hn0⟩, ⟨rfl, fun h0 ↦ hn0 (by
      rw [← Nat.lcm_assoc, h0, Nat.lcm_zero_left] at hay; exact hay.symm)⟩⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hx
    obtain ⟨hab_eq, _⟩ := Nat.mem_lcmDivisorsAntidiagonal.mp (mem_sigma.mp hx).2
    dsimp only at hab_eq ⊢; subst hab_eq; rfl
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hy
    obtain ⟨hbc_eq, _⟩ := Nat.mem_lcmDivisorsAntidiagonal.mp (mem_sigma.mp hy).2
    dsimp only at hbc_eq ⊢; subst hbc_eq; rfl
@[simp] theorem smul_lcmMul {S : Type*} [Monoid S] [DistribMulAction S A] [IsScalarTower S A A]
    (c : S) (f g : ArithmeticFunction A) : (c • f) □ g = c • (f □ g) := by
  ext; simp [smul_sum, smul_mul_assoc]
@[simp] theorem lcmMul_smul {S : Type*} [Monoid S] [DistribMulAction S A] [SMulCommClass S A A]
    (c : S) (f g : ArithmeticFunction A) : f □ (c • g) = c • (f □ g) := by
  ext; simp [smul_sum, mul_smul_comm]
@[simp, norm_cast] theorem natCoe_lcmMul (f g : ArithmeticFunction ℕ) :
    ((f □ g : ArithmeticFunction ℕ) : ArithmeticFunction A) =
      (f : ArithmeticFunction A) □ (g : ArithmeticFunction A) := by ext; simp
/-- Iterated lcm convolution power $f^{\square r}$ (`0 ↦ 1`, `r + 1 ↦ f □ lcmPow f r`). -/
def lcmPow (f : ArithmeticFunction A) : ℕ → ArithmeticFunction A | 0 => 1 | r + 1 => f □ lcmPow f r
@[simp] theorem lcmPow_zero (f : ArithmeticFunction A) : lcmPow f 0 = 1 := by rfl
@[simp] theorem lcmPow_succ (f : ArithmeticFunction A) (r : ℕ) :
    lcmPow f (r + 1) = f □ lcmPow f r := by rfl
/-- The first iterated lcm power `lcmPow f 1` equals `f`. -/
theorem lcmPow_one (f : ArithmeticFunction A) : lcmPow f 1 = f := lcmMul_one f
@[simp, norm_cast] theorem natCoe_lcmPow (f : ArithmeticFunction ℕ) (r : ℕ) :
    ((lcmPow f r : ArithmeticFunction ℕ) : ArithmeticFunction A) =
      lcmPow (f : ArithmeticFunction A) r := by
  induction r with | zero => simp | succ _ ih => rw [lcmPow_succ, lcmPow_succ, natCoe_lcmMul, ih]
/-- Lehmer–von Sterneck identity: `(ζ * (f □ g)) n = (ζ * f) n * (ζ * g) n` over any semiring. -/
theorem zeta_mul_lcmMul_apply (f g : ArithmeticFunction A) (n : ℕ) :
    ((ζ : ArithmeticFunction A) * (f □ g)) n =
      ((ζ : ArithmeticFunction A) * f) n * ((ζ : ArithmeticFunction A) * g) n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [coe_zeta_mul_apply, coe_zeta_mul_apply, coe_zeta_mul_apply, sum_mul_sum, ← sum_product',
    ← Finset.sum_fiberwise_of_maps_to (s := n.divisors ×ˢ n.divisors) (t := n.divisors)
      (g := fun p ↦ p.1.lcm p.2) (f := fun p ↦ f p.1 * g p.2) (fun p hp ↦ by
        rw [mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
        exact Nat.mem_divisors.mpr ⟨Nat.lcm_dvd hp.1.1 hp.2.1, hn⟩)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  rw [lcmMul_apply]; refine Finset.sum_congr (Finset.ext fun ⟨a, b⟩ ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_product, Nat.mem_divisors, Nat.mem_lcmDivisorsAntidiagonal]
  exact ⟨fun ⟨hlcm, _⟩ ↦ ⟨⟨⟨(hlcm ▸ Nat.dvd_lcm_left a b).trans hdn, hn⟩,
    ⟨(hlcm ▸ Nat.dvd_lcm_right a b).trans hdn, hn⟩⟩, hlcm⟩,
    fun ⟨_, hlcm⟩ ↦ ⟨hlcm, (Nat.pos_of_mem_divisors hd).ne'⟩⟩
/-- Iterated Lehmer–von Sterneck identity: for `0 < n`, `(ζ * lcmPow f r) n = ((ζ * f) n) ^ r`. -/
theorem zeta_mul_lcmPow_apply (f : ArithmeticFunction A) (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ((ζ : ArithmeticFunction A) * lcmPow f r) n = ((ζ : ArithmeticFunction A) * f) n ^ r := by
  induction r with
  | zero => rw [lcmPow_zero, mul_one, pow_zero, natCoe_apply, zeta_apply_ne hn.ne', Nat.cast_one]
  | succ _ ih => rw [lcmPow_succ, zeta_mul_lcmMul_apply, ih, pow_succ']
end LcmMulSemiring
/-- Over a commutative semiring `R`, lcm convolution is commutative. -/
theorem lcmMul_comm {R : Type*} [CommSemiring R] (f g : ArithmeticFunction R) : f □ g = g □ f := by
  ext n; have hswap : (Nat.lcmDivisorsAntidiagonal n).map (Equiv.prodComm _ _).toEmbedding =
      Nat.lcmDivisorsAntidiagonal n := by ext ⟨a, b⟩; simp [Nat.lcm_comm]
  rw [lcmMul_apply, ← hswap, sum_map]; simp [mul_comm]
/-- Jordan's totient is the $r$-fold lcm power of Euler's totient ($J_r = \varphi^{\square r}$). -/
theorem jordanTotient_eq_lcmPow_totient (r : ℕ) : jordanTotient r = lcmPow totient r := by
  let rhs : ArithmeticFunction ℕ := lcmPow totient r
  have hzeta : (ζ : ArithmeticFunction ℤ) * (jordanTotient r : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) * (rhs : ArithmeticFunction ℤ) := by
    ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [← natCoe_mul, zeta_mul_comm, jordanTotient_mul_zeta, natCoe_apply, pow_apply,
      ite_eq_right (fun h ↦ hn h.2), Nat.cast_pow,
      show (rhs : ArithmeticFunction ℤ) = lcmPow (totient : ArithmeticFunction ℤ) r from
        natCoe_lcmPow totient r, zeta_mul_lcmPow_apply _ r (Nat.pos_of_ne_zero hn), ← natCoe_mul,
      zeta_mul_comm, totient_mul_zeta, natCoe_apply, id_apply]
  have hint : (jordanTotient r : ArithmeticFunction ℤ) = (rhs : ArithmeticFunction ℤ) := by
    rw [← one_mul (jordanTotient r : ArithmeticFunction ℤ), ← moebius_mul_coe_zeta, mul_assoc,
      hzeta, ← mul_assoc, moebius_mul_coe_zeta, one_mul]
  ext n; exact Nat.cast_inj.mp
    (by simpa only [natCoe_apply] using congr_fun (congr_arg DFunLike.coe hint) n)
/-- Complex-valued specialization of `jordanTotient_eq_lcmPow_totient`. -/
theorem coe_jordanTotient_complex_eq_lcmPow_totient (r : ℕ) :
    ((jordanTotient r : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) =
      lcmPow (totient : ArithmeticFunction ℂ) r := by
  rw [jordanTotient_eq_lcmPow_totient, natCoe_lcmPow]
/-- The $s$-tuple lcm-count function $M_s(n) = \prod_{p \mid n} ((v_p(n) + 1)^s - v_p(n)^s)$. -/
def lcmCount (s : ℕ) : ArithmeticFunction ℕ := ⟨fun n ↦ if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, ((n.factorization p + 1) ^ s - n.factorization p ^ s), rfl⟩
theorem lcmCount_def (s : ℕ) : lcmCount s = ⟨fun n ↦ if n = 0 then 0 else
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1) ^ s - n.factorization p ^ s), rfl⟩ := by rfl
/-- At `0`, `lcmCount s 0 = 0`. -/
theorem lcmCount_zero (s : ℕ) : lcmCount s 0 = 0 := by rfl
theorem lcmCount_apply_of_ne_zero {s n : ℕ} (hn : n ≠ 0) :
    lcmCount s n = ∏ p ∈ n.primeFactors, ((n.factorization p + 1) ^ s - n.factorization p ^ s) :=
  ite_eq_right hn
@[simp] theorem lcmCount_one (s : ℕ) : lcmCount s 1 = 1 := by
  rw [lcmCount_apply_of_ne_zero one_ne_zero, Nat.primeFactors_one, prod_empty]
/-- At a prime power $p^a$ ($a \neq 0$), $M_s(p^a) = (a + 1)^s - a^s$. -/
theorem lcmCount_apply_prime_pow {s p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    lcmCount s (p ^ a) = (a + 1) ^ s - a ^ s := by
  rw [lcmCount_apply_of_ne_zero (pow_ne_zero a hp.ne_zero), Nat.primeFactors_prime_pow ha hp,
    prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
/-- For every $s \in \mathbb{N}$, `lcmCount s` is a multiplicative arithmetic function. -/
@[arith_mult] theorem isMultiplicative_lcmCount (s : ℕ) : (lcmCount s).IsMultiplicative := by
  have hnot : ∀ {a b p : ℕ}, a.Coprime b → p ∈ a.primeFactors → ¬ p ∣ b := fun hab hp hdiv ↦
    (Nat.prime_of_mem_primeFactors hp).not_dvd_one
      (hab.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hdiv)
  rw [IsMultiplicative.iff_ne_zero]; refine ⟨lcmCount_one s, fun {m n} hm hn hmn ↦ ?_⟩
  rw [lcmCount_apply_of_ne_zero (mul_ne_zero hm hn), lcmCount_apply_of_ne_zero hm,
    lcmCount_apply_of_ne_zero hn, hmn.primeFactors_mul, prod_union hmn.disjoint_primeFactors]
  congr 1 <;> refine prod_congr rfl fun p hp ↦ ?_
  · simp [Nat.factorization_mul hm hn, Nat.factorization_eq_zero_of_not_dvd (hnot hmn hp)]
  · simp [Nat.factorization_mul hm hn, Nat.factorization_eq_zero_of_not_dvd (hnot hmn.symm hp)]
/-- For $s > 0$, the $s$-fold lcm convolution power $\zeta^{\square s}$ equals `lcmCount s`. -/
theorem lcmPow_zeta_eq_lcmCount {s : ℕ} (hs : 0 < s) :
    lcmPow (ζ : ArithmeticFunction ℕ) s = lcmCount s := by
  let lhs : ArithmeticFunction ℕ := lcmPow ζ s
  have htel : ∀ r : ℕ, 1 + ∑ j ∈ Finset.range r, ((j + 2) ^ s - (j + 1) ^ s) = (r + 1) ^ s := by
    intro r; induction r with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; exact
        Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) s)
  have hzeta_rhs : ζ * lcmCount s = (σ 0).ppow s := by
    rw [IsMultiplicative.eq_iff_eq_on_prime_powers _
      (isMultiplicative_zeta.mul (isMultiplicative_lcmCount s)) _ isMultiplicative_sigma.ppow]
    intro p r hp
    rw [ppow_apply hs, sigma_zero_apply_prime_pow hp, zeta_mul_apply, Nat.sum_divisors_prime_pow hp,
      Finset.sum_range_succ', pow_zero, lcmCount_one,
      Finset.sum_congr rfl fun k _ ↦ lcmCount_apply_prime_pow hp (Nat.succ_ne_zero k),
      add_comm, htel r]
  have hzeta_eq : (ζ : ArithmeticFunction ℤ) * (lhs : ArithmeticFunction ℤ) =
      (ζ : ArithmeticFunction ℤ) * (lcmCount s : ArithmeticFunction ℤ) := by
    ext n; rcases eq_or_ne n 0 with rfl | hn; · simp
    rw [show (lhs : ArithmeticFunction ℤ) = lcmPow (ζ : ArithmeticFunction ℤ) s from
      natCoe_lcmPow ζ s, zeta_mul_lcmPow_apply _ s (Nat.pos_of_ne_zero hn), ← natCoe_mul,
      natCoe_apply, zeta_mul_apply, ← natCoe_mul, hzeta_rhs, natCoe_apply, ppow_apply hs,
      sigma_zero_apply, Nat.cast_pow]; congr 2
    rw [Finset.sum_congr rfl fun d hd ↦ zeta_apply_ne (Nat.pos_of_mem_divisors hd).ne']; simp
  have hint : (lhs : ArithmeticFunction ℤ) = (lcmCount s : ArithmeticFunction ℤ) := by
    rw [← one_mul (lhs : ArithmeticFunction ℤ), ← moebius_mul_coe_zeta, mul_assoc, hzeta_eq,
      ← mul_assoc, moebius_mul_coe_zeta, one_mul]
  ext n; exact Nat.cast_inj.mp
    (by simpa only [natCoe_apply] using congr_fun (congr_arg DFunLike.coe hint) n)
/-- Pointwise evaluation $(\zeta \mathbin{\square} \zeta)(n) = M_2(n)$. -/
theorem zeta_lcmMul_zeta_apply (n : ℕ) : ((ζ : ArithmeticFunction ℕ) □ ζ) n = lcmCount 2 n := by
  have h := lcmPow_zeta_eq_lcmCount (show 0 < 2 by decide)
  rw [lcmPow_succ, lcmPow_one] at h; exact congr_fun (congr_arg DFunLike.coe h) n
/-! ### Prime-power commutativity, Dirichlet inverses, conjugation, and Dirichlet products -/
section NonCommConvolutions
private theorem commute_list_prod_left {M : Type*} [Monoid M] {L : List M} {b : M}
    (h : ∀ a ∈ L, Commute a b) : Commute L.prod b := by
  induction L with
  | nil => exact Commute.one_left b
  | cons x _ ih => exact (h x List.mem_cons_self).mul_left (ih fun a ha ↦ h a (by simp [ha]))
private theorem commute_list_prod_right {M : Type*} [Monoid M] {a : M} {L : List M}
    (h : ∀ b ∈ L, Commute a b) : Commute a L.prod := by
  induction L with
  | nil => exact Commute.one_right a
  | cons x _ ih => exact (h x List.mem_cons_self).mul_right (ih fun b hb ↦ h b (by simp [hb]))
/-- Weakly multiplicative `f, g` commuting on all prime powers commute on all `m, n : ℕ`. -/
theorem IsWeaklyMultiplicative.commute_apply_of_prime_pow {A : Type*} [MonoidWithZero A]
    {f g : ArithmeticFunction A} (hf : IsWeaklyMultiplicative f) (hg : IsWeaklyMultiplicative g)
    (hcomm : ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → ∀ a b : ℕ, Commute (f (p ^ a)) (g (q ^ b)))
    (m n : ℕ) : Commute (f m) (g n) := by
  have h_ppow_left : ∀ {p : ℕ}, p.Prime → ∀ a k : ℕ, Commute (f (p ^ a)) (g k) :=
    fun {p} hp a k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0; · simp
    rcases eq_or_ne k 1 with rfl | hk1; · simpa using hcomm hp Nat.prime_two a 0
    rw [hg.eq_primePowProd (by omega), primePowProd_def]
    refine commute_list_prod_right fun y hy ↦ ?_; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact hcomm hp (Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hq)) a _
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne m 1 with rfl | hm1; · simpa using h_ppow_left Nat.prime_two 0 n
  rw [hf.eq_primePowProd (by omega), primePowProd_def]
  refine commute_list_prod_left fun x hx ↦ ?_; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact h_ppow_left (Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)) _ n
section PrimePowConvComm
variable {A : Type*} [Semiring A] {f g : ArithmeticFunction A}
/-- Under weak multiplicativity and prime-power commutativity, `f * g = g * f`. -/
theorem IsWeaklyMultiplicative.mul_comm_of_prime_pow (hf : IsWeaklyMultiplicative f)
    (hg : IsWeaklyMultiplicative g)
    (hcomm : ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → ∀ a b : ℕ, Commute (f (p ^ a)) (g (q ^ b))) :
    f * g = g * f := by
  have hall := hf.commute_apply_of_prime_pow hg hcomm
  ext n; conv_lhs => rw [ArithmeticFunction.mul_apply, ← Nat.map_swap_divisorsAntidiagonal, sum_map]
  rw [ArithmeticFunction.mul_apply]; exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ (hall b a).eq
/-- Under weak multiplicativity and prime-power commutativity, `f □ g = g □ f`. -/
theorem IsWeaklyMultiplicative.lcmMul_comm_of_prime_pow (hf : IsWeaklyMultiplicative f)
    (hg : IsWeaklyMultiplicative g)
    (hcomm : ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → ∀ a b : ℕ, Commute (f (p ^ a)) (g (q ^ b))) :
    f □ g = g □ f := by
  have hall := hf.commute_apply_of_prime_pow hg hcomm
  ext n; have hswap : (Nat.lcmDivisorsAntidiagonal n).map (Equiv.prodComm _ _).toEmbedding =
      Nat.lcmDivisorsAntidiagonal n := by ext ⟨a, b⟩; simp [Nat.lcm_comm]
  conv_lhs => rw [lcmMul_apply, ← hswap, sum_map]
  rw [lcmMul_apply]; exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ (hall b a).eq
/-- Under weak multiplicativity and prime-power commutativity, `f ⊛ g = g ⊛ f`. -/
theorem IsWeaklyMultiplicative.unitaryMul_comm_of_prime_pow (hf : IsWeaklyMultiplicative f)
    (hg : IsWeaklyMultiplicative g)
    (hcomm : ∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → ∀ a b : ℕ, Commute (f (p ^ a)) (g (q ^ b))) :
    f ⊛ g = g ⊛ f := by
  have hall := hf.commute_apply_of_prime_pow hg hcomm
  ext n; have hswap : n.unitaryDivisorsAntidiagonal.map (Equiv.prodComm _ _).toEmbedding =
      n.unitaryDivisorsAntidiagonal := by ext ⟨a, b⟩; simp [mul_comm, Nat.coprime_comm]
  conv_lhs => rw [unitaryMul_apply, ← hswap, sum_map]
  rw [unitaryMul_apply]; exact Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ (hall b a).eq
end PrimePowConvComm
private theorem prime_pow_ne_six {p a : ℕ} (hp : p.Prime) : p ^ a ≠ 6 := fun h ↦ by
  have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (h ▸ (by decide : 2 ∣ 6)))
  have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow (h ▸ (by decide : 3 ∣ 6)))
  omega
/-- Non-multiplicative `f, g` supported at `6` commute on prime powers yet fail `f □ g = g □ f`. -/
theorem exists_supported_six_commute_prime_pow_not_lcmMul_comm :
    ∃ f g : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ⦃p q : ℕ⦄, p.Prime → q.Prime → ∀ a b : ℕ, Commute (f (p ^ a)) (g (q ^ b))) ∧
        f □ g ≠ g □ f := by
  let f : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun n ↦ if n = 6 then e01Mat else 0, rfl⟩
  let g : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun n ↦ if n = 6 then e10Mat else 0, rfl⟩
  refine ⟨f, g, fun p _ hp _ a b ↦ by simp [f, prime_pow_ne_six hp], fun heq ↦ ?_⟩
  have hmem : (6, 6) ∈ Nat.lcmDivisorsAntidiagonal 6 :=
    Nat.mem_lcmDivisorsAntidiagonal.mpr ⟨by decide, by decide⟩
  have heval : ∀ u v : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ n ≠ 6, u n = 0) → (∀ n ≠ 6, v n = 0) → (u □ v) 6 = u 6 * v 6 := fun u v hu hv ↦ by
    rw [lcmMul_apply]; refine Finset.sum_eq_single (6, 6) ?_ (fun hn ↦ (hn hmem).elim)
    rintro ⟨a, b⟩ _ hne; by_cases ha : a = 6
    · simp [hv b (fun hb ↦ hne (Prod.ext ha hb))]
    · simp [hu a ha]
  have h6 := congr_fun (congr_arg DFunLike.coe heq) 6
  rw [heval f g (fun n hn ↦ by simp [f, hn]) (fun n hn ↦ by simp [g, hn]),
    heval g f (fun n hn ↦ by simp [g, hn]) (fun n hn ↦ by simp [f, hn])] at h6
  exact e01Mat_mul_e10Mat_ne (by simpa [f, g] using h6)
section DirichletInv
variable {A : Type*} [Ring A]
/-- Over any ring `A`, `dirichletInverse f hf * f = 1` whenever `Invertible (f 1)`. -/
theorem dirichletInverse_mul_self_of_ring (f : ArithmeticFunction A) (hf : Invertible (f 1)) :
    dirichletInverse f hf * f = 1 := by
  let fOp : ArithmeticFunction Aᵐᵒᵖ := ⟨fun n ↦ MulOpposite.op (f n), by simp⟩
  let hfOp : Invertible (fOp 1) := ⟨MulOpposite.op ⅟(f 1),
    by change MulOpposite.op ⅟(f 1) * MulOpposite.op (f 1) = 1
       rw [← MulOpposite.op_mul, mul_invOf_self, MulOpposite.op_one],
    by change MulOpposite.op (f 1) * MulOpposite.op ⅟(f 1) = 1
       rw [← MulOpposite.op_mul, invOf_mul_self, MulOpposite.op_one]⟩
  have hOp : fOp * dirichletInverse fOp hfOp = 1 := self_mul_dirichletInverse fOp hfOp
  let gL : ArithmeticFunction A := ⟨fun n ↦ MulOpposite.unop (dirichletInverse fOp hfOp n), by simp⟩
  have hgL_mul : gL * f = 1 := by
    ext n; have hn := congr_arg (MulOpposite.opAddEquiv.symm : Aᵐᵒᵖ ≃+ A)
      (congr_fun (congr_arg DFunLike.coe hOp) n)
    rw [ArithmeticFunction.mul_apply, ← Nat.map_swap_divisorsAntidiagonal, sum_map, map_sum] at hn
    have hsum : (∑ x ∈ n.divisorsAntidiagonal, (MulOpposite.opAddEquiv.symm : Aᵐᵒᵖ ≃+ A)
        (fOp ((Equiv.prodComm ℕ ℕ).toEmbedding x).1 *
          dirichletInverse fOp hfOp ((Equiv.prodComm ℕ ℕ).toEmbedding x).2)) = (gL * f) n := by
      rw [ArithmeticFunction.mul_apply]; exact Finset.sum_congr rfl fun ⟨_, _⟩ _ ↦ rfl
    rw [hsum] at hn; rcases eq_or_ne n 1 with rfl | hn1; · simpa using hn
    simpa [hn1] using hn
  rwa [show dirichletInverse f hf = gL by
    rw [← mul_one gL, ← self_mul_dirichletInverse f hf, ← mul_assoc, hgL_mul, one_mul]]
/-- Over any ring `A`, `f : ArithmeticFunction A` is a Dirichlet unit iff `f 1` is a unit in `A`. -/
theorem isUnit_iff_isUnit_apply_one_of_ring {f : ArithmeticFunction A} :
    IsUnit f ↔ IsUnit (f 1) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hf1 ↦ ?_⟩
  · subst hu; exact ⟨⟨u.val 1, u⁻¹.val 1, by rw [← mul_apply_one, Units.mul_inv, one_one],
      by rw [← mul_apply_one, Units.inv_mul, one_one]⟩, rfl⟩
  · obtain ⟨hf_inv⟩ := hf1.nonempty_invertible
    exact @isUnit_of_invertible _ _ f ⟨dirichletInverse f hf_inv,
      dirichletInverse_mul_self_of_ring f hf_inv, self_mul_dirichletInverse f hf_inv⟩
/-- Over any ring `A`, if `f 1` is a unit in `A`, `f` has a unique two-sided Dirichlet inverse. -/
theorem existsUnique_dirichlet_inv {f : ArithmeticFunction A} (hf : IsUnit (f 1)) :
    ∃! g : ArithmeticFunction A, f * g = 1 ∧ g * f = 1 := by
  obtain ⟨u, rfl⟩ := isUnit_iff_isUnit_apply_one_of_ring.mpr hf
  refine ⟨↑u⁻¹, ⟨Units.mul_inv u, Units.inv_mul u⟩, fun g ⟨hfg, _⟩ ↦ ?_⟩
  rw [← one_mul g, ← Units.inv_mul u, mul_assoc, hfg, mul_one]
end DirichletInv
section ConjAndPow
variable {A : Type*} [MonoidWithZero A]
/-- Pointwise conjugation $n \mapsto b f(n) b^{-1}$ by a unit $b \in A^\times$. -/
def conjUnits (b : Aˣ) (f : ArithmeticFunction A) : ArithmeticFunction A :=
  ⟨fun n ↦ (b : A) * f n * ↑b⁻¹, by simp⟩
theorem conjUnits_def (b : Aˣ) (f : ArithmeticFunction A) :
    conjUnits b f = ⟨fun n ↦ (b : A) * f n * ↑b⁻¹, by simp⟩ := by rfl
@[simp, grind =] theorem conjUnits_apply (b : Aˣ) (f : ArithmeticFunction A) (n : ℕ) :
    conjUnits b f n = (b : A) * f n * ↑b⁻¹ := by rfl
/-- Unit conjugation preserves `IsWeaklyMultiplicative` over any monoid with zero. -/
theorem IsWeaklyMultiplicative.conjUnits {f : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) (b : Aˣ) :
    IsWeaklyMultiplicative (ArithmeticFunction.conjUnits b f) :=
  fun _ _ h ↦ by simp [conjUnits_apply, hf h, mul_assoc]
/-- Unit conjugation preserves `IsMultiplicative` over any monoid with zero. -/
theorem IsMultiplicative.conjUnits {f : ArithmeticFunction A} (hf : f.IsMultiplicative) (b : Aˣ) :
    (ArithmeticFunction.conjUnits b f).IsMultiplicative :=
  isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by simp [hf.map_one], (IsMultiplicative.isWeaklyMultiplicative hf).conjUnits b⟩
private def powFactorizationFun (x : A) (p : ℕ) : ArithmeticFunction A :=
  ⟨fun n ↦ if n = 0 then 0 else x ^ n.factorization p, rfl⟩
private theorem isMultiplicative_powFactorizationFun (x : A) (p : ℕ) :
    (powFactorizationFun x p).IsMultiplicative :=
  IsMultiplicative.iff_ne_zero.mpr ⟨by simp [powFactorizationFun], fun {m n} hm hn _ ↦ by
    simp [powFactorizationFun, hm, hn, mul_ne_zero hm hn, Nat.factorization_mul hm hn, pow_add]⟩
end ConjAndPow
/-- Multiplicative `f, g` on `M₂(ℂ)` whose Dirichlet product fails at `2 * 3`. -/
theorem exists_isMultiplicative_not_isWeaklyMultiplicative_mul_matrix :
    ∃ f g : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ), f.IsMultiplicative ∧
      g.IsMultiplicative ∧ (f * g) (2 * 3) ≠ (f * g) 2 * (f * g) 3 ∧
        ¬ IsWeaklyMultiplicative (f * g) := by
  let f := powFactorizationFun e01Mat 3; let g := powFactorizationFun e10Mat 2
  have hf : f.IsMultiplicative := isMultiplicative_powFactorizationFun e01Mat 3
  have hg : g.IsMultiplicative := isMultiplicative_powFactorizationFun e10Mat 2
  have hf2 : f 2 = 1 := by simp [f, powFactorizationFun,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 2 by decide)]
  have hf3 : f 3 = e01Mat := by simp [f, powFactorizationFun, Nat.prime_three.factorization_self]
  have hg2 : g 2 = e10Mat := by simp [g, powFactorizationFun, Nat.prime_two.factorization_self]
  have hg3 : g 3 = 1 := by simp [g, powFactorizationFun,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 3 by decide)]
  have hfg2 : (f * g) 2 = 1 + e10Mat := by
    rw [ArithmeticFunction.mul_apply, show (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)}
      by decide, Finset.sum_pair (by decide)]; simp [hf.map_one, hg2, hf2, hg.map_one, add_comm]
  have hfg3 : (f * g) 3 = 1 + e01Mat := by
    rw [ArithmeticFunction.mul_apply, show (3 : ℕ).divisorsAntidiagonal = {(1, 3), (3, 1)}
      by decide, Finset.sum_pair (by decide)]; simp [hf.map_one, hg3, hf3, hg.map_one]
  have hfg6 : (f * g) (2 * 3) = e10Mat + (1 + (e01Mat * e10Mat + e01Mat)) := by
    have h23 : Nat.Coprime 2 3 := by decide
    have hf6 : f 6 = e01Mat := by simpa [hf2, hf3] using hf.map_mul_of_coprime h23
    have hg6 : g 6 = e10Mat := by simpa [hg2, hg3] using hg.map_mul_of_coprime h23
    change (f * g) 6 = _; rw [ArithmeticFunction.mul_apply,
      show (6 : ℕ).divisorsAntidiagonal = {(1, 6), (2, 3), (3, 2), (6, 1)} by decide]
    simp [hf.map_one, hg6, hf2, hg3, hf3, hg2, hf6, hg.map_one]
  have hneq : (f * g) (2 * 3) ≠ (f * g) 2 * (f * g) 3 := by
    rw [hfg6, hfg2, hfg3]; intro heq
    have h00 := congr_fun (congr_fun heq 0) 0; simp [e01Mat, e10Mat, add_mul, mul_add] at h00
  exact ⟨f, g, hf, hg, hneq, fun hwm ↦ hneq (hwm (by decide))⟩
/-- Over any semiring `A`, `f * g` is weakly multiplicative under coprime commutativity. -/
theorem IsWeaklyMultiplicative.mul_of_commute {A : Type*} [Semiring A]
    {f g : ArithmeticFunction A} (hf : IsWeaklyMultiplicative f) (hg : IsWeaklyMultiplicative g)
    (hcomm : ∀ ⦃m n : ℕ⦄, m.Coprime n → Commute (f m) (g n)) :
    IsWeaklyMultiplicative (f * g) := by
  rw [isWeaklyMultiplicative_iff_pos]; intro m n hm hn cop
  simp only [ArithmeticFunction.mul_apply, sum_mul_sum, ← sum_product']; symm
  refine Finset.sum_nbij' (fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ↦ (a1 * b1, a2 * b2))
    (fun ⟨c1, c2⟩ ↦ ((c1.gcd m, c2.gcd m), (c1.gcd n, c2.gcd n))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ h; simp only [mem_product, Nat.mem_divisorsAntidiagonal] at h ⊢
    obtain ⟨⟨rfl, ha⟩, ⟨rfl, hb⟩⟩ := h; exact ⟨by ring, mul_ne_zero ha hb⟩
  · rintro ⟨c1, c2⟩ h; obtain ⟨hc_eq, _⟩ := Nat.mem_divisorsAntidiagonal.mp h
    rw [mem_product, Nat.mem_divisorsAntidiagonal, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop hc_eq, hm.ne'⟩,
      ⟨Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul cop.symm (mul_comm n m ▸ hc_eq), hn.ne'⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ h; simp only [mem_product, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ := h; ext <;> dsimp only
    · rw [mul_comm a1 b1, (cop.symm.coprime_dvd_left (dvd_mul_right b1 b2)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_right a1 a2)]
    · rw [mul_comm a2 b2, (cop.symm.coprime_dvd_left (dvd_mul_left b2 b1)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_left a2 a1)]
    · rw [(cop.coprime_dvd_left (dvd_mul_right a1 a2)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_right b1 b2)]
    · rw [(cop.coprime_dvd_left (dvd_mul_left a2 a1)).gcd_mul_left_cancel,
        Nat.gcd_eq_left (dvd_mul_left b2 b1)]
  · rintro ⟨c1, c2⟩ h; obtain ⟨hc_eq, _⟩ := Nat.mem_divisorsAntidiagonal.mp h; ext <;> dsimp only
    · rw [← cop.gcd_mul c1, Nat.gcd_eq_left ⟨c2, hc_eq.symm⟩]
    · rw [← cop.gcd_mul c2, Nat.gcd_eq_left ⟨c1, by rw [← hc_eq, mul_comm]⟩]
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ h; simp only [mem_product, Nat.mem_divisorsAntidiagonal] at h
    obtain ⟨⟨rfl, _⟩, ⟨rfl, _⟩⟩ := h
    rw [hf ((cop.coprime_dvd_left (dvd_mul_right a1 a2)).coprime_dvd_right (dvd_mul_right b1 b2)),
      hg ((cop.coprime_dvd_left (dvd_mul_left a2 a1)).coprime_dvd_right (dvd_mul_left b2 b1))]
    exact ((hcomm ((cop.symm.coprime_dvd_left (dvd_mul_right b1 b2)).coprime_dvd_right
      (dvd_mul_left a2 a1))).mul_mul_mul_comm (f a1) (g b2)).symm
/-- Over any semiring `A`, `f * g` is multiplicative under coprime commutativity of `f` and `g`. -/
theorem IsMultiplicative.mul_of_commute {A : Type*} [Semiring A]
    {f g : ArithmeticFunction A} (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hcomm : ∀ ⦃m n : ℕ⦄, m.Coprime n → Commute (f m) (g n)) : (f * g).IsMultiplicative :=
  isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by rw [mul_apply_one, hf.map_one, hg.map_one, mul_one],
      (IsMultiplicative.isWeaklyMultiplicative hf).mul_of_commute
        (IsMultiplicative.isWeaklyMultiplicative hg) hcomm⟩
section AlgebraMul
variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
/-- Left `algebraMap`-range specialization of `IsWeaklyMultiplicative.mul_of_commute`. -/
theorem IsWeaklyMultiplicative.mul_of_mem_range_algebraMap_left {f g : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) (hg : IsWeaklyMultiplicative g)
    (hrange : ∀ m : ℕ, f m ∈ Set.range (algebraMap R A)) : IsWeaklyMultiplicative (f * g) :=
  hf.mul_of_commute hg fun m n _ ↦ by
    obtain ⟨r, hr⟩ := hrange m; exact hr ▸ Algebra.commutes r (g n)
/-- Right `algebraMap`-range specialization of `IsWeaklyMultiplicative.mul_of_commute`. -/
theorem IsWeaklyMultiplicative.mul_of_mem_range_algebraMap_right {f g : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) (hg : IsWeaklyMultiplicative g)
    (hrange : ∀ n : ℕ, g n ∈ Set.range (algebraMap R A)) : IsWeaklyMultiplicative (f * g) :=
  hf.mul_of_commute hg fun m n _ ↦ by
    obtain ⟨r, hr⟩ := hrange n; exact hr ▸ (Algebra.commutes r (f m)).symm
/-- Scalar Dirichlet convolution `α • g` preserves weak multiplicativity for an `R`-algebra `A`. -/
theorem IsWeaklyMultiplicative.smul_dirichlet {α : ArithmeticFunction R} {g : ArithmeticFunction A}
    (hα : IsWeaklyMultiplicative α) (hg : IsWeaklyMultiplicative g) :
    IsWeaklyMultiplicative (α • g) := by
  let αA : ArithmeticFunction A := ⟨fun n ↦ algebraMap R A (α n), by simp⟩
  have hαA : IsWeaklyMultiplicative αA := fun m n h ↦ by simp [αA, hα h]
  have heq : α • g = αA * g := by
    ext n; rw [ArithmeticFunction.smul_apply, ArithmeticFunction.mul_apply]
    exact Finset.sum_congr rfl fun x _ ↦ Algebra.smul_def (α x.1) (g x.2)
  rw [heq]; exact hαA.mul_of_mem_range_algebraMap_left hg fun m ↦ ⟨α m, rfl⟩
end AlgebraMul
end NonCommConvolutions
/-! ### Norm and determinant compositions of arithmetic functions -/
section NormAndDet
section Seminormed
variable {A : Type*} [SeminormedRing A]
/-- Real-valued arithmetic function `n ↦ ‖f n‖` obtained by composing `f` with the norm on `A`. -/
def normFun (f : ArithmeticFunction A) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ‖f n‖, by rw [f.map_zero, norm_zero]⟩
theorem normFun_def (f : ArithmeticFunction A) :
    normFun f = ⟨fun n ↦ ‖f n‖, by rw [f.map_zero, norm_zero]⟩ := by rfl
@[simp, grind =] theorem normFun_apply (f : ArithmeticFunction A) (n : ℕ) : normFun f n = ‖f n‖ :=
  by rfl
/-- Over any seminormed ring `A`, `f.normFun` is submultiplicative on coprime integers. -/
theorem IsWeaklyMultiplicative.normFun_mul_le_of_coprime {f : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) {m n : ℕ} (h : m.Coprime n) :
    normFun f (m * n) ≤ normFun f m * normFun f n := by
  rw [normFun_apply, normFun_apply, normFun_apply, hf h]; exact norm_mul_le (f m) (f n)
/-- Over a seminormed ring `A` with `NormMulClass A`, `f.normFun` is weakly multiplicative. -/
theorem IsWeaklyMultiplicative.normFun [NormMulClass A] {f : ArithmeticFunction A}
    (hf : IsWeaklyMultiplicative f) : IsWeaklyMultiplicative (normFun f) :=
  fun _ _ h ↦ by simp [hf h, norm_mul]
/-- Under `NormMulClass A` and `NormOneClass A`, `f.normFun` preserves `IsMultiplicative`. -/
theorem IsMultiplicative.normFun [NormMulClass A] [NormOneClass A] {f : ArithmeticFunction A}
    (hf : f.IsMultiplicative) : (normFun f).IsMultiplicative :=
  isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by rw [normFun_apply, hf.map_one, norm_one],
      (IsMultiplicative.isWeaklyMultiplicative hf).normFun⟩
end Seminormed
/-- Any normed ring embedding `M₂(ℂ)` admits multiplicative `f` failing `normFun` at `2 * 3`. -/
theorem exists_isMultiplicative_not_isWeaklyMultiplicative_normFun_of_injective
    {A : Type*} [NormedRing A] (φ : Matrix (Fin 2) (Fin 2) ℂ →+* A) (hφ : Function.Injective φ) :
    ∃ f : ArithmeticFunction A, f.IsMultiplicative ∧ normFun f 6 ≠ normFun f 2 * normFun f 3 ∧
      ¬ IsWeaklyMultiplicative (normFun f) := by
  let d : ℕ → Fin 2 → ℂ := fun n i ↦ if (if i = 0 then 3 ∣ n else 2 ∣ n) then 0 else 1
  let f : ArithmeticFunction A := ⟨fun n ↦ if n = 0 then 0 else φ (Matrix.diagonal (d n)), rfl⟩
  have hd_mul : ∀ m n : ℕ, d (m * n) = d m * d n := fun m n ↦ by
    funext i; fin_cases i
    · simp only [d, Fin.isValue, Pi.mul_apply, Nat.prime_three.dvd_mul]
      by_cases hm : 3 ∣ m <;> by_cases hn : 3 ∣ n <;> simp [hm, hn]
    · simp only [d, Fin.isValue, Pi.mul_apply, Nat.prime_two.dvd_mul]
      by_cases hm : 2 ∣ m <;> by_cases hn : 2 ∣ n <;> simp [hm, hn]
  have hf_mult : f.IsMultiplicative := IsMultiplicative.iff_ne_zero.mpr ⟨by
      have hd1 : d 1 = 1 := by funext i; fin_cases i <;> simp [d]
      simp [f, hd1],
    fun {m n} hm hn _ ↦ by
      simp only [f, coe_mk, mul_ne_zero hm hn, hm, hn, ↓reduceIte, hd_mul, ← φ.map_mul,
        Matrix.diagonal_mul_diagonal]; rfl⟩
  have hne2 : φ (Matrix.diagonal (d 2)) ≠ 0 := fun h ↦ by
    have h00 := congr_fun (congr_fun (hφ (h.trans φ.map_zero.symm)) 0) 0; simp [d] at h00
  have hne3 : φ (Matrix.diagonal (d 3)) ≠ 0 := fun h ↦ by
    have h11 := congr_fun (congr_fun (hφ (h.trans φ.map_zero.symm)) 1) 1; simp [d] at h11
  have hneq : normFun f 6 ≠ normFun f 2 * normFun f 3 := by
    have hd6 : d 6 = 0 := by
      funext i; fin_cases i <;> simp [d, show 3 ∣ 6 by decide, show 2 ∣ 6 by decide]
    rw [normFun_apply, normFun_apply, normFun_apply, show f 6 = 0 by simp [f, hd6],
      show f 2 = φ (Matrix.diagonal (d 2)) by simp [f],
      show f 3 = φ (Matrix.diagonal (d 3)) by simp [f], norm_zero]
    exact (mul_pos (norm_pos_iff.mpr hne2) (norm_pos_iff.mpr hne3)).ne
  exact ⟨f, hf_mult, hneq, fun hwm ↦ hneq (by simpa using hwm (show Nat.Coprime 2 3 by decide))⟩
open scoped Matrix.Norms.Operator in
/-- Unconditional `Matrix.linftyOpNormedRing` counterexample failing `normFun` at `6 = 2 * 3`. -/
theorem exists_isMultiplicative_not_isWeaklyMultiplicative_normFun :
    ∃ f : ArithmeticFunction (Matrix (Fin 2) (Fin 2) ℂ), f.IsMultiplicative ∧
      normFun f 6 ≠ normFun f 2 * normFun f 3 ∧ ¬ IsWeaklyMultiplicative (normFun f) :=
  exists_isMultiplicative_not_isWeaklyMultiplicative_normFun_of_injective
    (RingHom.id _) Function.injective_id
section DetFun
variable {N : ℕ} {R : Type*} [CommRing R]
/-- Determinant composition `detFun f`, guarding `0` so `detFun f 0 = 0` even when `N = 0`. -/
def detFun (f : ArithmeticFunction (Matrix (Fin N) (Fin N) R)) : ArithmeticFunction R :=
  ⟨fun n ↦ if n = 0 then 0 else (f n).det, rfl⟩
theorem detFun_def (f : ArithmeticFunction (Matrix (Fin N) (Fin N) R)) :
    detFun f = ⟨fun n ↦ if n = 0 then 0 else (f n).det, rfl⟩ := by rfl
/-- At `0`, `detFun f 0 = 0`. -/
theorem detFun_zero (f : ArithmeticFunction (Matrix (Fin N) (Fin N) R)) :
    detFun f 0 = 0 := by rfl
@[simp, grind =] theorem detFun_apply_of_ne_zero (f : ArithmeticFunction (Matrix (Fin N) (Fin N) R))
    {n : ℕ} (hn : n ≠ 0) : detFun f n = (f n).det := ite_eq_right hn
/-- Determinant composition preserves `IsWeaklyMultiplicative` for all `N : ℕ`. -/
theorem IsWeaklyMultiplicative.detFun {f : ArithmeticFunction (Matrix (Fin N) (Fin N) R)}
    (hf : IsWeaklyMultiplicative f) : IsWeaklyMultiplicative (ArithmeticFunction.detFun f) :=
  isWeaklyMultiplicative_iff_pos.mpr fun _ _ hm hn hmn ↦ by
    rw [detFun_apply_of_ne_zero f (mul_ne_zero hm.ne' hn.ne'), detFun_apply_of_ne_zero f hm.ne',
      detFun_apply_of_ne_zero f hn.ne', hf hmn, Matrix.det_mul]
/-- Determinant composition preserves `IsMultiplicative` for all `N : ℕ`. -/
theorem IsMultiplicative.detFun {f : ArithmeticFunction (Matrix (Fin N) (Fin N) R)}
    (hf : f.IsMultiplicative) : (ArithmeticFunction.detFun f).IsMultiplicative :=
  isMultiplicative_iff_map_one_and_isWeaklyMultiplicative.mpr
    ⟨by rw [detFun_apply_of_ne_zero f one_ne_zero, hf.map_one, Matrix.det_one],
      (IsMultiplicative.isWeaklyMultiplicative hf).detFun⟩
end DetFun
end NormAndDet
end ArithmeticFunction
/-! ### Non-coprime Chinese Remainder Theorem and canonical representative `Nat.crtSol` -/
namespace Int
open _root_.Int
/-- Integer CRT solvability: `∃ x, x ≡ a [ZMOD n] ∧ x ≡ b [ZMOD m]` iff `(n.gcd m : ℤ) ∣ a - b`. -/
theorem exists_modEq_and_modEq_iff {n m : ℕ} {a b : ℤ} :
    (∃ x : ℤ, x ≡ a [ZMOD n] ∧ x ≡ b [ZMOD m]) ↔ (n.gcd m : ℤ) ∣ a - b := by
  refine ⟨fun ⟨x, hna, hmb⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hdn := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left n m)).trans
      (Int.modEq_iff_dvd.mp hna)
    have hdm := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right n m)).trans
      (Int.modEq_iff_dvd.mp hmb)
    simpa [sub_sub_sub_cancel_right] using dvd_sub hdn hdm
  · refine ⟨a - (n : ℤ) * (Nat.gcdA n m * q), Int.modEq_iff_dvd.mpr ⟨Nat.gcdA n m * q, by ring⟩,
      Int.modEq_iff_dvd.mpr ⟨-(Nat.gcdB n m * q), ?_⟩⟩
    rw [show b - (a - (n : ℤ) * (Nat.gcdA n m * q)) = -(a - b) + (n : ℤ) * (Nat.gcdA n m * q)
      by ring, hq, Nat.gcd_eq_gcd_ab n m]; ring
/-- Any two integer solutions of `x ≡ a [ZMOD n]`, `x ≡ b [ZMOD m]` are congruent mod `n.lcm m`. -/
theorem modEq_lcm_of_modEq_and_modEq {n m : ℕ} {a b x₁ x₂ : ℤ}
    (h₁ : x₁ ≡ a [ZMOD n] ∧ x₁ ≡ b [ZMOD m]) (h₂ : x₂ ≡ a [ZMOD n] ∧ x₂ ≡ b [ZMOD m]) :
    x₁ ≡ x₂ [ZMOD n.lcm m] :=
  Int.modEq_iff_dvd.mpr (Int.coe_lcm_dvd (Int.modEq_iff_dvd.mp (h₁.1.trans h₂.1.symm))
    (Int.modEq_iff_dvd.mp (h₁.2.trans h₂.2.symm)))
/-- Distinct solutions `0, 2` of `x ≡ 0 [ZMOD 2]` are congruent mod `lcm 2 2`. -/
theorem exists_ne_modEq_solutions_modEq_lcm :
    ∃ (n m : ℕ) (a b x₁ x₂ : ℤ), 0 < n ∧ 0 < m ∧ x₁ ≠ x₂ ∧ (x₁ ≡ a [ZMOD n] ∧ x₁ ≡ b [ZMOD m]) ∧
      (x₂ ≡ a [ZMOD n] ∧ x₂ ≡ b [ZMOD m]) ∧ x₁ ≡ x₂ [ZMOD n.lcm m] :=
  ⟨2, 2, 0, 0, 0, 2, by decide, by decide, by decide, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, by decide⟩
end Int
namespace Nat
open _root_.Nat
/-- Canonical solution `j < n.lcm m` of `j ≡ k [MOD n]` and `j ≡ l [MOD m]` (`0` if unsolvable). -/
def crtSol (k n l m : ℕ) : ℕ := if h : k ≡ l [MOD n.gcd m] then (Nat.chineseRemainder' h).val else 0
theorem crtSol_def (k n l m : ℕ) :
    crtSol k n l m = if h : k ≡ l [MOD n.gcd m] then (Nat.chineseRemainder' h).val else 0 := by rfl
/-- For `0 < n` and `0 < m`, `Nat.crtSol k n l m < n.lcm m`. -/
theorem crtSol_lt_lcm {k n l m : ℕ} (hn : 0 < n) (hm : 0 < m) : crtSol k n l m < n.lcm m := by
  rw [crtSol_def]; split_ifs with h
  · exact Nat.chineseRemainder'_lt_lcm h hn.ne' hm.ne'
  · exact Nat.lcm_pos hn hm
/-- When `(n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ)`, `Nat.crtSol k n l m ≡ k [MOD n]`. -/
theorem crtSol_modEq_left {k n l m : ℕ} (h : (n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ)) :
    crtSol k n l m ≡ k [MOD n] := by
  have hmod : k ≡ l [MOD n.gcd m] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)
  rw [crtSol_def, dite_eq_left hmod]; exact (Nat.chineseRemainder' hmod).prop.1
/-- When `(n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ)`, `Nat.crtSol k n l m ≡ l [MOD m]`. -/
theorem crtSol_modEq_right {k n l m : ℕ} (h : (n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ)) :
    crtSol k n l m ≡ l [MOD m] := by
  have hmod : k ≡ l [MOD n.gcd m] := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)
  rw [crtSol_def, dite_eq_left hmod]; exact (Nat.chineseRemainder' hmod).prop.2
/-- Congruence to `crtSol k n l m` mod `n.lcm m` iff `j ≡ k [MOD n] ∧ j ≡ l [MOD m]`. -/
theorem modEq_crtSol_iff {k n l m j : ℕ} (h : (n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ)) :
    j ≡ crtSol k n l m [MOD n.lcm m] ↔ j ≡ k [MOD n] ∧ j ≡ l [MOD m] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans (crtSol_modEq_left h), h2.trans (crtSol_modEq_right h)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.trans (crtSol_modEq_left h).symm, h2.trans (crtSol_modEq_right h).symm⟩⟩
/-- Any `j < n.lcm m` satisfying `j ≡ k [MOD n]` and `j ≡ l [MOD m]` equals `Nat.crtSol k n l m`. -/
theorem eq_crtSol_of_modEq {k n l m j : ℕ} (hj : j < n.lcm m) (h1 : j ≡ k [MOD n])
    (h2 : j ≡ l [MOD m]) : j = crtSol k n l m := by
  have hlcm_pos : 0 < n.lcm m := lt_of_le_of_lt (Nat.zero_le j) hj
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by simp [hn0] at hlcm_pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hlcm_pos
  have hdvd : (n.gcd m : ℤ) ∣ (l : ℤ) - (k : ℤ) := Int.modEq_iff_dvd.mp
    (Int.natCast_modEq_iff.mpr ((h1.symm.of_dvd (Nat.gcd_dvd_left n m)).trans
      (h2.of_dvd (Nat.gcd_dvd_right n m))))
  exact ((modEq_crtSol_iff hdvd).mpr ⟨h1, h2⟩).eq_of_lt_of_lt hj (crtSol_lt_lcm hn hm)
end Nat
end Papers.arxiv_1804_08103

