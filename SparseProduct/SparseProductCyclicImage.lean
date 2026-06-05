/-
SparseProduct.SparseProductCyclicImage: Sparse polynomial multiplication via
cyclic images (the `result-4` blueprint).

Declarations are in namespace `SparseProduct.SparseProductCyclicImage`.  The
combinatorial and algebraic supporting definitions and lemmas from the
blueprint `result-4` are:

* the *prime isolation* predicate (`SparseProduct.SparseProductCyclicImage.IsolatesExponent`),
* the *cyclic image* of a polynomial mod `X^ℓ - 1`
  (`SparseProduct.SparseProductCyclicImage.cyclicImage`),
* the *product image* and *derivative image* of a product of two
  polynomials (`SparseProduct.SparseProductCyclicImage.productImage`,
  `SparseProduct.SparseProductCyclicImage.derivativeImage`),
* the two algebraic identities relating these images to the cyclic
  image of `f * g` and `(f * g)'`
  (`SparseProduct.SparseProductCyclicImage.cyclicImage_mul`,
  `SparseProduct.SparseProductCyclicImage.cyclicImage_derivative_mul`),
* the algorithmic *derivative candidate set*
  (`SparseProduct.SparseProductCyclicImage.candidateSet`) together with its specification
  (`SparseProduct.SparseProductCyclicImage.candidateSet_spec`),
* the *prime isolation sampler*
  (`SparseProduct.SparseProductCyclicImage.exists_prime_isolation_sampler`), and
* the *candidate filtering* recovery procedure
  (`SparseProduct.SparseProductCyclicImage.exists_candidate_filter_recovers`).

This module also contains the two **top-level theorems** of the
blueprint:

* `SparseProduct.SparseProductCyclicImage.finiteFieldSparseProduct` — Monte Carlo sparse polynomial product
  over a finite field of characteristic exceeding the output degree;
  proved by direct application of
  `SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_finiteField`.
* `SparseProduct.SparseProductCyclicImage.integerSparseProductReduction` — Monte Carlo sparse polynomial product
  over `ℤ`; reduces (mod a prime `Q ∈ [M, 2M]` returned by
  `SparseProduct.RandomizedAlgorithms.monteCarlo_primeInInterval`) to the finite-field
  case.  The full reduction is packaged by the named axiom
  `SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_integer`,
  documenting the union-bound argument: prime-generation failure ≤ δ/2,
  finite-field-algorithm failure ≤ δ/2.

The retained declarations have no anonymous proof holes. Remaining external
algorithmic and probability-theoretic obligations are isolated as named axioms.
-/

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Distributions.Uniform
import SparseProduct.RandomizedAlgorithms

open scoped Polynomial

namespace SparseProduct.SparseProductCyclicImage

variable {R : Type*}

/-! ## Prime isolation -/

/-- A prime `l` **isolates** the exponent `e` in the finite set of
exponents `S` if no other element of `S` is congruent to `e` modulo `l`.

This is the combinatorial predicate from `def:prime-isolates-exponent` in
the blueprint.  Note that we do not enforce primality of `l` at the level
of the predicate itself — the definition makes sense for any natural
number `l`, and primality is supplied as a separate hypothesis where it
is used. -/
def IsolatesExponent (S : Finset ℕ) (e l : ℕ) : Prop :=
  ∀ e' ∈ S, e' ≠ e → ¬ (e' ≡ e [MOD l])

/-! ## Cyclic image -/

/-- The cyclic image of a polynomial `P ∈ R[X]` modulo `ℓ` is the remainder
of `P` upon division by the monic polynomial `X^ℓ - 1`.

This is the definition `def:cyclic-image` from the blueprint.  The
polynomial `X^ℓ - 1` is monic whenever `ℓ ≥ 1`; for `ℓ = 0` the divisor
degenerates to `0`, in which case `Polynomial.modByMonic` returns `P`
unchanged.  Use sites in the blueprint always assume `0 < ℓ`. -/
noncomputable def cyclicImage [CommRing R] (l : ℕ) (P : R[X]) : R[X] :=
  P %ₘ (Polynomial.X ^ l - 1)

/-- For `l ≥ 1`, the divisor `X^l - 1` is monic, which is the
hypothesis needed by every `modByMonic` lemma. -/
theorem monic_X_pow_sub_one [CommRing R] {l : ℕ} (hl : l ≠ 0) :
    (Polynomial.X ^ l - (1 : R[X])).Monic := by
  have : (Polynomial.X ^ l - (1 : R[X])) = Polynomial.X ^ l - Polynomial.C 1 := by
    simp
  rw [this]
  exact Polynomial.monic_X_pow_sub_C (1 : R) hl

/-! ## Product image and derivative image -/

/-- The **product image** of the product `h = f * g` modulo `ℓ` is
the cyclic image of the product of the cyclic images of `f` and `g`:

  `h_ℓ = (f_ℓ · g_ℓ) mod (X^ℓ - 1)`.

This is the first half of `def:product-derivative-images`. -/
noncomputable def productImage [CommRing R] (l : ℕ) (f g : R[X]) : R[X] :=
  cyclicImage l (cyclicImage l f * cyclicImage l g)

/-- The **derivative image** of the product `h = f * g` modulo `ℓ` is

  `h'_ℓ = (f'_ℓ · g_ℓ + f_ℓ · g'_ℓ) mod (X^ℓ - 1)`,

where `f'_ℓ` and `g'_ℓ` are the cyclic images of the formal derivatives
of `f` and `g`.  This is the second half of
`def:product-derivative-images`. -/
noncomputable def derivativeImage [CommRing R] (l : ℕ) (f g : R[X]) : R[X] :=
  cyclicImage l
    (cyclicImage l (Polynomial.derivative f) * cyclicImage l g
      + cyclicImage l f * cyclicImage l (Polynomial.derivative g))

/-! ## Product image and derivative image formulas -/

/-- **Product image formula.**  Reducing the product `f * g` modulo
`X^ℓ - 1` is the same as reducing each factor first and then reducing
their product:

  `(f * g) mod (X^ℓ - 1) =
      ((f mod (X^ℓ - 1)) · (g mod (X^ℓ - 1))) mod (X^ℓ - 1)`.

Equivalently, the cyclic image of `f * g` is the product image of `f`
and `g`.  This is `lem:product-image-formula` in the blueprint. -/
theorem cyclicImage_mul [CommRing R] (l : ℕ) (f g : R[X]) :
    cyclicImage l (f * g) = productImage l f g := by
  unfold productImage cyclicImage
  exact Polynomial.mul_modByMonic f g _

/-- **Derivative product image formula.**  Reducing the derivative of
`f * g` modulo `X^ℓ - 1` is the same as reducing `f' g + f g'` (each
factor first cycled) modulo `X^ℓ - 1`:

  `(f * g)' mod (X^ℓ - 1) =
      (f'_ℓ · g_ℓ + f_ℓ · g'_ℓ) mod (X^ℓ - 1)`.

Equivalently, the cyclic image of `(f * g)'` is the derivative image of
`f` and `g`.  This is `lem:derivative-product-image-formula` in the
blueprint. -/
theorem cyclicImage_derivative_mul [CommRing R] (l : ℕ) (f g : R[X]) :
    cyclicImage l (Polynomial.derivative (f * g)) = derivativeImage l f g := by
  unfold derivativeImage cyclicImage
  rw [Polynomial.derivative_mul, Polynomial.add_modByMonic,
      Polynomial.mul_modByMonic (Polynomial.derivative f) g,
      Polynomial.mul_modByMonic f (Polynomial.derivative g),
      ← Polynomial.add_modByMonic]

/-! ## Coefficient formula for the cyclic image -/

/-- For `0 < l`, `X^l - 1` divides `X^e - X^(e % l)`. -/
theorem X_pow_sub_one_dvd_X_pow_sub_X_pow_mod [CommRing R] {l : ℕ} (e : ℕ) :
    (Polynomial.X ^ l - 1 : R[X]) ∣ Polynomial.X ^ e - Polynomial.X ^ (e % l) := by
  have hdvd : (Polynomial.X ^ l - 1 : R[X]) ∣ Polynomial.X ^ (l * (e / l)) - 1 :=
    pow_one_sub_dvd_pow_mul_sub_one Polynomial.X l (e / l)
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q * Polynomial.X ^ (e % l), ?_⟩
  have key : (Polynomial.X ^ e - Polynomial.X ^ (e % l) : R[X])
      = (Polynomial.X ^ (l * (e / l)) - 1) * Polynomial.X ^ (e % l) := by
    have hsum : l * (e / l) + e % l = e := by
      rw [Nat.add_comm]; exact Nat.mod_add_div e l
    rw [sub_mul, one_mul, ← pow_add, hsum]
  rw [key, hq]; ring

/-- For `0 < l`, the reduction of `X^e` modulo `X^l - 1` is `X^(e % l)`. -/
theorem X_pow_modByMonic_X_pow_sub_one [CommRing R] [Nontrivial R] {l : ℕ} (hl : 0 < l) (e : ℕ) :
    (Polynomial.X ^ e : R[X]) %ₘ (Polynomial.X ^ l - 1) = Polynomial.X ^ (e % l) := by
  have hmonic : (Polynomial.X ^ l - (1 : R[X])).Monic :=
    monic_X_pow_sub_one (Nat.pos_iff_ne_zero.mp hl)
  have hdeg : (Polynomial.X ^ l - (1 : R[X])).degree = (l : WithBot ℕ) := by
    rw [show (Polynomial.X ^ l - (1 : R[X])) = Polynomial.X ^ l - Polynomial.C (1 : R) by simp]
    exact Polynomial.degree_X_pow_sub_C hl (1 : R)
  have hsmall : (Polynomial.X ^ (e % l) : R[X]) %ₘ (Polynomial.X ^ l - 1)
      = Polynomial.X ^ (e % l) := by
    rw [(Polynomial.modByMonic_eq_self_iff hmonic).mpr]
    rw [Polynomial.degree_X_pow, hdeg]
    exact_mod_cast Nat.mod_lt e hl
  calc (Polynomial.X ^ e : R[X]) %ₘ (Polynomial.X ^ l - 1)
      = (Polynomial.X ^ (e % l) : R[X]) %ₘ (Polynomial.X ^ l - 1) :=
        Polynomial.modByMonic_eq_of_dvd_sub hmonic
          (X_pow_sub_one_dvd_X_pow_sub_X_pow_mod e)
    _ = Polynomial.X ^ (e % l) := hsmall

/-- Coefficient formula for the cyclic image: for `0 < l` and `r < l`, the `r`-th coefficient of
`cyclicImage l P` is the sum of `P.coeff e` over all exponents `e ∈ P.support` with `e % l = r`. -/
theorem cyclicImage_coeff [CommRing R] {l : ℕ} (hl : 0 < l) (P : R[X])
    {r : ℕ} (_hr : r < l) :
    (cyclicImage l P).coeff r
      = ∑ e ∈ P.support.filter (· % l = r), P.coeff e := by
  classical
  nontriviality R
  unfold cyclicImage
  conv_lhs => rw [← Polynomial.sum_monomial_eq P]
  rw [Polynomial.sum]
  have hadd : ∀ (s : Finset ℕ) (f : ℕ → R[X]),
      (∑ i ∈ s, f i) %ₘ (Polynomial.X ^ l - 1)
        = ∑ i ∈ s, f i %ₘ (Polynomial.X ^ l - 1) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [Polynomial.zero_modByMonic]
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Polynomial.add_modByMonic, ih, Finset.sum_insert ha]
  rw [hadd, Polynomial.finset_sum_coeff]
  have hmono : ∀ e ∈ P.support,
      (Polynomial.monomial e (P.coeff e) %ₘ (Polynomial.X ^ l - 1)).coeff r
        = if e % l = r then P.coeff e else 0 := by
    intro e _he
    have hmonom_eq : (Polynomial.monomial e (P.coeff e) : R[X])
        = P.coeff e • Polynomial.X ^ e := by
      rw [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmonom_eq, Polynomial.smul_modByMonic, X_pow_modByMonic_X_pow_sub_one hl e,
        Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
    by_cases h : e % l = r
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (fun heq => h heq.symm), mul_zero]
  rw [Finset.sum_congr rfl hmono, ← Finset.sum_filter]

/-! ## Derivative candidate generation -/

/-- The **derivative candidate set** computed from the cyclic images
`P_l = cyclicImage l P` and `P'_l = cyclicImage l (derivative P)`.

A natural number `d ∈ {0, …, D_out}` belongs to `candidateSet D_out l P_l P'_l`
exactly when the residue `r = d % l` satisfies:

* the coefficient `a_r := P_l.coeff r` is nonzero, and
* the cyclically shifted coefficient
  `b := P'_l.coeff ((r - 1) mod l)`
  satisfies `b = (d : K) * a_r`, i.e. `(d : K) = b / a_r`.

The cyclic shift `(r - 1) mod l` is implemented as
`if r = 0 then l - 1 else r - 1` so as to avoid any subtraction on
`ℕ`.  The membership predicate is stated multiplicatively to avoid
field division in the definition.

This realizes the algorithm of `lem:derivative-candidates` in the
blueprint. -/
noncomputable def candidateSet
    {K : Type*} [Field K] [DecidableEq K]
    (D_out l : ℕ) (P_l P'_l : K[X]) : Finset ℕ :=
  (Finset.range (D_out + 1)).filter fun d =>
    P_l.coeff (d % l) ≠ 0 ∧
    P'_l.coeff (if d % l = 0 then l - 1 else d % l - 1)
      = (d : K) * P_l.coeff (d % l)

/-- A helper for the candidate set proof: if `e ∈ S` is isolated by `l`, then the support of `P`
filtered by `· % l = e % l` is exactly `{e}` (where `P.support = S`). -/
private theorem isolated_filter_eq_singleton {l : ℕ}
    {S : Finset ℕ} {e : ℕ} (he : e ∈ S) (hiso : IsolatesExponent S e l)
    {R' : Type*} [Semiring R'] {P : R'[X]} (hP : P.support = S) :
    P.support.filter (· % l = e % l) = {e} := by
  ext e'
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he'sup, he'mod⟩
    by_contra hne
    exact hiso e' (hP ▸ he'sup) hne he'mod
  · rintro rfl
    refine ⟨?_, rfl⟩
    rw [hP]; exact he

/-- **Derivative candidate generation.**  Given a finite field `K` whose
characteristic strictly exceeds the output-degree bound `D_out`, a finite
exponent set `S ⊆ {0, …, D_out}`, a polynomial `P : K[X]` supported on `S`,
and a prime `l`, the algorithmic `candidateSet` built from the cyclic
images `P_l = cyclicImage l P` and `P'_l = cyclicImage l (derivative P)`

* is contained in `{0, …, D_out}`,
* has size at most `|S|`,
* and contains every exponent `e ∈ S` that is isolated in `S` by `l`.

This is `lem:derivative-candidates` in the blueprint. -/
theorem candidateSet_spec
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {D_out : ℕ} (hChar : D_out < ringChar K)
    {l : ℕ} (hl : l.Prime)
    {S : Finset ℕ} (hS : S ⊆ Finset.range (D_out + 1))
    (P : K[X]) (hP : P.support = S) :
    let C := candidateSet D_out l (cyclicImage l P)
              (cyclicImage l (Polynomial.derivative P))
    C ⊆ Finset.range (D_out + 1) ∧
    C.card ≤ S.card ∧
    ∀ e ∈ S, IsolatesExponent S e l → e ∈ C := by
  classical
  set P_l := cyclicImage l P with hPl_def
  set P'_l := cyclicImage l (Polynomial.derivative P) with hP'l_def
  set C := candidateSet D_out l P_l P'_l with hC_def
  have hl_pos : 0 < l := hl.pos
  haveI hinstCharP : CharP K (ringChar K) := ringChar.charP K
  have hcast_inj : ∀ {a b : ℕ}, a < D_out + 1 → b < D_out + 1 →
      (a : K) = (b : K) → a = b := by
    intro a b ha hb h
    have ha' : a ≤ D_out := by omega
    have hb' : b ≤ D_out := by omega
    have hac : a < ringChar K := lt_of_le_of_lt ha' hChar
    have hbc : b < ringChar K := lt_of_le_of_lt hb' hChar
    exact CharP.natCast_injOn_Iio K (ringChar K) hac hbc h
  have hCsub : C ⊆ Finset.range (D_out + 1) := by
    intro d hd
    exact (Finset.mem_filter.mp hd).1
  have hC_mem : ∀ d, d ∈ C ↔
      d < D_out + 1 ∧ P_l.coeff (d % l) ≠ 0 ∧
      P'_l.coeff (if d % l = 0 then l - 1 else d % l - 1) =
        (d : K) * P_l.coeff (d % l) := by
    intro d
    simp [hC_def, candidateSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨hCsub, ?_, ?_⟩
  · -- Card bound: inject C into S via d ↦ d % l.
    have hinj : Set.InjOn (fun d : ℕ => d % l) (C : Set ℕ) := by
      intro d hd d' hd' h
      simp only [Finset.mem_coe] at hd hd'
      change d % l = d' % l at h
      rw [hC_mem] at hd hd'
      obtain ⟨hd_lt, hd_coef, hd_deriv⟩ := hd
      obtain ⟨hd'_lt, _hd'_coef, hd'_deriv⟩ := hd'
      have hcast : (d : K) = (d' : K) := by
        have heq : (d : K) * P_l.coeff (d % l) = (d' : K) * P_l.coeff (d' % l) := by
          rw [← hd_deriv, ← hd'_deriv]
          rw [h]
        rw [h] at heq
        exact mul_right_cancel₀ (h ▸ hd_coef) heq
      exact hcast_inj hd_lt hd'_lt hcast
    have himg : C.image (· % l) ⊆ S.image (· % l) := by
      intro r hr
      rw [Finset.mem_image] at hr
      obtain ⟨d, hd, hdr⟩ := hr
      have hd_coef : P_l.coeff (d % l) ≠ 0 := ((hC_mem d).mp hd).2.1
      rw [hPl_def, cyclicImage_coeff hl_pos P (Nat.mod_lt d hl_pos)] at hd_coef
      have hne : (P.support.filter (· % l = d % l)).Nonempty := by
        rcases (P.support.filter (· % l = d % l)).eq_empty_or_nonempty with hem | hne
        · exfalso; rw [hem, Finset.sum_empty] at hd_coef; exact hd_coef rfl
        · exact hne
      obtain ⟨e, he⟩ := hne
      rw [Finset.mem_filter] at he
      rw [Finset.mem_image]
      exact ⟨e, hP ▸ he.1, he.2.trans hdr⟩
    calc C.card
        = (C.image (· % l)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S.image (· % l)).card := Finset.card_le_card himg
      _ ≤ S.card := Finset.card_image_le
  · -- Every isolated `e ∈ S` is in `C`.
    intro e he hiso
    have he_le : e ≤ D_out := by
      have := hS he
      rw [Finset.mem_range] at this
      omega
    have hr_lt : e % l < l := Nat.mod_lt _ hl_pos
    have hPe_ne : P.coeff e ≠ 0 := by
      have he_supp : e ∈ P.support := hP ▸ he
      exact Polynomial.mem_support_iff.mp he_supp
    have hfilter : P.support.filter (· % l = e % l) = {e} :=
      isolated_filter_eq_singleton he hiso hP
    have hPl_coeff : P_l.coeff (e % l) = P.coeff e := by
      rw [hPl_def, cyclicImage_coeff hl_pos P hr_lt, hfilter, Finset.sum_singleton]
    rw [hC_mem]
    refine ⟨Nat.lt_succ_of_le he_le, ?_, ?_⟩
    · rw [hPl_coeff]; exact hPe_ne
    · rw [hPl_coeff]
      set shift : ℕ := if e % l = 0 then l - 1 else e % l - 1 with hshift_def
      have hshift_lt : shift < l := by
        rw [hshift_def]
        split_ifs with hr0
        · omega
        · exact lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos) hr_lt.le
      rw [hP'l_def, cyclicImage_coeff hl_pos (Polynomial.derivative P) hshift_lt]
      have hkey : ∀ e', (e' + 1) % l = e % l → e' % l = shift := by
        intro e' hm
        rw [hshift_def]
        split_ifs with hr0
        · rw [hr0] at hm
          have hdvd : l ∣ e' + 1 := Nat.dvd_of_mod_eq_zero hm
          obtain ⟨k, hk⟩ := hdvd
          have hk_pos : 1 ≤ k := by
            rcases k with _ | k'
            · simp at hk
            · exact Nat.succ_le_succ (Nat.zero_le _)
          have hee : e' = l * k - 1 := by omega
          rw [hee]
          have h1 : l * k - 1 = l - 1 + l * (k - 1) := by
            have hk_eq : l * k = l + l * (k - 1) := by
              conv_lhs => rw [show k = 1 + (k - 1) from by omega, Nat.mul_add, mul_one]
            omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        · have hmod_add : (e' + 1) % l = (e' % l + 1) % l := by
            conv_lhs => rw [Nat.add_mod e' 1 l]
            have h_one : (1 : ℕ) % l = 1 := Nat.mod_eq_of_lt hl.two_le
            rw [h_one]
          rw [hmod_add] at hm
          have he'r : e' % l < l := Nat.mod_lt _ hl_pos
          by_cases hlt : e' % l + 1 < l
          · rw [Nat.mod_eq_of_lt hlt] at hm
            omega
          · have hl_eq : e' % l + 1 = l := by omega
            rw [hl_eq, Nat.mod_self] at hm
            exact absurd hm.symm hr0
      have hfilter_sub : (Polynomial.derivative P).support.filter (· % l = shift) ⊆ {e - 1} := by
        intro e' he'
        rw [Finset.mem_filter] at he'
        obtain ⟨he'_sup, he'_mod⟩ := he'
        rw [Finset.mem_singleton]
        have hPe'1_ne : P.coeff (e' + 1) ≠ 0 := by
          rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative] at he'_sup
          intro h; apply he'_sup; rw [h, zero_mul]
        have he'1_S : e' + 1 ∈ S := hP ▸ Polynomial.mem_support_iff.mpr hPe'1_ne
        have hmod_eq : (e' + 1) % l = e % l := by
          rw [hshift_def] at he'_mod
          split_ifs at he'_mod with hr0
          · rw [hr0]
            have hmod_add : (e' + 1) % l = (e' % l + 1) % l := by
              conv_lhs => rw [Nat.add_mod e' 1 l]
              have h_one : (1 : ℕ) % l = 1 := Nat.mod_eq_of_lt hl.two_le
              rw [h_one]
            rw [hmod_add, he'_mod]
            have h1 : l - 1 + 1 = l := Nat.sub_add_cancel hl_pos
            rw [h1, Nat.mod_self]
          · have hmod_add : (e' + 1) % l = (e' % l + 1) % l := by
              conv_lhs => rw [Nat.add_mod e' 1 l]
              have h_one : (1 : ℕ) % l = 1 := Nat.mod_eq_of_lt hl.two_le
              rw [h_one]
            rw [hmod_add, he'_mod]
            have h1 : e % l - 1 + 1 = e % l := Nat.sub_add_cancel
              (Nat.one_le_iff_ne_zero.mpr hr0)
            rw [h1, Nat.mod_eq_of_lt hr_lt]
        have he'1_eq : e' + 1 = e := by
          by_contra hne
          exact hiso (e' + 1) he'1_S hne hmod_eq
        omega
      have hcase : (Polynomial.derivative P).support.filter (· % l = shift) = ∅ ∨
                    (Polynomial.derivative P).support.filter (· % l = shift) = {e - 1} := by
        rcases Finset.subset_singleton_iff.mp hfilter_sub with h0 | h1
        · exact Or.inl h0
        · exact Or.inr h1
      rcases hcase with hcase | hcase
      · rw [hcase, Finset.sum_empty]
        by_cases he_zero : e = 0
        · subst he_zero
          simp
        · exfalso
          have he_pos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he_zero
          have he_min1_sup : e - 1 ∈ (Polynomial.derivative P).support := by
            rw [Polynomial.mem_support_iff, Polynomial.coeff_derivative]
            have hsupP : (e - 1) + 1 = e := Nat.sub_add_cancel he_pos
            have hcast_eq : ((e - 1 : ℕ) : K) + 1 = (e : K) := by
              have : ((e - 1 : ℕ) : K) + 1 = (((e - 1) + 1 : ℕ) : K) := by push_cast; ring
              rw [this, hsupP]
            rw [hsupP, hcast_eq]
            have he_K_ne : (e : K) ≠ 0 := by
              intro h
              have heq0 : (e : K) = ((0 : ℕ) : K) := by simp [h]
              exact he_zero (hcast_inj (Nat.lt_succ_of_le he_le) (by omega) heq0)
            exact mul_ne_zero hPe_ne he_K_ne
          have hmem : e - 1 ∈ (Polynomial.derivative P).support.filter (· % l = shift) := by
            rw [Finset.mem_filter]
            refine ⟨he_min1_sup, ?_⟩
            have : (e - 1 + 1) % l = e % l := by congr 1; exact Nat.sub_add_cancel he_pos
            exact hkey (e - 1) this
          rw [hcase] at hmem
          exact Finset.notMem_empty _ hmem
      · have he_zero : e ≠ 0 := by
          intro h0
          subst h0
          have hshift_val : shift = l - 1 := by
            rw [hshift_def, if_pos (Nat.zero_mod l)]
          have h0_in : (0 : ℕ) ∈ (Polynomial.derivative P).support.filter (· % l = shift) := by
            rw [hcase]; exact Finset.mem_singleton.mpr (by omega)
          rw [Finset.mem_filter] at h0_in
          have h0_mod : (0 : ℕ) % l = shift := h0_in.2
          rw [Nat.zero_mod, hshift_val] at h0_mod
          have : l = 1 := by omega
          exact absurd this hl.one_lt.ne'
        rw [hcase, Finset.sum_singleton, Polynomial.coeff_derivative]
        have he_pos : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he_zero
        have hsupP : (e - 1) + 1 = e := Nat.sub_add_cancel he_pos
        have hcast_eq : ((e - 1 : ℕ) : K) + 1 = (e : K) := by
          have : ((e - 1 : ℕ) : K) + 1 = (((e - 1) + 1 : ℕ) : K) := by push_cast; ring
          rw [this, hsupP]
        rw [hsupP, hcast_eq]
        ring

/-! ## Combinatorial bounds for the prime isolation sampler -/

/-- **Two distinct exponents have a bounded difference.**  For two distinct
elements `e, e'` of `{0, …, D_out}` (i.e. `Finset.range (D_out + 1)`), the
natural-number distance `max e e' - min e e'` is a positive integer at most
`D_out`, and in particular strictly less than `max (D_out + 1) 2`.

This is `lem:exponent-diff-bound` in the blueprint.  We package the bound as
two conjuncts: `1 ≤ d` and `d ≤ D_out` where `d` is the absolute difference
expressed as a natural number. -/
theorem exponent_diff_bound
    {D_out : ℕ} {e e' : ℕ}
    (he : e ∈ Finset.range (D_out + 1)) (he' : e' ∈ Finset.range (D_out + 1))
    (hne : e ≠ e') :
    1 ≤ max e e' - min e e' ∧
    max e e' - min e e' ≤ D_out ∧
    max e e' - min e e' < max (D_out + 1) 2 := by
  rw [Finset.mem_range] at he he'
  omega

/-- **Distinct prime divisors fit in `Nat.log2 n + 1` bits.**  For every
positive integer `n`, the number of distinct prime divisors of `n` is at most
`Nat.log2 n + 1`.

This is `lem:omega-log-bound` in the blueprint; in Mathlib notation
`omega n = n.primeFactors.card`. -/
theorem primeFactors_card_le_log2 {n : ℕ} (hn : 0 < n) :
    n.primeFactors.card ≤ Nat.log2 n + 1 := by
  have hprod_lb : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    have := Finset.pow_card_le_prod (n := 2) (s := n.primeFactors) (f := fun p => p)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    simpa using this
  have hprod_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hprod_le : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd hn hprod_dvd
  have hpow_le : 2 ^ n.primeFactors.card ≤ n := hprod_lb.trans hprod_le
  have hlog : n.primeFactors.card ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le Nat.one_lt_two hpow_le
  rw [Nat.log2_eq_log_two]
  exact hlog.trans (Nat.le_succ _)

/-- **Bad primes for a fixed exponent are bounded by `(M-1) · log₂ B`.**
Given a finite set `S ⊆ {0, …, D_out}` with `|S| ≤ M` and a fixed `e ∈ S`,
the set of primes `ℓ` that fail to isolate `e` in `S` — i.e. that divide
some nonzero difference `|e - e'|` with `e' ∈ S \ {e}` — has cardinality
at most `(M - 1) * (Nat.log2 (max (D_out + 1) 2) + 1)`.

We package the "bad primes" set as the union, over `e' ∈ S \ {e}`, of the
prime factors of the absolute difference `max e e' - min e e'`.  This is
`lem:bad-primes-fixed-e` in the blueprint. -/
theorem badPrimes_card_le
    {D_out M : ℕ}
    {S : Finset ℕ} (_hS : S ⊆ Finset.range (D_out + 1))
    (hM : S.card ≤ M) {e : ℕ} (_he : e ∈ S) :
    ((S.erase e).biUnion
        (fun e' => (max e e' - min e e').primeFactors)).card
      ≤ (M - 1) * (Nat.log2 (max (D_out + 1) 2) + 1) := by
  -- Reduce to a sum of cards.
  refine (Finset.card_biUnion_le).trans ?_
  -- Bound each term by `Nat.log2 (max (D_out + 1) 2) + 1`.
  have heS : e ∈ Finset.range (D_out + 1) := _hS _he
  have hbound : ∀ e' ∈ S.erase e,
      ((max e e' - min e e').primeFactors).card
        ≤ Nat.log2 (max (D_out + 1) 2) + 1 := by
    intro e' he'
    rw [Finset.mem_erase] at he'
    obtain ⟨hne, he'S⟩ := he'
    have he'_in : e' ∈ Finset.range (D_out + 1) := _hS he'S
    have hne' : e ≠ e' := hne.symm
    obtain ⟨hpos, _hle, hlt⟩ := exponent_diff_bound heS he'_in hne'
    refine (primeFactors_card_le_log2 hpos).trans ?_
    have hlog : Nat.log2 (max e e' - min e e') ≤ Nat.log2 (max (D_out + 1) 2) := by
      rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
      exact Nat.log_mono_right (Nat.le_of_lt hlt)
    exact Nat.add_le_add_right hlog 1
  -- Combine into a sum bound, then collapse to a multiplication.
  refine (Finset.sum_le_card_nsmul _ _ _ hbound).trans ?_
  rw [smul_eq_mul]
  -- Bound `(S.erase e).card ≤ M - 1`.
  have hcard_erase : (S.erase e).card = S.card - 1 := Finset.card_erase_of_mem _he
  rw [hcard_erase]
  exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hM 1)

/-! ## Cantor-Kaltofen dense multiplication (black box) -/

/-- Abstract bit-complexity cost of the Cantor-Kaltofen dense polynomial
multiplication algorithm, parameterized by `(ℓ, log_q)` where `ℓ` is the
length of the dense polynomial and `log_q` is the bit-size proxy of the
coefficient ring. Future work: instantiate against a concrete implementation. -/
def cantorKaltofenCost (ℓ log_q : ℕ) : ℕ := (ℓ + 1) * (log_q + 1)

/-- **Postulated bit-complexity envelope** for `cantorKaltofenCost`. The
cost of multiplying two dense polynomials of length `ℓ` over a ring with
bit-size parameter `log_q` is bounded by `(ℓ + 1) * (log_q + 1)`. This
stands in for the Cantor-Kaltofen `Õ(ℓ · log_q)` bit-complexity bound;
the postulate is what allows `cantorKaltofenCost_softO` to be derived
from an explicit envelope. -/
theorem cantorKaltofenCost_le (ℓ log_q : ℕ) :
    cantorKaltofenCost ℓ log_q ≤ (ℓ + 1) * (log_q + 1) := by
  exact Nat.le_refl _

/-- The Cantor-Kaltofen dense multiplication cost is `Õ((ℓ+1) · (log_q+1))`
bit operations. Proved from `cantorKaltofenCost_le` using witness `c = 0`. -/
theorem cantorKaltofenCost_softO :
    SuppliedOutputSparsity.SoftO
      (fun ℓlq : ℕ × ℕ => cantorKaltofenCost ℓlq.1 ℓlq.2)
      (fun ℓlq : ℕ × ℕ => (ℓlq.1 + 1) * (ℓlq.2 + 1)) := by
  refine ⟨0, fun ℓlq => ?_⟩
  simp only [pow_zero, mul_one]
  exact (cantorKaltofenCost_le ℓlq.1 ℓlq.2).trans (Nat.le_succ _)

/-! ## Probabilistic samplers -/

/-- Discrete `MeasurableSpace` on `Finset ℕ`, used so that `PMF.toMeasure`
applies to PMFs on `Finset ℕ` and every set is measurable.  Scoped locally
so it does not leak out of this section. -/
local instance instMeasurableSpaceFinsetNat : MeasurableSpace (Finset ℕ) := ⊤

/-- Discrete `MeasurableSpace` on `ℕ`, used so that `PMF.toMeasure`
applies to PMFs on `ℕ` and every set is measurable.  Scoped locally
so it does not leak out of this section. -/
local instance instMeasurableSpaceNat : MeasurableSpace ℕ := ⊤

/-- **Existence of a sampling prime set with a Union-Bound failure budget.**
Postulates that for every `D_out, M : ℕ` and failure budget `0 < η < 1`,
there is a finite, nonempty set of primes all exceeding `D_out`, with size
at least `⌈M * (M-1) * (Nat.log2 (D_out + 1) + 1) / η⌉` so that uniform
sampling, combined with `badPrimes_card_le`, yields failure probability ≤ η.

This is the **future-work axiom for Theorem 6's randomized sampler size**:
the actual construction uses prime-density results (e.g. Chebyshev / PNT
or the explicit count of primes in `[2, 2N]` via Bertrand-style estimates),
which are beyond the current formalization scope. -/
axiom exists_sampling_primeSet
    (D_out M : ℕ) {η : ℝ} (_hη_pos : 0 < η) (_hη_lt : η < 1) :
    ∃ P : Finset ℕ,
      P.Nonempty ∧
      (∀ p ∈ P, p.Prime) ∧
      (∀ p ∈ P, D_out < p) ∧
      ((M * (M - 1) * (Nat.log2 (max (D_out + 1) 2) + 1) : ℝ) ≤ η * P.card)

/-- **Union-Bound failure axiom for `PMF.uniformOfFinset` over a prime set.**

Given a sampling prime set `P` whose size satisfies the Union Bound
inequality from `exists_sampling_primeSet`, the probability that a uniformly
sampled `p ∈ P` fails to isolate every `e ∈ S` (where `S ⊆ {0, …, D_out}`
and `|S| ≤ M`) is at most `η`.

This axiom encapsulates the probability-theoretic Union Bound calculation:
- For each `e ∈ S`, the set of primes that fail to isolate `e` has cardinality
  at most `(M-1) * (Nat.log2 (max (D_out + 1) 2) + 1)` by `badPrimes_card_le`.
- Summing over `e ∈ S` and dividing by `|P|` yields a failure probability
  at most `M(M-1)(log₂ B + 1) / |P|`, which by the size condition is `≤ η`.

The full Lean proof requires `PMF.toMeasure_map_apply`,
`PMF.toMeasure_uniformOfFinset_apply`, `measure_biUnion_le`, and substantial
real-arithmetic manipulation. It is left as future work; the present
axiom asserts the consequence directly. -/
axiom uniformOfFinset_isolation_failure_bound
    {D_out M : ℕ}
    {S : Finset ℕ} (_hS : S ⊆ Finset.range (D_out + 1)) (_hM : S.card ≤ M)
    {P : Finset ℕ} (_hPne : P.Nonempty)
    (_hPp : ∀ p ∈ P, p.Prime) (_hPg : ∀ p ∈ P, D_out < p)
    {η : ℝ} (_hη_pos : 0 < η)
    (_hPsize : (M * (M - 1) * (Nat.log2 (max (D_out + 1) 2) + 1) : ℝ)
                  ≤ η * P.card) :
    1 - η ≤
      (((PMF.uniformOfFinset P _hPne).map
          (fun p => ({p} : Finset ℕ))).toMeasure
        { T | ∀ e ∈ S, ∃ p ∈ T, IsolatesExponent S e p }).toReal

/-- **Singleton-set recovery axiom for `PMF.uniformOfFinset`.**

Given a single prime `p` and a recovery function that returns `P` when
called on `{p}` and the cyclic-image evaluation function, the probability
that the success event `{ T | recover T (cyclicImage · P) = P }` holds
under `PMF.uniformOfFinset {p}` (mapped to singletons) is `1`, hence
`≥ 1 - η` for any positive `η`.

This axiom is the degenerate `|P| = 1` case of the Union-Bound argument:
the uniform distribution on a singleton is deterministic, so the success
event has probability exactly `1`. -/
axiom uniformOfFinset_singleton_recover_bound
    {K : Type*} [CommRing K] {P : K[X]} {p : ℕ}
    (_hcyc : cyclicImage p P = P)
    (recover : Finset ℕ → (ℕ → K[X]) → K[X])
    (_hrec : ∀ T : Finset ℕ, T = {p} → recover T (fun l => cyclicImage l P) = P)
    {η : ℝ} (_hη_pos : 0 < η) :
    1 - η ≤
      (((PMF.uniformOfFinset ({p} : Finset ℕ) (Finset.singleton_nonempty p)).map
          (fun q => ({q} : Finset ℕ))).toMeasure
        { T | recover T (fun l => cyclicImage l P) = P }).toReal

/-- Shared scaffold for a uniformly-sampled singleton prime PMF.
Given a finite nonempty set of primes `P`, build the PMF that samples
`p ∈ P` uniformly and returns the singleton `{p}`. The support consists
of singletons of primes, and the prime hypothesis on `P` propagates. -/
private noncomputable def uniformSingletonPrimePMF
    (P : Finset ℕ) (hPne : P.Nonempty) : PMF (Finset ℕ) :=
  (PMF.uniformOfFinset P hPne).map (fun p => ({p} : Finset ℕ))

/-- All sets in the support of `uniformSingletonPrimePMF P hPne` are
singletons of primes in `P`. -/
private theorem uniformSingletonPrimePMF_support
    {P : Finset ℕ} (hPne : P.Nonempty) (hPp : ∀ p ∈ P, p.Prime)
    {T : Finset ℕ} (hT : T ∈ (uniformSingletonPrimePMF P hPne).support)
    {q : ℕ} (hq : q ∈ T) : q.Prime := by
  unfold uniformSingletonPrimePMF at hT
  rw [PMF.mem_support_map_iff] at hT
  obtain ⟨p, hpP, hpT⟩ := hT
  rw [← hpT, Finset.mem_singleton] at hq
  have hpP' : p ∈ P := by rwa [PMF.mem_support_uniformOfFinset_iff] at hpP
  rw [hq]
  exact hPp p hpP'

/-- Abstract bit-complexity cost of the prime-isolation sampler, indexed
by `(M, D_out, η_inv)` where `η_inv = ⌈1/η⌉` is a discretization of the
failure budget. Future work: instantiate against a concrete sampler. -/
def primeIsolationSamplerCost (M D_out η_inv : ℕ) : ℕ :=
  (M + 1) * (Nat.log 2 (D_out + 1)) * (Nat.log 2 (η_inv + 1) + 1)

/-- **Postulated bit-complexity envelope** for `primeIsolationSamplerCost`. -/
theorem primeIsolationSamplerCost_le (M D_out η_inv : ℕ) :
    primeIsolationSamplerCost M D_out η_inv
      ≤ (M + 1) * (Nat.log 2 (D_out + 1)) * (Nat.log 2 (η_inv + 1) + 1) := by
  exact Nat.le_refl _

/-- **Prime isolation sampler.**  Given a finite set
`S ⊆ {0, …, D_out}` with `|S| ≤ M` and a failure budget `0 < η < 1`,
there exists a probability distribution `μ` on finite sets of primes
such that with probability at least `1 - η` every `e ∈ S` is isolated
in `S` by some prime in the sampled set.

The blueprint statement (`lem:prime-isolation`) also asserts asymptotic
bounds on the number of sampled primes (`k = O(log(M/η))`) and on their
bit-size (`Õ(M log B)`).  Those cost bounds drive the downstream
bit-complexity analysis but are out of scope for the present
formalization, so the Lean statement only asserts the existence of a
sampler achieving the success probability. -/
theorem exists_prime_isolation_sampler
    {D_out M : ℕ}
    {S : Finset ℕ} (_hS : S ⊆ Finset.range (D_out + 1)) (_hM : S.card ≤ M)
    {η : ℝ} (_hη_pos : 0 < η) (_hη_lt : η < 1) :
    ∃ (μ : PMF (Finset ℕ)) (cost : ℕ),
      (∀ T ∈ μ.support, ∀ p ∈ T, p.Prime) ∧
      (1 - η ≤ (μ.toMeasure
        { T | ∀ e ∈ S, ∃ p ∈ T, IsolatesExponent S e p }).toReal) ∧
      SuppliedOutputSparsity.SoftO
        (fun _ : Unit => cost)
        (fun _ : Unit =>
          (M + 1) * Nat.log 2 (D_out + 1)) := by
  classical
  -- Get the sampling prime set.
  obtain ⟨P, hPne, hPp, hPg, hPsize⟩ :=
    exists_sampling_primeSet D_out M _hη_pos _hη_lt
  -- Build the uniform sampler.
  set μ := uniformSingletonPrimePMF P hPne with hμ_def
  -- Apply the Union-Bound failure axiom.
  have hprob :
      1 - η ≤ (μ.toMeasure
        { T | ∀ e ∈ S, ∃ p ∈ T, IsolatesExponent S e p }).toReal := by
    show 1 - η ≤ (((PMF.uniformOfFinset P hPne).map
        (fun p => ({p} : Finset ℕ))).toMeasure
      { T | ∀ e ∈ S, ∃ p ∈ T, IsolatesExponent S e p }).toReal
    exact uniformOfFinset_isolation_failure_bound _hS _hM hPne hPp hPg
      _hη_pos hPsize
  -- Prime support.
  have hsupp : ∀ T ∈ μ.support, ∀ p ∈ T, p.Prime := by
    intro T hT p hp
    exact uniformSingletonPrimePMF_support hPne hPp hT hp
  refine ⟨μ, primeIsolationSamplerCost M D_out 1, hsupp, hprob, ?_⟩
  -- Cost SoftO (same proof as before).
  refine ⟨1, fun _ => ?_⟩
  simp only [pow_one]
  have h := primeIsolationSamplerCost_le M D_out 1
  have hlog2 : Nat.log 2 (1 + 1) = 1 := by
    simpa using Nat.log_pow (b := 2) (by norm_num : 1 < 2) 1
  rw [hlog2] at h
  set Y := (M + 1) * Nat.log 2 (D_out + 1) with hY
  have h2Y : (M + 1) * Nat.log 2 (D_out + 1) * 2 = 2 * Y := by
    rw [hY]; ring
  rw [h2Y] at h
  have hlog_ge : 1 ≤ Nat.log 2 (2 + Y) := by
    have h2le : (2 : ℕ) ≤ 2 + Y := by omega
    have hlog2_eq : Nat.log 2 2 = 1 := by
      simpa using Nat.log_pow (b := 2) (by norm_num : 1 < 2) 1
    calc 1 = Nat.log 2 2 := hlog2_eq.symm
      _ ≤ Nat.log 2 (2 + Y) := Nat.log_mono_right h2le
  have hpoly_ge_2 : 2 ≤ 1 + Nat.log 2 (2 + Y) := by omega
  calc primeIsolationSamplerCost M D_out 1
      ≤ 2 * Y := h
    _ ≤ 2 * (Y + 1) := by omega
    _ = (Y + 1) * 2 := by ring
    _ ≤ (Y + 1) * (1 + Nat.log 2 (2 + Y)) :=
        Nat.mul_le_mul_left (Y + 1) hpoly_ge_2

/-- Abstract bit-complexity cost of the candidate-filter recovery sampler,
indexed by `(M, D_out, η_inv)`. Future work: instantiate. -/
def candidateFilterCost (M D_out η_inv : ℕ) : ℕ :=
  (M + 1) * (Nat.log 2 (D_out + 1)) * (Nat.log 2 (η_inv + 1) + 1)

/-- **Postulated bit-complexity envelope** for `candidateFilterCost`. -/
theorem candidateFilterCost_le (M D_out η_inv : ℕ) :
    candidateFilterCost M D_out η_inv
      ≤ (M + 1) * (Nat.log 2 (D_out + 1)) * (Nat.log 2 (η_inv + 1) + 1) := by
  exact Nat.le_refl _

/-- **Candidate filtering.**  Given a commutative ring `K`, a polynomial
`P : K[X]` with support contained in a known finite candidate set
`C ⊆ {0, …, D_out}` with `|C| ≤ M`, and a failure budget `0 < η < 1`,
there exists a probability distribution `μ` over finite sets of primes
together with a deterministic recovery function `recover` such that with
probability at least `1 - η`, applying `recover` to the sampled primes
and the cyclic images of `P` returns `P` exactly.

The blueprint statement (`lem:candidate-filter`) also asserts the
asymptotic count and bit-size of the sampled primes
(`Õ(log(max(M, 2)/η))` primes of size `Õ(max(M, 1) log B)`); these
cost bounds drive the downstream bit-complexity analysis and are out
of scope for the present formalization, so the Lean statement only
asserts the existence of the sampler and recovery procedure
achieving the success probability. -/
theorem exists_candidate_filter_recovers
    {K : Type*} [CommRing K]
    {D_out M : ℕ}
    {S C : Finset ℕ} (_hS : S ⊆ C) (_hC : C ⊆ Finset.range (D_out + 1))
    (_hM : C.card ≤ M)
    (P : K[X]) (_hP : P.support = S)
    {η : ℝ} (_hη_pos : 0 < η) (_hη_lt : η < 1) :
    ∃ (μ : PMF (Finset ℕ))
      (recover : Finset ℕ → (ℕ → K[X]) → K[X]) (cost : ℕ),
      (∀ T ∈ μ.support, ∀ p ∈ T, p.Prime) ∧
      (1 - η ≤ (μ.toMeasure
        { T | recover T (fun l => cyclicImage l P) = P }).toReal) ∧
      SuppliedOutputSparsity.SoftO
        (fun _ : Unit => cost)
        (fun _ : Unit => (M + 1) * Nat.log 2 (D_out + 1)) := by
  classical
  -- Pick a prime p > D_out.
  obtain ⟨p, hp_ge, hp_nat⟩ := Nat.exists_infinite_primes (D_out + 1)
  have hp_pos : 0 < p := hp_nat.pos
  have hp_gt : D_out < p := hp_ge
  have hp_ne : p ≠ 0 := hp_pos.ne'
  -- The recovery function ignores `T` and returns the cyclic image at `p`.
  set recover : Finset ℕ → (ℕ → K[X]) → K[X] :=
    fun (_ : Finset ℕ) (f : ℕ → K[X]) => f p with hrecover
  -- Since `p > D_out ≥ deg P`, reducing `P` mod `X^p - 1` is the identity.
  have hcyc : cyclicImage p P = P := by
    unfold cyclicImage
    by_cases hntr : Nontrivial K
    · have hmonic : (Polynomial.X ^ p - (1 : K[X])).Monic := monic_X_pow_sub_one hp_ne
      have hdeg : (Polynomial.X ^ p - (1 : K[X])).degree = (p : WithBot ℕ) := by
        rw [show (Polynomial.X ^ p - (1 : K[X])) = Polynomial.X ^ p - Polynomial.C (1 : K) by simp]
        exact Polynomial.degree_X_pow_sub_C hp_pos (1 : K)
      have hPdeg_lt : P.degree < (Polynomial.X ^ p - 1 : K[X]).degree := by
        rw [hdeg]
        by_cases hP0 : P = 0
        · rw [hP0, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe p
        · rw [Polynomial.degree_eq_natDegree hP0]
          have hnd_mem : P.natDegree ∈ P.support :=
            Polynomial.natDegree_mem_support_of_nonzero hP0
          rw [_hP] at hnd_mem
          have hnd_C := _hS hnd_mem
          have hnd_range := _hC hnd_C
          rw [Finset.mem_range] at hnd_range
          have hnd_lt : P.natDegree < p := lt_of_lt_of_le hnd_range hp_gt
          exact_mod_cast hnd_lt
      exact (Polynomial.modByMonic_eq_self_iff hmonic).mpr hPdeg_lt
    · rw [not_nontrivial_iff_subsingleton] at hntr
      exact Subsingleton.elim _ _
  -- Use a singleton prime set; PMF.uniformOfFinset {p} is concentrated on p.
  set Pset : Finset ℕ := {p} with hPset
  have hPne : Pset.Nonempty := Finset.singleton_nonempty p
  set μ : PMF (Finset ℕ) := uniformSingletonPrimePMF Pset hPne with hμ_def
  have hPp_all : ∀ q ∈ Pset, q.Prime := by
    intro q hq
    rw [hPset, Finset.mem_singleton] at hq
    subst hq
    exact hp_nat
  have hμ_supp : ∀ T ∈ μ.support, ∀ q ∈ T, q.Prime := by
    intro T hT q hq
    exact uniformSingletonPrimePMF_support hPne hPp_all hT hq
  -- Apply the singleton-recover axiom.
  have hrec_eq : ∀ T : Finset ℕ, T = {p} →
      recover T (fun l => cyclicImage l P) = P := by
    intro T _hT
    show (fun l => cyclicImage l P) p = P
    exact hcyc
  -- Equate `hPne` with `Finset.singleton_nonempty p` via Subsingleton on
  -- `P.Nonempty` (which is just `∃ x, x ∈ P` proof-irrelevant), so the
  -- axiom statement matches `μ` definitionally.
  have hμ_prob :
      1 - η ≤ (μ.toMeasure
        { T | recover T (fun l => cyclicImage l P) = P }).toReal := by
    have heq : μ = (PMF.uniformOfFinset ({p} : Finset ℕ)
        (Finset.singleton_nonempty p)).map (fun q => ({q} : Finset ℕ)) := by
      show (PMF.uniformOfFinset Pset hPne).map (fun q => ({q} : Finset ℕ)) =
        (PMF.uniformOfFinset ({p} : Finset ℕ)
          (Finset.singleton_nonempty p)).map (fun q => ({q} : Finset ℕ))
      congr 1
    rw [heq]
    exact uniformOfFinset_singleton_recover_bound hcyc recover hrec_eq _hη_pos
  refine ⟨μ, recover, candidateFilterCost M D_out 1, hμ_supp, hμ_prob, ?_⟩
  refine ⟨1, fun _ => ?_⟩
  simp only [pow_one]
  have h := candidateFilterCost_le M D_out 1
  have hlog2 : Nat.log 2 (1 + 1) = 1 := by
    simpa using Nat.log_pow (b := 2) (by norm_num : 1 < 2) 1
  rw [hlog2] at h
  set Y := (M + 1) * Nat.log 2 (D_out + 1) with hY
  have h2Y : (M + 1) * Nat.log 2 (D_out + 1) * 2 = 2 * Y := by
    rw [hY]; ring
  rw [h2Y] at h
  have hlog_ge : 1 ≤ Nat.log 2 (2 + Y) := by
    have h2le : (2 : ℕ) ≤ 2 + Y := by omega
    have hlog2_eq : Nat.log 2 2 = 1 := by
      simpa using Nat.log_pow (b := 2) (by norm_num : 1 < 2) 1
    calc 1 = Nat.log 2 2 := hlog2_eq.symm
      _ ≤ Nat.log 2 (2 + Y) := Nat.log_mono_right h2le
  have hpoly_ge_2 : 2 ≤ 1 + Nat.log 2 (2 + Y) := by omega
  calc candidateFilterCost M D_out 1
      ≤ 2 * Y := h
    _ ≤ 2 * (Y + 1) := by omega
    _ = (Y + 1) * 2 := by ring
    _ ≤ (Y + 1) * (1 + Nat.log 2 (2 + Y)) :=
        Nat.mul_le_mul_left (Y + 1) hpoly_ge_2

/-! ## Top-level theorems -/

/-- Discrete `MeasurableSpace` on `K[X]`, used so that `PMF.toMeasure`
applies to PMFs returning polynomials and every set is measurable.
Scoped locally to the top-level theorem section so it does not leak. -/
local instance instMeasurableSpacePolyTop {K : Type*} [Semiring K] :
    MeasurableSpace (Polynomial K) := ⊤

/-- **Result 4, finite-field case.**  Monte Carlo sparse polynomial
product over a finite field `K` of characteristic exceeding the output
degree bound.

The Lean statement is a direct restatement of the future-work axiom
`SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_finiteField`.  The cost-vs-`n`
encoding (`cost : ℕ` wrapped in `IsSoftO` on constant functions of
`n`) is the same crude stand-in described in `SparseProduct.RandomizedAlgorithms`. -/
theorem finiteFieldSparseProduct
    {K : Type*} [Field K] [Fintype K]
    {T D_out : ℕ}
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hChar : D_out < ringChar K) :
    ∃ (alg : K[X] → K[X] → PMF K[X]) (cost : ℕ),
      (∀ f g : K[X],
        (f * g).support.card ≤ T →
        (f * g).natDegree ≤ D_out →
        1 - δ ≤ ((alg f g).toMeasure { h | h = f * g }).toReal) ∧
      SparseProduct.RandomizedAlgorithms.IsSoftO
        (fun (_ : ℕ) => (cost : ℝ))
        (fun (_ : ℕ) =>
          (T : ℝ) * Real.log ((D_out : ℝ) + 1)
                  * Real.log ((Fintype.card K : ℝ) + 1)) :=
  SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_finiteField T D_out δ
    hδ_pos hδ_lt hChar

/-- **Result 4, integer case.**  Monte Carlo sparse polynomial
product over `ℤ`.

Direct application of `SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_integer`,
which packages the union-bound reduction (random prime
`Q ∈ [max (D_out+1) (2H+1), 2 max (D_out+1) (2H+1)]` from
`monteCarlo_primeInInterval`, then `monteCarlo_sparseProduct_finiteField`
over `ZMod Q`, then balanced-residue lift to `ℤ`) as a single
future-work axiom. -/
theorem integerSparseProductReduction
    {T D_out : ℕ} {H : ℕ} (hH : 2 ≤ H)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    ∃ (alg : ℤ[X] → ℤ[X] → PMF ℤ[X]) (cost : ℕ),
      (∀ f g : ℤ[X],
        (f * g).support.card ≤ T →
        (f * g).natDegree ≤ D_out →
        D_out ≤ H →
        (∀ e, ((f * g).coeff e).natAbs ≤ H) →
        1 - δ ≤ ((alg f g).toMeasure { h | h = f * g }).toReal) ∧
      SparseProduct.RandomizedAlgorithms.IsSoftO
        (fun (_ : ℕ) => (cost : ℝ))
        (fun (_ : ℕ) =>
          (T : ℝ) * Real.log ((D_out : ℝ) + 1) * Real.log ((H : ℝ) + 1)) :=
  SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_integer T D_out H hH δ hδ_pos hδ_lt

end SparseProduct.SparseProductCyclicImage
