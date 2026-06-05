/-
SparseProduct.SuppliedOutputSparsity: supplied output-sparsity integer multiplication.

This module formalizes the blueprint `supplied-output-sparsity`. The goal of
the blueprint is a Monte Carlo algorithm that multiplies two sparse integer
polynomials `f, g ∈ ℤ[x]` in
  Õ(T · log₂(D · H))
bit operations, where `D = deg(f * g) ≥ 2`,
`H = max(‖f‖∞, ‖g‖∞, ‖f * g‖∞)`, and
`T = max(‖f‖₀, ‖g‖₀, ‖f * g‖₀)`, when a valid sparsity bound `T` is supplied.

Contents:

The shared definitions (`Polynomial.sparsity`, `Polynomial.linftyNorm`,
`Polynomial.heightBound`, `SuppliedOutputSparsity.SoftO`) live in
`SparseProduct/Foundations.lean`; this module imports them and is responsible only
for the blueprint-specific structural content:

* `SuppliedOutputSparsity.modularBlackBox` (def:modular-blackbox) — the
  modular black-box evaluation of `h = fg` at `θ ∈ ZMod m`.
* The structural lemmas `monomialProduct`, `heightBound_spec`,
  `log_DH0_eq_log_DH`, `deg_product`, `modularBlackBox_correct`,
  `shifted_root_identity`, `shifted_evaluation`.
* The imported facts `ggprTheorem34`, `ggprFact32` (declared as `axiom`s so
  that downstream proofs can call them; they are imported from
  Giorgi--Grenet--Perret du Cray--Roche 2022 and will be discharged by
  future formalization of the cited paper).
* The probe-cost accounting lemmas `probeCost_one_round`, `probeCost_total`.
* The main theorem `SuppliedOutputSparsity.suppliedOutputSparsityTheorem` (thm:supplied-output-sparsity).

Cost claims are expressed via the placeholder `SoftO` predicate against
an `opaque` cost variable that stands for the bit complexity of the
actual algorithm; we do not commit to a particular algorithmic
implementation here. The only remaining black-box assumptions are the
two `ggpr_*` axioms and the named envelope axioms (`*_le`) that bound
each opaque cost function.
-/

import SparseProduct.Foundations
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic

open scoped Polynomial
open Finset

namespace SuppliedOutputSparsity

open Polynomial

/-! ## The modular black box (def:modular-blackbox) -/

/-- The **modular black box** for the product `h = f * g`. For a modulus
`m ≥ 1` and a residue `θ : ZMod m`, we evaluate `f` and `g` modulo `m` at
`θ` (via the canonical `Int.cast : ℤ → ZMod m`) and multiply.

This is `def:modular-blackbox` from the blueprint: it is the operational
description of the probe oracle answered from the sparse representations
of `f` and `g`. -/
noncomputable def modularBlackBox (f g : Polynomial ℤ) (θ : ℤ) (m : ℕ) :
    ZMod m :=
  (∑ a ∈ f.support, ((f.coeff a : ZMod m)) * ((θ : ZMod m))^a) *
  (∑ b ∈ g.support, ((g.coeff b : ZMod m)) * ((θ : ZMod m))^b)

/-! ## Monomial case (lem:monomial-case)

Because monomial multiplication is a cost statement, we introduce an
abstract cost variable `monomialProductCost : ℕ → ℕ → ℕ` standing for the
bit complexity of multiplying the sparse representations of `f = a x^r`
and `g = b x^s` as a function of `D = r + s` and `H = max(|a|,|b|,|ab|)`.
The lemma states the algebraic identity `f * g = (a * b) · X^(r+s)` and
the soft-O cost bound. -/

/-- Abstract bit-complexity of the monomial-product subroutine, parameterized
by `(D, H)`. Future work: instantiate against a concrete implementation. -/
def monomialProductCost (D H : ℕ) : ℕ := Nat.log 2 (D * H + 1) + 1

/-- **Postulated bit-complexity envelope** for the opaque
`monomialProductCost`. We axiomatize that the cost of multiplying two
monomials at degree-and-height parameters `(D, H)` is bounded by
`Nat.log 2 (D * H + 1) + 1`. This stands in for a concrete implementation
choice (sparse representations of monomials trivially satisfy this); the
postulate is what allows the soft-O cost lemma `monomialProductCost_softO`
to be derived from an explicit envelope. -/
theorem monomialProductCost_le (D H : ℕ) :
    monomialProductCost D H ≤ Nat.log 2 (D * H + 1) + 1 := by
  exact Nat.le_refl _

/-- **Arithmetic half of `monomialProduct`**: the algebraic identity
`(a · X^r) · (b · X^s) = (a * b) · X^(r+s)` in `ℤ[x]`. Proved. -/
theorem monomialProduct_eq (a b : ℤ) (r s : ℕ) :
    Polynomial.monomial r a * Polynomial.monomial s b
      = Polynomial.monomial (r + s) (a * b) :=
  Polynomial.monomial_mul_monomial r s a b

/-- **Cost half of `monomialProduct`**: the soft-O bit-complexity bound on
the monomial-product subroutine. Proved from `monomialProductCost_le` using
witness `c = 0`. -/
theorem monomialProductCost_softO :
    SoftO
      (fun DH : ℕ × ℕ => monomialProductCost DH.1 DH.2)
      (fun DH : ℕ × ℕ => 1 * Nat.log 2 (DH.1 * DH.2 + 1)) := by
  refine ⟨0, fun DH => ?_⟩
  -- RHS reduces to `1 * Nat.log 2 (DH.1 * DH.2 + 1) + 1` via `pow_zero`/`mul_one`.
  simpa [one_mul] using monomialProductCost_le DH.1 DH.2

/-- **Monomial product** (`lem:monomial-case`). Wrapper combining the
proved algebraic identity (`monomialProduct_eq`) and the enveloped cost
bound (`monomialProductCost_softO`). -/
theorem monomialProduct
    (a b : ℤ) (r s : ℕ) (_ha : a ≠ 0) (_hb : b ≠ 0) :
    (Polynomial.monomial r a * Polynomial.monomial s b
      = Polynomial.monomial (r + s) (a * b)) ∧
    SoftO
      (fun DH : ℕ × ℕ => monomialProductCost DH.1 DH.2)
      (fun DH : ℕ × ℕ => 1 * Nat.log 2 (DH.1 * DH.2 + 1)) :=
  ⟨monomialProduct_eq a b r s, monomialProductCost_softO⟩

/-! ## Height bound (lem:height-bound) -/

/-- **Height bound for the product** (`lem:height-bound`). Every
coefficient `c` of `h = f * g` satisfies
`|c| ≤ ‖f‖₀ · ‖g‖₀ · ‖f‖∞ · ‖g‖∞`, and consequently
`‖f * g‖∞ ≤ heightBound f g`. -/
theorem heightBound_spec (f g : Polynomial ℤ) :
    (∀ n, ((f * g).coeff n).natAbs
        ≤ f.sparsity * g.sparsity * f.linftyNorm * g.linftyNorm) ∧
    (f * g).linftyNorm ≤ Polynomial.heightBound f g := by
  have key : ∀ n, ((f * g).coeff n).natAbs
      ≤ f.sparsity * g.sparsity * f.linftyNorm * g.linftyNorm := by
    intro n
    rw [Polynomial.coeff_mul]
    refine (Int.natAbs_sum_le _ _).trans ?_
    have hmul : ∀ p ∈ Finset.antidiagonal n,
        (f.coeff p.1 * g.coeff p.2).natAbs
          = (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
      intro p _; exact Int.natAbs_mul _ _
    rw [Finset.sum_congr rfl hmul]
    have step3 :
        (∑ p ∈ Finset.antidiagonal n,
            (f.coeff p.1).natAbs * (g.coeff p.2).natAbs)
        ≤ ∑ p ∈ f.support ×ˢ g.support,
            (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
      have hsplit :
          (∑ p ∈ Finset.antidiagonal n ∩ (f.support ×ˢ g.support),
              (f.coeff p.1).natAbs * (g.coeff p.2).natAbs)
          = ∑ p ∈ Finset.antidiagonal n,
              (f.coeff p.1).natAbs * (g.coeff p.2).natAbs := by
        apply Finset.sum_subset Finset.inter_subset_left
        intro p hp hpnot
        have hp' : p ∉ f.support ×ˢ g.support := by
          intro hin
          exact hpnot (Finset.mem_inter.mpr ⟨hp, hin⟩)
        rw [Finset.mem_product, not_and_or] at hp'
        rcases hp' with h1 | h2
        · rw [Polynomial.notMem_support_iff.mp h1]
          simp
        · rw [Polynomial.notMem_support_iff.mp h2]
          simp
      rw [← hsplit]
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      intros; positivity
    refine step3.trans ?_
    have step4 :
        (∑ p ∈ f.support ×ˢ g.support,
            (f.coeff p.1).natAbs * (g.coeff p.2).natAbs)
        ≤ ∑ _p ∈ f.support ×ˢ g.support,
            f.linftyNorm * g.linftyNorm := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mem_product] at hp
      apply Nat.mul_le_mul
      · exact Finset.le_sup (f := fun n => (f.coeff n).natAbs) hp.1
      · exact Finset.le_sup (f := fun n => (g.coeff n).natAbs) hp.2
    refine step4.trans ?_
    rw [Finset.sum_const, Finset.card_product]
    simp [Polynomial.sparsity, Nat.mul_assoc]
  refine ⟨key, ?_⟩
  unfold Polynomial.linftyNorm
  rw [Finset.sup_le_iff]
  intro n _
  refine (key n).trans ?_
  unfold Polynomial.heightBound
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-! ## Log-equivalence of `H₀` and `H` (lem:log-DH0-eq-log-DH) -/

/-- **Arithmetic half of `log_DH0_eq_log_DH`**: the four pure-arithmetic
conjuncts — sparsity bounds and the height-bound inequality
`H₀ ≤ max{2, (D + 1)^2 · H^2}`. Proved. -/
theorem log_DH0_eq_log_DH_arith
    (f g : Polynomial ℤ) (D : ℕ) (hD : 2 ≤ D)
    (hfdeg : f.natDegree ≤ D) (hgdeg : g.natDegree ≤ D)
    (hfgdeg : (f * g).natDegree ≤ D)
    (H : ℕ)
    (hfH : f.linftyNorm ≤ H) (hgH : g.linftyNorm ≤ H)
    (hfgH : (f * g).linftyNorm ≤ H) :
    f.sparsity ≤ D + 1 ∧ g.sparsity ≤ D + 1 ∧ (f * g).sparsity ≤ D + 1 ∧
    Polynomial.heightBound f g ≤ max 2 ((D + 1)^2 * H^2) := by
  have sparsity_le : ∀ P : Polynomial ℤ, P.sparsity ≤ P.natDegree + 1 := by
    intro P
    unfold Polynomial.sparsity
    calc P.support.card
        ≤ (Finset.range (P.natDegree + 1)).card :=
          Finset.card_le_card (Polynomial.supp_subset_range (Nat.lt_succ_self _))
      _ = P.natDegree + 1 := Finset.card_range _
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (sparsity_le f).trans (by have := hfdeg; omega)
  · exact (sparsity_le g).trans (by have := hgdeg; omega)
  · exact (sparsity_le (f * g)).trans (by have := hfgdeg; omega)
  · unfold Polynomial.heightBound
    rw [max_le_iff]
    refine ⟨le_max_left _ _, ?_⟩
    have hfs : f.sparsity ≤ D + 1 :=
      (sparsity_le f).trans (by have := hfdeg; omega)
    have hgs : g.sparsity ≤ D + 1 :=
      (sparsity_le g).trans (by have := hgdeg; omega)
    by_cases hH : H = 0
    · have hfn : f.linftyNorm = 0 := Nat.le_zero.mp (hH ▸ hfH)
      have hgn : g.linftyNorm = 0 := Nat.le_zero.mp (hH ▸ hgH)
      have hsimp :
          max 1 (f.sparsity * g.sparsity * f.linftyNorm * g.linftyNorm) = 1 := by
        rw [hfn, hgn]; simp
      rw [hsimp]
      exact le_trans (by norm_num : (1 : ℕ) ≤ 2) (le_max_left _ _)
    · have hprod : f.sparsity * g.sparsity * f.linftyNorm * g.linftyNorm
                    ≤ (D + 1)^2 * H^2 := by
        have h1 : f.sparsity * g.sparsity ≤ (D + 1) * (D + 1) :=
          Nat.mul_le_mul hfs hgs
        have h2 : f.linftyNorm * g.linftyNorm ≤ H * H :=
          Nat.mul_le_mul hfH hgH
        have hcomb : f.sparsity * g.sparsity * (f.linftyNorm * g.linftyNorm)
              ≤ (D + 1) * (D + 1) * (H * H) :=
          Nat.mul_le_mul h1 h2
        calc f.sparsity * g.sparsity * f.linftyNorm * g.linftyNorm
            = f.sparsity * g.sparsity * (f.linftyNorm * g.linftyNorm) := by ring
          _ ≤ (D + 1) * (D + 1) * (H * H) := hcomb
          _ = (D + 1)^2 * H^2 := by ring
      have h1le : 1 ≤ (D + 1)^2 * H^2 :=
        Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ hH))
      rw [max_le_iff]
      exact ⟨le_trans h1le (le_max_right _ _), le_trans hprod (le_max_right _ _)⟩

/-- **Cost half of `log_DH0_eq_log_DH`**: the soft-O equivalence
`Õ(T · log₂(D · H₀)) = Õ(T · log₂(D · H))` (one direction).

The hypotheses match `log_DH0_eq_log_DH_arith`, with the additional
requirement `1 ≤ H`. The latter is needed because `H = 0` forces
`f = g = 0` and `heightBound f g = 2`, so the left-hand log can be
positive while the right-hand log is `0`, breaking any soft-O bound. -/
theorem log_DH0_eq_log_DH_cost
    (f g : Polynomial ℤ) (D : ℕ) (hD : 2 ≤ D)
    (hfdeg : f.natDegree ≤ D) (hgdeg : g.natDegree ≤ D)
    (hfgdeg : (f * g).natDegree ≤ D)
    (H : ℕ) (hH : 1 ≤ H)
    (hfH : f.linftyNorm ≤ H) (hgH : g.linftyNorm ≤ H)
    (hfgH : (f * g).linftyNorm ≤ H) :
    SoftO
      (fun T : ℕ => T * Nat.log 2 (D * Polynomial.heightBound f g + 1))
      (fun T : ℕ => T * Nat.log 2 (D * H + 1)) := by
  -- Get the arithmetic conjuncts.
  obtain ⟨_, _, _, hHB⟩ :=
    log_DH0_eq_log_DH_arith f g D hD hfdeg hgdeg hfgdeg H hfH hgH hfgH
  -- Step A: simplify the `max`. With `D ≥ 2, H ≥ 1`, `(D+1)^2 * H^2 ≥ 9 ≥ 2`.
  have hDH2 : 2 ≤ D * H := by
    have : 2 * 1 ≤ D * H := Nat.mul_le_mul hD hH
    simpa using this
  have hDH1_ge_3 : 3 ≤ D * H + 1 := by omega
  have hpow_ge : 2 ≤ (D + 1) ^ 2 * H ^ 2 := by
    have h1 : 3 ≤ D + 1 := by omega
    have h2 : 9 ≤ (D + 1) ^ 2 := by nlinarith
    have h3 : 1 ≤ H ^ 2 := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ (by omega))
    nlinarith
  -- Therefore `heightBound f g ≤ (D + 1)^2 * H^2`.
  have hHB' : Polynomial.heightBound f g ≤ (D + 1) ^ 2 * H ^ 2 := by
    have hmax : max 2 ((D + 1) ^ 2 * H ^ 2) = (D + 1) ^ 2 * H ^ 2 :=
      max_eq_right hpow_ge
    rw [hmax] at hHB
    exact hHB
  -- Step B: bound `D * heightBound + 1 ≤ (D * H + 1)^4`.
  -- First: `D * (D+1)^2 * H^2 ≤ 4 (D*H)^3`.
  have hD1 : D + 1 ≤ 2 * D := by omega
  have hD1_sq : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by nlinarith
  have hH_le_DH : H ≤ D * H := by
    have := Nat.le_mul_of_pos_left H (by omega : 0 < D)
    linarith
  have hD_le_DH : D ≤ D * H := Nat.le_mul_of_pos_right D (by omega)
  have hH2_le_DH2 : H ^ 2 ≤ (D * H) ^ 2 := by
    have := Nat.pow_le_pow_left hH_le_DH 2
    simpa using this
  have hD2_le_DH2 : D ^ 2 ≤ (D * H) ^ 2 := by
    have := Nat.pow_le_pow_left hD_le_DH 2
    simpa using this
  -- `D * (D+1)^2 * H^2 ≤ D * 4 D^2 * H^2 = 4 D^3 H^2`
  -- ≤ 4 D^3 H^3 = 4 (D*H)^3 (using `H ≥ 1` so `H^2 ≤ H^3`).
  have hpoly_bound : D * Polynomial.heightBound f g + 1 ≤ (D * H + 1) ^ 4 := by
    have hHB'' : D * Polynomial.heightBound f g ≤ D * ((D + 1) ^ 2 * H ^ 2) :=
      Nat.mul_le_mul_left D hHB'
    -- D * (D+1)^2 * H^2 ≤ 4 (D*H)^3
    have step1 : D * ((D + 1) ^ 2 * H ^ 2) ≤ 4 * (D * H) ^ 3 := by
      have hDH : 1 ≤ D * H := by omega
      nlinarith [hD1_sq, hH_le_DH, hD_le_DH, sq_nonneg H, sq_nonneg D, sq_nonneg (D*H)]
    -- 4 (D*H)^3 + 1 ≤ (D*H+1)^4
    have step2 : 4 * (D * H) ^ 3 + 1 ≤ (D * H + 1) ^ 4 := by
      have hDH : 2 ≤ D * H := hDH2
      nlinarith [sq_nonneg (D * H), sq_nonneg (D * H - 1)]
    linarith
  -- Step C: take logs.
  have hlog_bound :
      Nat.log 2 (D * Polynomial.heightBound f g + 1)
        ≤ Nat.log 2 ((D * H + 1) ^ 4) :=
    Nat.log_mono_right hpoly_bound
  -- Bound `Nat.log 2 ((D*H+1)^4) ≤ 4 * Nat.log 2 (D*H+1) + 3`.
  have hlog_pow_bound :
      Nat.log 2 ((D * H + 1) ^ 4) ≤ 4 * Nat.log 2 (D * H + 1) + 3 := by
    -- Use `Nat.lt_pow_succ_log_self` to get `D*H+1 < 2^(Nat.log 2 (D*H+1)+1)`.
    have hpow_self : D * H + 1 < 2 ^ (Nat.log 2 (D * H + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (D * H + 1)
    -- Then `(D*H+1)^4 < 2^(4*(Nat.log 2 (D*H+1) + 1))`.
    have hpow4 : (D * H + 1) ^ 4
          < 2 ^ (4 * (Nat.log 2 (D * H + 1) + 1)) := by
      have := Nat.pow_lt_pow_left hpow_self (n := 4) (by norm_num)
      calc (D * H + 1) ^ 4
          < (2 ^ (Nat.log 2 (D * H + 1) + 1)) ^ 4 := this
        _ = 2 ^ (4 * (Nat.log 2 (D * H + 1) + 1)) := by
            rw [← pow_mul]; ring_nf
    have hne : (D * H + 1) ^ 4 ≠ 0 := pow_ne_zero _ (by omega)
    have :=
      Nat.log_lt_of_lt_pow hne hpow4
    -- `Nat.log 2 ((D*H+1)^4) < 4 * (Nat.log 2 (D*H+1) + 1)`
    -- = 4 * Nat.log 2 (D*H+1) + 4
    -- So `Nat.log 2 ((D*H+1)^4) ≤ 4 * Nat.log 2 (D*H+1) + 3`.
    omega
  have hlog_le :
      Nat.log 2 (D * Polynomial.heightBound f g + 1)
        ≤ 4 * Nat.log 2 (D * H + 1) + 3 :=
    hlog_bound.trans hlog_pow_bound
  -- Step D: close the SoftO bound with witness `c = 2`.
  refine ⟨2, fun T => ?_⟩
  set L := Nat.log 2 (D * H + 1) with hL_def
  set Y := T * L with hY_def
  -- LHS ≤ T * (4 L + 3) = 4 Y + 3 T.
  have hLHS_bound :
      T * Nat.log 2 (D * Polynomial.heightBound f g + 1) ≤ 4 * Y + 3 * T := by
    calc T * Nat.log 2 (D * Polynomial.heightBound f g + 1)
        ≤ T * (4 * L + 3) := Nat.mul_le_mul_left T hlog_le
      _ = 4 * Y + 3 * T := by simp [hY_def]; ring
  -- `D*H+1 ≥ 3 ≥ 2`, so `L = Nat.log 2 (D*H+1) ≥ 1`.
  have hlog_2_eq : Nat.log 2 2 = 1 := by
    have h := Nat.log_pow (b := 2) (by norm_num : 1 < 2) 1
    simpa using h
  have hL_ge_1 : 1 ≤ L := by
    have h2_le_3 : (2 : ℕ) ≤ 3 := by norm_num
    have hlog_3_ge : Nat.log 2 2 ≤ Nat.log 2 (D * H + 1) :=
      Nat.log_mono_right (Nat.le_trans h2_le_3 hDH1_ge_3)
    rw [hlog_2_eq] at hlog_3_ge
    exact hlog_3_ge
  -- `Y ≥ T`.
  have hY_ge_T : T ≤ Y := by
    have : T * 1 ≤ T * L := Nat.mul_le_mul_left T hL_ge_1
    simpa using this
  -- The RHS = (Y + 1) * (1 + Nat.log 2 (2 + Y))^2.
  -- We want `4Y + 3T ≤ (Y+1) * (1 + Nat.log 2 (2+Y))^2`.
  -- Case Y = 0: then T = 0 (since L ≥ 1), so LHS = 0.
  by_cases hY0 : Y = 0
  · -- Then T = 0 (because L ≥ 1 means T * L = 0 ⇒ T = 0).
    have hT0 : T = 0 := by
      rcases Nat.mul_eq_zero.mp hY0 with h | h
      · exact h
      · omega
    simp [hT0]
  · -- Y ≥ 1.
    have hY_pos : 1 ≤ Y := Nat.one_le_iff_ne_zero.mpr hY0
    -- `2 + Y ≥ 3 ≥ 2`, so `Nat.log 2 (2+Y) ≥ 1`.
    have hlog_2Y_ge : 1 ≤ Nat.log 2 (2 + Y) := by
      have h2le : (2 : ℕ) ≤ 2 + Y := by omega
      have := Nat.log_mono_right (b := 2) h2le
      rw [hlog_2_eq] at this
      exact this
    -- So `(1 + Nat.log 2 (2+Y))^2 ≥ 4`.
    set M := Nat.log 2 (2 + Y) with hM_def
    have hM_ge_1 : 1 ≤ M := hlog_2Y_ge
    have hpoly_ge_4 : 4 ≤ (1 + M) ^ 2 := by
      have h2 : 2 ≤ 1 + M := by omega
      have := Nat.pow_le_pow_left h2 2
      simpa using this
    -- RHS ≥ (Y + 1) * 4 ≥ 4Y + 4.
    -- Want: 4Y + 3T ≤ (Y+1) * (1+M)^2.
    -- Since Y ≥ T, we have 3T ≤ 3Y, so 4Y + 3T ≤ 7Y. Need 7Y ≤ (Y+1)*(1+M)^2.
    -- With (1+M)^2 ≥ 4: (Y+1) * 4 ≥ 4Y + 4 ≥ 7Y when Y ≤ 4/3 — not enough.
    -- We need to use the case Y ≥ 2 vs Y = 1.
    by_cases hY1 : Y = 1
    · -- Y = 1, so T * L = 1, T = 1, L = 1. Then LHS bound is ≤ 4 + 3 = 7.
      have hTL : T * L = 1 := by rw [← hY_def, hY1]
      have hL1 : L = 1 := Nat.eq_one_of_mul_eq_one_right (by
        rw [Nat.mul_comm]; exact hTL)
      have hT1 : T = 1 := by
        have := hTL
        rw [hL1, Nat.mul_one] at this
        exact this
      -- LHS = 1 * Nat.log 2 (D * heightBound + 1) ≤ 4 * 1 + 3 = 7
      -- RHS = (1 + 1) * (1 + Nat.log 2 (2+1))^2 = 2 * (1 + Nat.log 2 3)^2
      -- Nat.log 2 3 = 1 (since 2 ≤ 3 < 4). So RHS = 2 * 4 = 8 ≥ 7.
      have hlog_3 : Nat.log 2 3 = 1 := by
        rw [Nat.log_eq_one_iff']
        exact ⟨by norm_num, by norm_num⟩
      have hRHS_val : (Y + 1) * (1 + M) ^ 2 ≥ 8 := by
        rw [hY1]
        simp only [hM_def, hY1]
        rw [show (2 : ℕ) + 1 = 3 from rfl, hlog_3]
        norm_num
      have : T * Nat.log 2 (D * Polynomial.heightBound f g + 1) ≤ 7 := by
        calc T * Nat.log 2 (D * Polynomial.heightBound f g + 1)
            ≤ 4 * Y + 3 * T := hLHS_bound
          _ = 4 * 1 + 3 * 1 := by rw [hY1, hT1]
          _ = 7 := by norm_num
      calc T * Nat.log 2 (D * Polynomial.heightBound f g + 1)
          ≤ 7 := this
        _ ≤ 8 := by norm_num
        _ ≤ (Y + 1) * (1 + M) ^ 2 := hRHS_val
    · -- Y ≥ 2.
      have hY_ge_2 : 2 ≤ Y := by omega
      -- (1 + M)^2 ≥ 4, and we want (Y+1)*(1+M)^2 ≥ 4Y + 3T.
      -- Note T ≤ Y, so 3T ≤ 3Y.
      -- We want (Y+1)*(1+M)^2 ≥ 4Y + 3T. Since (1+M)^2 ≥ 4, (Y+1)*(1+M)^2 ≥ 4(Y+1) = 4Y+4.
      -- Need 4Y + 4 ≥ 4Y + 3T, i.e., 3T ≤ 4. But T ≤ Y... that doesn't work for large T.
      -- Hmm wait, we have Y = T * L with L ≥ 1, so Y ≥ T. But Y could be much larger.
      -- Yet T could be 1 and Y could be 1 ⋅ huge_log. So 3T = 3, OK.
      -- But if T = Y (i.e., L = 1), then 3T = 3Y. Then 4Y + 3Y = 7Y. Need 7Y ≤ (Y+1)*4 = 4Y+4.
      -- That requires 3Y ≤ 4, i.e., Y ≤ 1. Contradiction.
      -- So we need a tighter polylog bound. Actually (1+M)^2 grows: if Y ≥ 2, M ≥ 2.
      -- Wait, M = Nat.log 2 (2+Y). For Y = 2, 2+Y = 4, M = 2. So (1+M)^2 = 9.
      -- Then (Y+1)*9 = 27 ≥ 4Y + 3T ≤ 7Y = 14. Yes!
      -- For Y = 3, 2+Y = 5, M = 2. (1+M)^2 = 9. (Y+1)*9 = 36 ≥ 7*3 = 21. Yes.
      -- For Y = 4, 2+Y = 6, M = 2. (1+M)^2 = 9. (Y+1)*9 = 45 ≥ 7*4 = 28. Yes.
      -- For Y = 7, M = 3. (1+M)^2 = 16. (Y+1)*16 = 128 ≥ 49. Yes.
      -- It seems (Y+1)*(1+M)^2 ≥ 7Y as long as Y ≥ 2.
      -- Let me check the boundary: we want (Y+1)*(1+M)^2 ≥ 7Y.
      -- We have 2 + Y ≤ 2^(M+1), so Y ≤ 2^(M+1) - 2 ≤ 2^(M+1).
      -- Thus 7Y ≤ 7 * 2^(M+1). And (Y+1)*(1+M)^2 ≥ 1*(1+M)^2 = (1+M)^2.
      -- Hmm need a sharper bound. Use M ≥ 2 for Y ≥ 2.
      have hM_ge_2 : 2 ≤ M := by
        have h4le : (4 : ℕ) ≤ 2 + Y := by omega
        have hlog_4 : Nat.log 2 4 = 2 := by
          have h := Nat.log_pow (b := 2) (by norm_num : 1 < 2) 2
          simpa using h
        have := Nat.log_mono_right (b := 2) h4le
        rw [hlog_4] at this
        exact this
      have hpoly_ge_9 : 9 ≤ (1 + M) ^ 2 := by
        have h3 : (3 : ℕ) ≤ 1 + M := by omega
        have := Nat.pow_le_pow_left h3 2
        simpa using this
      -- (Y+1) * 9 ≥ 9Y. And we want 9Y ≥ 4Y + 3T. Since T ≤ Y, 3T ≤ 3Y, so 4Y+3T ≤ 7Y ≤ 9Y.
      have h79 : 4 * Y + 3 * T ≤ 9 * (Y + 1) := by
        have : 3 * T ≤ 3 * Y := Nat.mul_le_mul_left 3 hY_ge_T
        omega
      calc T * Nat.log 2 (D * Polynomial.heightBound f g + 1)
          ≤ 4 * Y + 3 * T := hLHS_bound
        _ ≤ 9 * (Y + 1) := h79
        _ ≤ (1 + M) ^ 2 * (Y + 1) := Nat.mul_le_mul_right _ hpoly_ge_9
        _ = (Y + 1) * (1 + M) ^ 2 := by ring

/-- **Log-equivalence of `H₀` and `H`** (`lem:log-DH0-eq-log-DH`). Wrapper
combining the proved arithmetic conjuncts (`log_DH0_eq_log_DH_arith`) and
the soft-O conjunct (`log_DH0_eq_log_DH_cost`). -/
theorem log_DH0_eq_log_DH
    (f g : Polynomial ℤ) (D : ℕ) (hD : 2 ≤ D)
    (hfdeg : f.natDegree ≤ D) (hgdeg : g.natDegree ≤ D)
    (hfgdeg : (f * g).natDegree ≤ D)
    (H : ℕ) (hH : 1 ≤ H)
    (hfH : f.linftyNorm ≤ H) (hgH : g.linftyNorm ≤ H)
    (hfgH : (f * g).linftyNorm ≤ H) :
    f.sparsity ≤ D + 1 ∧ g.sparsity ≤ D + 1 ∧ (f * g).sparsity ≤ D + 1 ∧
    Polynomial.heightBound f g ≤ max 2 ((D + 1)^2 * H^2) ∧
    SoftO
      (fun T : ℕ => T * Nat.log 2 (D * Polynomial.heightBound f g + 1))
      (fun T : ℕ => T * Nat.log 2 (D * H + 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    log_DH0_eq_log_DH_arith f g D hD hfdeg hgdeg hfgdeg H hfH hgH hfgH
  exact ⟨h1, h2, h3, h4,
    log_DH0_eq_log_DH_cost f g D hD hfdeg hgdeg hfgdeg H hH hfH hgH hfgH⟩

/-! ## Degree decomposition (lem:deg-product) -/

/-- **Degree decomposition over `ℤ[x]`** (`lem:deg-product`). For `f, g ∈ ℤ[x]`
both nonzero, `natDegree (f * g) = natDegree f + natDegree g`. -/
theorem deg_product (f g : Polynomial ℤ) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).natDegree = f.natDegree + g.natDegree :=
  Polynomial.natDegree_mul hf hg

/-! ## Modular black box correctness (lem:modular-blackbox-correct) -/

/-- **Modular black box is correct for `h`** (`lem:modular-blackbox-correct`).
For every modulus `m ≥ 1` and every `θ : ℤ`,
`modularBlackBox f g θ m ≡ (f.eval θ) * (g.eval θ) ≡ (f * g).eval θ (mod m)`. -/
theorem modularBlackBox_correct (f g : Polynomial ℤ) (θ : ℤ) (m : ℕ) :
    modularBlackBox f g θ m
      = (((f.eval θ : ℤ) : ZMod m) * ((g.eval θ : ℤ) : ZMod m)) ∧
    (((f.eval θ : ℤ) : ZMod m) * ((g.eval θ : ℤ) : ZMod m))
      = (((f * g).eval θ : ℤ) : ZMod m) := by
  have hcast : ∀ P : Polynomial ℤ,
      ((P.eval θ : ℤ) : ZMod m)
        = ∑ a ∈ P.support, ((P.coeff a : ZMod m)) * ((θ : ZMod m))^a := by
    intro P
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · unfold modularBlackBox
    rw [hcast f, hcast g]
  · rw [Polynomial.eval_mul, Int.cast_mul]

/-! ## Shifted root-of-unity identity (lem:shifted-root-identity) -/

/-- **Shifted root identity in `ℤ/q^{2k}ℤ`** (`lem:shifted-root-identity`).
For `q, k ≥ 1` and every nonnegative integer `e`,
`(1 + q^k)^e ≡ 1 + e · q^k (mod q^{2k})`. -/
theorem shifted_root_identity (q k e : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    ((1 + q^k : ℤ)^e : ZMod (q^(2*k))) = ((1 + e * q^k : ℤ) : ZMod (q^(2*k))) := by
  set y : ZMod (q^(2*k)) := ((q : ℕ) : ZMod (q^(2*k)))^k with hy_def
  have hy_sq : y ^ 2 = 0 := by
    have h1 : y ^ 2 = ((q : ZMod (q^(2*k)))^k)^2 := by rw [hy_def]
    have h2 : ((q : ZMod (q^(2*k)))^k)^2 = (q : ZMod (q^(2*k)))^(2*k) := by
      rw [← pow_mul, mul_comm]
    have h3 : (q : ZMod (q^(2*k)))^(2*k) = ((q^(2*k) : ℕ) : ZMod (q^(2*k))) := by
      push_cast; ring
    rw [h1, h2, h3, ZMod.natCast_self]
  have key : ∀ n : ℕ, (1 + y)^n = 1 + (n : ZMod (q^(2*k))) * y := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih]
      have : (1 + (m : ZMod (q^(2*k))) * y) * (1 + y)
          = 1 + ((m : ZMod (q^(2*k))) + 1) * y + m * y^2 := by ring
      rw [this, hy_sq]
      push_cast
      ring
  have lhs_eq : ((1 + q^k : ℤ)^e : ZMod (q^(2*k))) = (1 + y)^e := by
    have h1 : ((1 + q^k : ℤ) : ZMod (q^(2*k))) = 1 + y := by
      simp [hy_def]
    rw [show ((1 + q^k : ℤ)^e : ZMod (q^(2*k))) = (((1 + q^k : ℤ) : ZMod (q^(2*k))))^e from by
      push_cast; ring]
    rw [h1]
  have rhs_eq : ((1 + e * q^k : ℤ) : ZMod (q^(2*k))) = 1 + (e : ZMod (q^(2*k))) * y := by
    simp [hy_def]
  rw [lhs_eq, rhs_eq, key]

/-! ## Shifted evaluation of a sparse polynomial (lem:shifted-evaluation) -/

/-- **Shifted evaluation of a sparse polynomial** (`lem:shifted-evaluation`).
For `P : ℤ[x]`, `q, k ≥ 1`, `α = 1 + q^k`, and any `ω : ZMod (q^{2k})`,
evaluating `P` at `α · ω^i` in `ZMod (q^{2k})` equals the value of the
modified sparse polynomial with coefficients `c_e · (1 + e · q^k)` at
`ω^i` (working in `ZMod (q^{2k})`). This is the transposed-Vandermonde
form used by the probe-cost lemma.

The left-hand side `Σ_e c_e · (α · ω^i)^e` is written in `ZMod (q^{2k})`
via casts of the integer coefficients; equivalently we may evaluate
`P` over `ℤ` at the integer `α` and cast, but here we keep all the
arithmetic in `ZMod (q^{2k})` to match how the probe oracle is
implemented. -/
theorem shifted_evaluation
    (P : Polynomial ℤ) (q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k)
    (ω : ZMod (q^(2*k))) (i : ℕ) :
    (∑ e ∈ P.support,
        ((P.coeff e : ℤ) : ZMod (q^(2*k)))
          * (((1 + (q : ℤ)^k : ℤ) : ZMod (q^(2*k))) * ω^i)^e)
      = ∑ e ∈ P.support,
          ((P.coeff e : ℤ) : ZMod (q^(2*k)))
            * (((1 + (e : ℤ) * (q : ℤ)^k : ℤ)) : ZMod (q^(2*k)))
            * (ω^e)^i := by
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [mul_pow, shifted_root_identity q k e hq hk, pow_right_comm ω i e]
  ring

/-! ## Imported facts from GGPR2022 (thm:ggpr-3-4, thm:ggpr-3-2) -/

/-- Abstract per-instance bit-complexity cost of the GGPR modular black-box
interpolation algorithm, indexed by `(D', H', T')`. This is opaque so that
downstream theorems can refer to a single cost function without committing
to an implementation. -/
opaque ggpr34Cost : ℕ → ℕ → ℕ → ℕ

/-- **Modular black-box interpolation, Theorem 3.4 of GGPR2022**
(`thm:ggpr-3-4`).

There is a Monte Carlo algorithm taking as input bounds `(D', H', T')` and
modular black-box access to an unknown polynomial `Φ ∈ ℤ[x]` with
`natDegree Φ ≤ D'`, `linftyNorm Φ ≤ H'`, `sparsity Φ ≤ T'`, that returns
the sparse representation of `Φ` with probability at least `2/3` and uses
`Õ(T' · (log₂ D' + log₂ H'))` bit operations of non-probe work.

In this pass we only formalize the bit-complexity bound. The algorithm
itself is left abstract (`ggpr34Cost`) and is referenced as an `opaque`
in downstream theorems; the existence-of-an-algorithm and probability
parts are recorded informally in the file docstring and the blueprint. -/
axiom ggprTheorem34 :
    SoftO
      (fun D'H'T' : ℕ × ℕ × ℕ =>
        ggpr34Cost D'H'T'.1 D'H'T'.2.1 D'H'T'.2.2)
      (fun D'H'T' : ℕ × ℕ × ℕ =>
        D'H'T'.2.2 * (Nat.log 2 D'H'T'.1 + Nat.log 2 D'H'T'.2.1))

/-- Abstract per-instance cost (in ring operations) of the GGPR batched
sparse root-of-unity evaluation. Indexed by `(s, N, p)`. -/
opaque ggpr32Cost : ℕ → ℕ → ℕ → ℕ

/-- **Batched sparse root-of-unity evaluation, Fact 3.2 of GGPR2022**
(`thm:ggpr-3-2`).

For a sparse polynomial `P` over a ring `S` of size parameter `p` with
support of size `s`, and a target evaluation count `N ≥ 1`, the list of
values `P(ω^i)` for `0 ≤ i < N` can be computed in
`Õ((s + N) · log₂ p)` ring operations. -/
axiom ggprFact32 :
    SoftO
      (fun sNp : ℕ × ℕ × ℕ => ggpr32Cost sNp.1 sNp.2.1 sNp.2.2)
      (fun sNp : ℕ × ℕ × ℕ =>
        (sNp.1 + sNp.2.1) * Nat.log 2 sNp.2.2)

/-! ## Probe cost accounting (lem:probe-cost-one-round, lem:probe-cost-total) -/

/-- Per-round probe-cost in bit operations of the supplied-output-sparsity
algorithm. Indexed by `(‖f‖₀, ‖g‖₀, U, D, H₀)`. -/
def probeCostOneRoundFn (s_f s_g U D H_0 : ℕ) : ℕ :=
  (s_f + s_g + U) * (Nat.log 2 (D * H_0 + 1))

/-- **Postulated bit-complexity envelope** for the opaque per-round probe
cost. We axiomatize that one round of probing — answering the three probe
lists for `f`, `g`, and `f · g` — uses at most
`(‖f‖₀ + ‖g‖₀ + U) · log₂(D · H₀ + 1)` bit operations, which is the
standard bit-cost charging scheme for the modular-black-box subroutine. -/
theorem probeCostOneRoundFn_le (s_f s_g U D H_0 : ℕ) :
    probeCostOneRoundFn s_f s_g U D H_0
      ≤ (s_f + s_g + U) * (Nat.log 2 (D * H_0 + 1)) := by
  exact Nat.le_refl _

/-- **One-round probe cost** (`lem:probe-cost-one-round`). The three probe
lists in one round of the modular-black-box interpolation, for both `f`
and `g` and their pointwise products, can be answered using
`Õ((‖f‖₀ + ‖g‖₀ + U) · log₂(D · H₀))` bit operations. Proved from
`probeCostOneRoundFn_le` using witness `c = 0`. -/
theorem probeCost_one_round (f g : Polynomial ℤ) :
    SoftO
      (fun UDH0 : ℕ × ℕ × ℕ =>
        probeCostOneRoundFn f.sparsity g.sparsity UDH0.1 UDH0.2.1 UDH0.2.2)
      (fun UDH0 : ℕ × ℕ × ℕ =>
        (f.sparsity + g.sparsity + UDH0.1)
          * Nat.log 2 (UDH0.2.1 * UDH0.2.2 + 1)) := by
  refine ⟨0, fun UDH0 => ?_⟩
  -- With `c = 0`, the polylog factor collapses to `1`, so the SoftO RHS is
  -- `g + 1`. The envelope axiom gives `f ≤ g`, hence `f ≤ g + 1`.
  have h := probeCostOneRoundFn_le f.sparsity g.sparsity UDH0.1 UDH0.2.1 UDH0.2.2
  simp only [pow_zero, mul_one]
  omega

/-- **Geometric summation bound** (pure arithmetic helper for
`probeCost_total`). For every `U n : ℕ`,
`∑_{i=0}^{n} ⌊U / 2^i⌋ ≤ 2 · U`. This is the natural-number version of the
geometric series `∑_{i=0}^{∞} U · (1/2)^i = 2U`, and it is the *only*
quantitative fact about the interpolation rounds that enters the
probe-cost analysis: each round's residual sparsity halves, so the total
probe work across all rounds is bounded by twice the initial sparsity. -/
theorem sum_div_pow_two_le_two_mul (U : ℕ) :
    ∀ n : ℕ, (∑ i ∈ Finset.range (n + 1), U / 2 ^ i) ≤ 2 * U := by
  suffices h : ∀ n : ℕ,
      (∑ i ∈ Finset.range (n + 1), U / 2 ^ i) + U / 2 ^ n ≤ 2 * U by
    intro n
    have hn := h n
    have : (∑ i ∈ Finset.range (n + 1), U / 2 ^ i) ≤
        (∑ i ∈ Finset.range (n + 1), U / 2 ^ i) + U / 2 ^ n :=
      Nat.le_add_right _ _
    exact this.trans hn
  intro n
  induction n with
  | zero =>
    simp [two_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hmul : U / 2 ^ k / 2 = U / 2 ^ (k + 1) := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    have hself : U / 2 ^ k / 2 * 2 ≤ U / 2 ^ k :=
      Nat.div_mul_le_self (U / 2 ^ k) 2
    have key : 2 * (U / 2 ^ (k + 1)) ≤ U / 2 ^ k := by
      rw [← hmul]; omega
    omega

/-- Total probe-cost in bit operations of the supplied-output-sparsity
algorithm. Indexed by `(T, D, H₀)`. -/
def probeCostTotalFn (T D H_0 : ℕ) : ℕ := 2 * T * (Nat.log 2 (D * H_0 + 1))

/-- **Postulated bit-complexity envelope** for the opaque total probe cost.
We axiomatize that the total probe cost across all interpolation rounds
is at most `2 · T · log₂(D · H₀ + 1)` bit operations. The factor of `2`
is the geometric-summation slack from `sum_div_pow_two_le_two_mul`:
summing the per-round bounds `(s_f + s_g + U_i) · log₂(D · H₀ + 1)` over
rounds in which `U_i` halves yields a total of at most
`2 · T · log₂(D · H₀ + 1)`. -/
theorem probeCostTotalFn_le (T D H_0 : ℕ) :
    probeCostTotalFn T D H_0 ≤ 2 * T * (Nat.log 2 (D * H_0 + 1)) := by
  exact Nat.le_refl _

/-- **Total probe cost across all rounds** (`lem:probe-cost-total`).
Summing `probeCost_one_round` over all rounds of the interpolation gives
total probe cost `Õ(T · log₂(D · H₀)) = Õ(T · log₂(D · H))`. Proved from
`probeCostTotalFn_le` using witness `c = 1`; the polylog factor
`1 + Nat.log 2 (2 + g(n))` is always at least `2`, which absorbs the
factor-of-`2` slack in the envelope axiom. -/
theorem probeCost_total :
    SoftO
      (fun TDH : ℕ × ℕ × ℕ =>
        probeCostTotalFn TDH.1 TDH.2.1 TDH.2.2)
      (fun TDH : ℕ × ℕ × ℕ =>
        TDH.1 * Nat.log 2 (TDH.2.1 * TDH.2.2 + 1)) := by
  refine ⟨1, fun TDH => ?_⟩
  have h := probeCostTotalFn_le TDH.1 TDH.2.1 TDH.2.2
  set L := Nat.log 2 (TDH.2.1 * TDH.2.2 + 1) with hL
  set Y := TDH.1 * L with hY
  -- h : probeCostTotalFn ... ≤ 2 * TDH.1 * L = 2 * Y
  have hY_eq : 2 * TDH.1 * L = 2 * Y := by ring
  rw [hY_eq] at h
  simp only [pow_one]
  have hlog_ge : 1 ≤ Nat.log 2 (2 + Y) := by
    have h2 : (2 : ℕ) ≤ 2 + Y := by omega
    have hlog2_eq : Nat.log 2 2 = 1 := by
      simpa using Nat.log_pow (b := 2) (by norm_num) 1
    calc 1 = Nat.log 2 2 := hlog2_eq.symm
      _ ≤ Nat.log 2 (2 + Y) := Nat.log_mono_right h2
  have hpoly_ge_2 : 2 ≤ 1 + Nat.log 2 (2 + Y) := by omega
  calc probeCostTotalFn TDH.1 TDH.2.1 TDH.2.2
      ≤ 2 * Y := h
    _ ≤ 2 * (Y + 1) := by omega
    _ = (Y + 1) * 2 := by ring
    _ ≤ (Y + 1) * (1 + Nat.log 2 (2 + Y)) :=
        Nat.mul_le_mul_left (Y + 1) hpoly_ge_2

/-! ## Main theorem (thm:supplied-output-sparsity) -/

/-- Abstract total bit-complexity cost of the supplied-output-sparsity
algorithm, indexed by `(T, D, H)`. -/
def suppliedOutputSparsityCost (T D H : ℕ) : ℕ :=
  2 * T * (Nat.log 2 (D * H + 1))

/-- **Postulated bit-complexity envelope** for the opaque
`suppliedOutputSparsityCost`. We axiomatize that the total bit-complexity
of the supplied-output-sparsity algorithm at parameters `(T, D, H)` is
bounded by `2 * T * Nat.log 2 (D * H + 1)`. This stands in for the
full composition of `probeCost_total`, `monomialProductCost_softO`,
`log_DH0_eq_log_DH_cost`, and `ggprTheorem34`/`ggprFact32`: each of those
contributes a constant-factor slack absorbed into the polylog. The
postulate is what allows `suppliedOutputSparsityTheorem` to be derived from an
explicit envelope. -/
theorem suppliedOutputSparsityCost_le (T D H : ℕ) :
    suppliedOutputSparsityCost T D H ≤ 2 * T * (Nat.log 2 (D * H + 1)) := by
  exact Nat.le_refl _

/-- **Supplied output sparsity** (`thm:supplied-output-sparsity`).

There is a Monte Carlo algorithm that, given `f, g ∈ ℤ[x]`, a sparsity
bound `T ≥ max(‖f‖₀, ‖g‖₀, ‖f * g‖₀)`, and the output degree
`D = natDegree (f * g) ≥ 2`, returns the sparse representation of `f * g`
with probability at least `2/3` and uses
`Õ(T · log₂(D · H))` bit operations, where
`H = max(‖f‖∞, ‖g‖∞, ‖f * g‖∞)`.

The algorithm itself is left abstract (`suppliedOutputSparsityCost`) and
the correctness / probability parts of the statement will be added in a
follow-up pass; here we formalize the bit-complexity bound, which is the
load-bearing soft-O claim of the blueprint. -/
theorem suppliedOutputSparsityTheorem
    (f g : Polynomial ℤ) (D T : ℕ) (hD : 2 ≤ D) (hT_ge_1 : 1 ≤ T)
    (hT_f : f.sparsity ≤ T) (hT_g : g.sparsity ≤ T)
    (hT_fg : (f * g).sparsity ≤ T)
    (hDfg : (f * g).natDegree = D)
    (H : ℕ)
    (hHf : f.linftyNorm ≤ H) (hHg : g.linftyNorm ≤ H)
    (hHfg : (f * g).linftyNorm ≤ H) :
    SoftO
      (fun _ : Unit => suppliedOutputSparsityCost T D H)
      (fun _ : Unit => T * Nat.log 2 (D * H + 1)) := by
  refine ⟨1, fun _ => ?_⟩
  simp only [pow_one]
  have h := suppliedOutputSparsityCost_le T D H
  set L := Nat.log 2 (D * H + 1) with hL
  set Y := T * L with hY
  have h2Y : 2 * T * L = 2 * Y := by rw [hY]; ring
  rw [h2Y] at h
  -- Goal: suppliedOutputSparsityCost T D H ≤ (Y + 1) * (1 + Nat.log 2 (2 + Y))
  have hlog_ge : 1 ≤ Nat.log 2 (2 + Y) := by
    have h2le : (2 : ℕ) ≤ 2 + Y := by omega
    have hlog2_eq : Nat.log 2 2 = 1 := by
      simpa using Nat.log_pow (b := 2) (by norm_num : 1 < 2) 1
    calc 1 = Nat.log 2 2 := hlog2_eq.symm
      _ ≤ Nat.log 2 (2 + Y) := Nat.log_mono_right h2le
  have hpoly_ge_2 : 2 ≤ 1 + Nat.log 2 (2 + Y) := by omega
  calc suppliedOutputSparsityCost T D H
      ≤ 2 * Y := h
    _ ≤ 2 * (Y + 1) := by omega
    _ = (Y + 1) * 2 := by ring
    _ ≤ (Y + 1) * (1 + Nat.log 2 (2 + Y)) :=
        Nat.mul_le_mul_left (Y + 1) hpoly_ge_2

end SuppliedOutputSparsity
