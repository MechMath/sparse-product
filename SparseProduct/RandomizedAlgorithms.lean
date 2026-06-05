/-
SparseProduct.RandomizedAlgorithms: Monte Carlo axioms for sparse polynomial
multiplication and prime generation.

The placeholder asymptotic notation `IsSoftO` (soft-O, i.e. `Õ`) and its
structural lemmas live in `SparseProduct.Foundations`; this module
collects the *foundational* future-work axioms about randomized
algorithms that the two top-level theorems of `result-4` reduce to.

Declarations are in namespace `SparseProduct.RandomizedAlgorithms`:

* `SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_finiteField` — Monte Carlo
  sparse product over a finite field of large characteristic.
* `SparseProduct.RandomizedAlgorithms.monteCarlo_primeInInterval` — certified randomized
  prime generation in `[M, 2M]`.
* `SparseProduct.RandomizedAlgorithms.monteCarlo_sparseProduct_integer` — Monte Carlo
  sparse product over `ℤ[X]` with height bound `H`.

The four Monte Carlo statements are intentionally declared as `axiom`s:
the file exists so that downstream statements can reference these names
while the underlying bit-complexity infrastructure is developed. Each
axiom carries a docstring describing the algorithmic content that would
be needed to discharge it.

The cost-vs-n encoding used here is intentionally crude (`cost : ℕ`
treated as a constant function of `n` and wrapped in `IsSoftO`).  This
is a *stand-in* for the real bit-complexity bound; the future-work
refinement is to thread asymptotic parameters (e.g. an explicit
"input-size" index) through the cost function before wrapping it in
`IsSoftO`.
-/

import SparseProduct.Foundations
import Mathlib.Algebra.CharP.Defs
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad

open scoped Polynomial
open Asymptotics Filter

namespace SparseProduct.RandomizedAlgorithms

/-- Discrete `MeasurableSpace` on `Option ℕ`, used so that `PMF.toMeasure`
applies to PMFs returning `Option ℕ` and every set is measurable.  Scoped
locally so it does not leak out of this section. -/
local instance instMeasurableSpaceOptionNat : MeasurableSpace (Option ℕ) := ⊤

/-- Discrete `MeasurableSpace` on `K[X]`, used so that `PMF.toMeasure`
applies to PMFs returning polynomials and every set is measurable.
Scoped locally so it does not leak out of this section. -/
local instance instMeasurableSpacePoly {K : Type*} [Semiring K] :
    MeasurableSpace (Polynomial K) := ⊤

/-! ## Future-work axioms

The soft-O notation `IsSoftO` and its structural lemmas
(`IsSoftO.refl`, `IsSoftO.trans`, `IsSoftO.mul`,
`Asymptotics.IsBigO.toSoftO`) now live in `SparseProduct.Foundations`.  This file
keeps only the randomized-algorithm axioms (`monteCarlo_*`) that
downstream theorems consume as black boxes. -/

/-! ## Field-op-to-bit-complexity wrapper (step 3 of `algebraic-realignment`)

The unit-cost field-operation model assigns cost `1` to each addition,
multiplication, or inverse in a finite field `K = 𝔽_q`. The bit-complexity
model charges `O(log q)` bits per field operation. The wrapper
`IsSoftO.mul_logCard` below converts a soft-O bound stated in the field-op
model into a soft-O bound in the bit-complexity model, by multiplying
both sides by `Real.log (q + 1)`. -/

/-- **Field-op-to-bit-complexity wrapper.** If a (constant-in-`n`) field-op
count `fOpCost : ℕ` is `Õ(G(n))` over a finite field of size `q`, then the
corresponding bit-operation cost — modeled as `fOpCost * Real.log (q + 1)`
under the "each unit field operation costs `O(log q)` bits" charging
scheme — is `Õ(G(n) * Real.log (q + 1))`.

This is the standard wrapper used throughout the bit-complexity analysis
of `result-4` to lift a unit-cost field-op bound to the bit-complexity
model, factoring the `O(log q)` per-op overhead onto both sides of the
soft-O. It follows directly from `IsSoftO.mul` and
`Asymptotics.IsBigO.toSoftO` (both proved in `SparseProduct.Foundations`). -/
theorem IsSoftO.mul_logCard
    {G : ℕ → ℝ} (fOpCost q : ℕ)
    (h : IsSoftO (fun _ : ℕ => (fOpCost : ℝ)) G) :
    IsSoftO
      (fun _ : ℕ => (fOpCost : ℝ) * Real.log ((q : ℝ) + 1))
      (fun n => G n * Real.log ((q : ℝ) + 1)) :=
  h.mul (Asymptotics.isBigO_refl _ _).toSoftO

/-- **Axiom A′ — Monte Carlo sparse product over a finite field, unit-cost
field-operation model.**

Companion to `monteCarlo_sparseProduct_finiteField`. The same algorithm
is described under the unit-cost field-operation model (every addition,
multiplication, and inverse in `K` costs `1`). The cost is then
`Õ(T · log(D_out + 1))` field operations, with no `log |K|` factor.

The bit-complexity version is recovered by multiplying through by
`Real.log (Fintype.card K + 1)` via `IsSoftO.mul_logCard`, yielding
`Õ(T · log(D_out + 1) · log(|K| + 1))` — the bound stated in the
companion axiom `monteCarlo_sparseProduct_finiteField`.

*Future work.* Same caveats as the bit-cost version: the cost-vs-`n`
encoding is a crude stand-in (`fOpCost : ℕ` wrapped as a constant
function), and the proper refinement is to thread an explicit input-size
parameter so that `IsSoftO` carries non-trivial scaling information. -/
axiom monteCarlo_sparseProduct_finiteField_fieldOps
    {K : Type*} [Field K] [Fintype K] :
    ∀ (T D_out : ℕ) (δ : ℝ),
      0 < δ → δ < 1 → D_out < ringChar K →
      ∃ (alg : K[X] → K[X] → PMF K[X]) (fOpCost : ℕ),
        (∀ f g : K[X],
          (f * g).support.card ≤ T →
          (f * g).natDegree ≤ D_out →
          (1 - δ ≤ ((alg f g).toMeasure { h | h = f * g }).toReal)) ∧
        IsSoftO
          (fun (_ : ℕ) => (fOpCost : ℝ))
          (fun (_ : ℕ) => (T : ℝ) * Real.log ((D_out : ℝ) + 1))

/-- **Axiom A — Monte Carlo sparse product over a finite field of
large characteristic.**

Given a finite field `K` with `char K > D_out`, a sparsity bound `T`,
a degree bound `D_out`, and a failure budget `0 < δ < 1`, there is a
randomized algorithm `alg : K[X] → K[X] → PMF K[X]` and a cost
constant `cost : ℕ` such that, on every pair of inputs `(f, g)` whose
product has support of size at most `T` and degree at most `D_out`,
the algorithm returns `f * g` with probability at least `1 - δ`, and
the cost is `Õ(T · log D_out · log |K|)`.

*Future work.* The cost-vs-`n` encoding is intentionally crude — the
returned `cost` is a single ℕ, and `IsSoftO` is applied to constant
functions of `n`.  This is a stand-in for the real bit-complexity
bound; the proper refinement is to thread asymptotic parameters
(e.g. an explicit input-size parameter or a family of algorithms) so
that `IsSoftO` carries non-trivial information about scaling in those
parameters. -/
axiom monteCarlo_sparseProduct_finiteField
    {K : Type*} [Field K] [Fintype K] :
    ∀ (T D_out : ℕ) (δ : ℝ),
      0 < δ → δ < 1 → D_out < ringChar K →
      ∃ (alg : K[X] → K[X] → PMF K[X]) (cost : ℕ),
        (∀ f g : K[X],
          (f * g).support.card ≤ T →
          (f * g).natDegree ≤ D_out →
          (1 - δ ≤ ((alg f g).toMeasure { h | h = f * g }).toReal)) ∧
        IsSoftO
          (fun (_ : ℕ) => (cost : ℝ))
          (fun (_ : ℕ) =>
            (T : ℝ) * Real.log ((D_out : ℝ) + 1)
                    * Real.log ((Fintype.card K : ℝ) + 1))

/-- **Axiom B — Certified randomized prime generation in `[M, 2M]`.**

Given `M ≥ 2` and a failure budget `0 < δ < 1`, there is a randomized
algorithm `gen : PMF (Option ℕ)` that returns `some p` for a prime
`p ∈ [M, 2M]` with probability at least `1 - δ`.

*Future work.* Bit-complexity is intentionally omitted from this
statement: a faithful version would assert that the algorithm runs in
`polylog(M, 1/δ)` bit operations, but stating that requires AKS
primality / prime-density infrastructure that is out of scope here.
Only the success-probability part is formalized so that downstream
theorems can use this as a black-box. -/
axiom monteCarlo_primeInInterval
    (M : ℕ) (hM : 2 ≤ M) :
    ∀ (δ : ℝ), 0 < δ → δ < 1 →
      ∃ (gen : PMF (Option ℕ)),
        1 - δ ≤ ((gen.toMeasure
          { p? | ∃ p, p? = some p ∧ p.Prime ∧ M ≤ p ∧ p ≤ 2 * M }).toReal)

/-- **Axiom C — Monte Carlo sparse product over `ℤ[X]` with height bound `H`.**

This axiom packages the reduction from the integer case to the finite-field
case described in the blueprint proof of the univariate integer reduction theorem.

Given a sparsity bound `T`, a degree bound `D_out`, a height bound `H ≥ 2`,
and a failure budget `0 < δ < 1`, there exists a randomized algorithm
`alg : ℤ[X] → ℤ[X] → PMF ℤ[X]` and a cost constant `cost : ℕ` such that,
on every pair of inputs `(f, g)` whose product has support of size at most
`T`, degree at most `D_out ≤ H`, and coefficient absolute values at most
`H`, the algorithm returns `f * g` with probability at least `1 - δ`, and
the cost is `Õ(T · log(D_out + 1) · log(H + 1))`.

*Future work.* The reduction proceeds in three steps:

1. Apply `monteCarlo_primeInInterval` with
   `M = max (D_out + 1) (2 * H + 1)` and failure budget `δ / 2`
   to obtain a PMF over `Option ℕ` returning a prime
   `p ∈ [M, 2M]` with `D_out < p` and `2H < p`.
2. For each such prime `p`, reduce `f, g : ℤ[X]` to `f', g' : (ZMod p)[X]`
   via the canonical ring homomorphism `Int.castRingHom (ZMod p)`, then
   apply `monteCarlo_sparseProduct_finiteField` over the field `ZMod p`
   (using that `D_out < p = ringChar (ZMod p)`) with failure budget `δ / 2`
   to obtain a PMF over `(ZMod p)[X]`.
3. Lift each result back to `ℤ[X]` via the balanced-residue lift
   (representatives in `(-p/2, p/2)`).  Since each coefficient `c_e` of
   `f * g` satisfies `|c_e| ≤ H < p / 2`, the lift recovers `c_e` exactly.

A union bound on the two failure events (`δ/2` from prime generation,
`δ/2` from the finite-field algorithm) yields total failure at most `δ`.

The cost bound follows by composing the costs of the three steps; the
prime-generation cost is `polylog(M, 1/δ) = polylog(H, 1/δ)`, the
reduction cost is `Õ(T · log H)` (absorbed into the soft-O), and the
finite-field cost is `Õ(T · log D_out · log p) = Õ(T · log D_out · log H)`
since `p = O(H)`.

This axiom encapsulates the entire union-bound + balanced-lift
construction as a single statement, so that downstream theorems
(notably `SparseProduct.SparseProductCyclicImage.integerSparseProductReduction`) can use it as a black box. -/
axiom monteCarlo_sparseProduct_integer
    (T D_out H : ℕ) (hH : 2 ≤ H) (δ : ℝ)
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1) :
    ∃ (alg : ℤ[X] → ℤ[X] → PMF ℤ[X]) (cost : ℕ),
      (∀ f g : ℤ[X],
        (f * g).support.card ≤ T →
        (f * g).natDegree ≤ D_out →
        D_out ≤ H →
        (∀ e, ((f * g).coeff e).natAbs ≤ H) →
        1 - δ ≤ ((alg f g).toMeasure { h | h = f * g }).toReal) ∧
      IsSoftO
        (fun (_ : ℕ) => (cost : ℝ))
        (fun (_ : ℕ) =>
          (T : ℝ) * Real.log ((D_out : ℝ) + 1) * Real.log ((H : ℝ) + 1))

end SparseProduct.RandomizedAlgorithms
