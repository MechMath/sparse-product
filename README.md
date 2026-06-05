# SparseProduct Lean Formalization

This repository contains the Lean 4 formalization for the sparse polynomial
product results in paper _Quasi-linear Time Multiplication of Sparse Polynomials
with Integer Coefficients_.

The current development is checked with Lean `4.29.0` and mathlib
`v4.29.0`. The project no longer depends on `cslib`; all retained Lean code is
under `SparseProduct/` and is imported through the root file `SparseProduct.lean`.

## Build

```bash
lake exe cache get
lake build
```

The current build succeeds on Lean `4.29.0`. A successful run may still report
Lean warnings for unused local variables, but there are no anonymous `sorry`
proof holes in the retained `SparseProduct` code.

## Layout

- `SparseProduct.lean`: root import for the formalization.
- `SparseProduct/Foundations.lean`: shared definitions for sparsity,
  integer coefficient height, the supplied height bound, and soft-O predicates.
- `SparseProduct/SuppliedOutputSparsity.lean`: the formal counterpart of the
  supplied-output-sparsity theorem. Its main theorem is
  `SuppliedOutputSparsity.suppliedOutputSparsityTheorem`.
- `SparseProduct/SparseProductCyclicImage.lean`: cyclic-image identities,
  prime-isolation and candidate-filtering scaffolding, and the top-level
  theorems
  `SparseProduct.SparseProductCyclicImage.finiteFieldSparseProduct` and
  `SparseProduct.SparseProductCyclicImage.integerSparseProductReduction`.
- `SparseProduct/RandomizedAlgorithms.lean`: named black-box Monte Carlo
  statements used by the top-level sparse-product theorems.


## Axiom Boundary

The retained development uses named axioms for imported external theorems and
for randomized algorithmic results whose full formalization is outside the
current project scope:

- `ggprTheorem34`
- `ggprFact32`
- `monteCarlo_sparseProduct_finiteField_fieldOps`
- `monteCarlo_sparseProduct_finiteField`
- `monteCarlo_primeInInterval`
- `monteCarlo_sparseProduct_integer`
- `exists_sampling_primeSet`
- `uniformOfFinset_isolation_failure_bound`
- `uniformOfFinset_singleton_recover_bound`

All other retained Lean declarations are definitions, lemmas, or theorems proved
inside the project.
