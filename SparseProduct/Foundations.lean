/-
SparseProduct.Foundations: shared definitions used across the `SparseProduct` development.

This module collects the polynomial-sparsity definitions and soft-O notations
used by the Lean files formalizing the paper, so each blueprint-specific file
imports a single canonical source of truth.

Contents:

* `Polynomial.sparsity` — number of nonzero coefficients of a polynomial
  over an arbitrary semiring (`f.support.card`).
* `Polynomial.IsTSparse` — predicate that a polynomial's sparsity is at
  most `T`.
* `Polynomial.linftyNorm` — for an integer polynomial, the maximum of
  `|c|` over its coefficients (`0` for the zero polynomial).
* `Polynomial.heightBound` — the input-computable height bound
  `max{2, ‖f‖₀·‖g‖₀·‖f‖∞·‖g‖∞}` used in `supplied-output-sparsity`.
* `SparseProduct.RandomizedAlgorithms.IsSoftO` — sharp soft-O (`Õ`) notation for real-valued
  cost functions, built on `Asymptotics.IsBigO` and a polylog factor.
* Structural lemmas for `IsSoftO` (`refl`, `trans`, `mul`,
  and the `IsBigO.toSoftO` bridge).
* `SuppliedOutputSparsity.SoftO` — coarse ℕ-valued placeholder soft-O,
  intentionally weaker than `IsSoftO`, used so cost claims can be stated
  without analysis imports.
-/

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Log

open scoped Polynomial
open Asymptotics Filter

namespace Polynomial

universe u

variable {R : Type u}

/-- The **sparsity** of a polynomial `f ∈ R[X]` is the cardinality of its
support, i.e. the number of nonzero coefficients of `f`.

Blueprint references: `def:sparsity` (in `supplied-output-sparsity` and
`algebraic-computational-complexity`). -/
def sparsity [Semiring R] (f : R[X]) : ℕ := f.support.card

/-- A polynomial `f` is `T`-**sparse** if its sparsity is at most `T`.

Blueprint reference: `def:sparsity` (the "$T$-sparse" predicate). -/
def IsTSparse [Semiring R] (T : ℕ) (f : R[X]) : Prop := f.sparsity ≤ T

/-- The **infinity norm** (a.k.a. **height**) of an integer polynomial `P`,
i.e. the maximum of `|c|` over the nonzero coefficients `c` of `P`, with
the convention `‖0‖∞ = 0`.

Concretely, this is the `Finset.sup` of the image of `P.support` under
`fun i => (P.coeff i).natAbs`, returned as a `ℕ`. The empty supremum
(i.e. `P = 0`) is `0` by definition of `Finset.sup`.

Blueprint references: `def:linfty` (supplied-output-sparsity),
`def:height` (algebraic-computational-complexity). -/
def linftyNorm (P : Polynomial ℤ) : ℕ :=
  P.support.sup (fun n => (P.coeff n).natAbs)

/-- The **input-computable height bound** `H₀` for the product `f * g`:
`H₀ = max{2, ‖f‖₀ · ‖g‖₀ · ‖f‖∞ · ‖g‖∞}`.

This is `def:H0` from the `supplied-output-sparsity` blueprint; the
`max … 1` in the inner term collapses because the outer `max` with `2`
already dominates the empty / zero case. -/
def heightBound (f g : Polynomial ℤ) : ℕ :=
  max 2 (max 1 (f.sparsity * g.sparsity * f.linftyNorm * g.linftyNorm))

end Polynomial

namespace SparseProduct.RandomizedAlgorithms

/-- "f is Õ(g)" — `f` is dominated by `g` times a polylog-in-`n` factor.

This is the sharp soft-O asymptotic notation used in the bit-complexity
analysis of `result-4`.  Concretely, `IsSoftO f g` holds when there is
some `k : ℕ` such that `f n = O(g n · (log (n + 1) + 1) ^ k)` as
`n → ∞`. -/
def IsSoftO (f g : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, f =O[Filter.atTop]
    (fun n => g n * (Real.log ((n : ℝ) + 1) + 1) ^ k)

/-- Reflexivity of soft-O: every function is `Õ` of itself. The witness
exponent is `k = 0`, after which the polylog factor collapses to `1`. -/
theorem IsSoftO.refl (f : ℕ → ℝ) : IsSoftO f f := by
  refine ⟨0, ?_⟩
  simpa using Asymptotics.isBigO_refl f Filter.atTop

/-- Transitivity of soft-O. The witness exponents add: if `f` is
`Õ(g)` with `k₁` and `g` is `Õ(h)` with `k₂`, then `f` is `Õ(h)` with
`k₁ + k₂`. -/
theorem IsSoftO.trans {f g h : ℕ → ℝ}
    (hfg : IsSoftO f g) (hgh : IsSoftO g h) : IsSoftO f h := by
  obtain ⟨k₁, h₁⟩ := hfg
  obtain ⟨k₂, h₂⟩ := hgh
  refine ⟨k₁ + k₂, ?_⟩
  have hpoly : (fun n : ℕ => (Real.log ((n : ℝ) + 1) + 1) ^ k₁)
      =O[Filter.atTop] (fun n : ℕ => (Real.log ((n : ℝ) + 1) + 1) ^ k₁) :=
    Asymptotics.isBigO_refl _ _
  have h₂' : (fun n => g n * (Real.log ((n : ℝ) + 1) + 1) ^ k₁)
      =O[Filter.atTop]
      (fun n => h n * (Real.log ((n : ℝ) + 1) + 1) ^ (k₁ + k₂)) := by
    refine (h₂.mul hpoly).congr_right ?_
    intro x
    rw [pow_add]
    ring
  exact h₁.trans h₂'

/-- Soft-O is multiplicative: products on both sides remain `Õ`. The
witness exponents add. -/
theorem IsSoftO.mul {f₁ g₁ f₂ g₂ : ℕ → ℝ}
    (h₁ : IsSoftO f₁ g₁) (h₂ : IsSoftO f₂ g₂) :
    IsSoftO (fun n => f₁ n * f₂ n) (fun n => g₁ n * g₂ n) := by
  obtain ⟨k₁, h₁⟩ := h₁
  obtain ⟨k₂, h₂⟩ := h₂
  refine ⟨k₁ + k₂, ?_⟩
  refine (h₁.mul h₂).congr_right ?_
  intro x
  rw [pow_add]
  ring

/-- Big-O implies soft-O, with witness exponent `k = 0`. -/
theorem _root_.Asymptotics.IsBigO.toSoftO {f g : ℕ → ℝ}
    (h : f =O[Filter.atTop] g) : IsSoftO f g := by
  refine ⟨0, ?_⟩
  simpa using h

end SparseProduct.RandomizedAlgorithms

namespace SuppliedOutputSparsity

/-! ## Placeholder soft-O notation

The blueprint uses informal `Õ` asymptotics. Until a more refined cost
model is wired in, we use the elementary comparison from `def:softO`:
`f ≤ g · (1 + log₂(2 + g))^c` pointwise. This is a faithful Lean
statement of the inequality in `def:softO` for nonnegative ℕ-valued
functions on a parameter type `α`, and is intentionally weaker than
`SparseProduct.RandomizedAlgorithms.IsSoftO` so that it can be stated without analysis
imports propagating through the entire dependency chain.
-/

/-- Placeholder soft-O comparison on ℕ-valued functions of a parameter type
`α`. `SoftO f g` holds iff there is a nonneg constant `c : ℕ` such that
`f n ≤ (g n + 1) * (1 + Nat.log 2 (2 + g n))^c` for every `n : α`.

The `+ 1` on `g n` differs from the literal `def:softO` of the blueprint:
without it, the bound collapses to `0` whenever `g n = 0`, which spuriously
rules out proving even `f ≤ g + O(1)` style inequalities. The blueprint's
asymptotic intent (`f = Õ(g)`) is preserved, since the `+ 1` is absorbed
by any polynomial slack in the polylog factor. -/
def SoftO {α : Type*} (f g : α → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n : α, f n ≤ (g n + 1) * (1 + Nat.log 2 (2 + g n))^c

end SuppliedOutputSparsity
