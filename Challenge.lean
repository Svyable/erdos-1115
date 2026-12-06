/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0; see LICENSE.
Definitions adapted from FormalConjectures/ErdosProblems/1115.lean
and 516.lean at 7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc.
-/
module

public import Mathlib

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace Erdos516

/-- Entire function with a global finite-order exponential bound. -/
def OfFiniteOrder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) : Prop :=
  Differentiable ℂ f ∧ ∃ c ≥ 0, ∃ a ≥ 0, ∀ z, ‖f z‖ ≤ c * Real.exp (‖z‖ ^ a)

end Erdos516

namespace Erdos1115

/-- Arc length on nonnegative parameter intervals equals the elapsed time. -/
def IsArcLengthParam (γ : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)

/-- A nonnegative-time arc-length path along which the modulus of f diverges. -/
def IsAsymptoticPath (f : ℂ → ℂ) (γ : ℝ → ℂ) : Prop :=
  IsArcLengthParam γ ∧ Tendsto (fun t : ℝ ↦ ‖f (γ t)‖) atTop atTop

/-- Total visit time in the open disk, counting repeated traversals. -/
noncomputable def lengthInDisc (γ : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

/-- Maximum modulus on the circle of a nonnegative radius. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

/-- Proof-free shared proposition, with the exact upstream quantifier order. -/
def MainStatement : Prop :=
    ¬ ∀ f : ℂ → ℂ, Erdos516.OfFiniteOrder f → (¬ ∃ a : ℂ, ∀ z, f z = a) →
      ∃ γ : ℝ → ℂ, IsAsymptoticPath f γ ∧
        ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r)

/-- The stronger classical order-zero threshold, with the upstream length convention. -/
def SlowGrowthStatement : Prop :=
    ∀ φ : ℝ → ℝ, Tendsto φ atTop atTop →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (¬ ∃ a : ℂ, ∀ z, f z = a) ∧
        (∀ a > (0 : ℝ), ∃ c ≥ (0 : ℝ), ∀ z, ‖f z‖ ≤ c * Real.exp (‖z‖ ^ a)) ∧
        (∃ C > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          Real.log (maxModulus f r) ≤ C * φ r * Real.log r ^ 2) ∧
        ∀ γ : ℝ → ℂ, IsAsymptoticPath f γ →
          ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r)

end Erdos1115

namespace Erdos1115

/-- Negative answer to the precise linear-length question. -/
theorem erdos_1115 : MainStatement := by
  sorry

/-- Arbitrarily slow excess over logarithmic-square growth, with order zero. -/
theorem erdos_1115.variants.slow_growth_counterexample : SlowGrowthStatement := by
  sorry

end Erdos1115
