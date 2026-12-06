module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Erdős Problem 1115: the open formalization target

The statement below is `Erdos1115.erdos_1115` from Google DeepMind's Formal Conjectures project
(`FormalConjectures/ErdosProblems/1115.lean`, Apache-2.0), with the definitions it uses. The
mathematics is classical (Gol'dberg and Eremenko, 1979). **No proof is given here.** This module
is not a default build target and is not part of the comparator configuration. When a
nonconstant entire function of finite order with `HasGateBarriers` has been constructed in
Lean, `Solution.erdos_1115_of_gateBarriers` proves this statement in one line.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace Erdos516

/-- An entire function `f` is said to be of finite order if there exist numbers c, a ≥ 0
such that for all `z`, `‖f z‖ ≤ c * rexp (‖z‖ ^ a)`. -/
def OfFiniteOrder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (f : E → F) : Prop :=
  Differentiable ℂ f ∧ ∃ c ≥ 0, ∃ a ≥ 0, ∀ z, ‖f z‖ ≤ c * Real.exp (‖z‖ ^ a)

end Erdos516

namespace Erdos1115

/-- A function `γ : ℝ → ℂ` is parametrised by arc length on `[0, ∞)`: for all `0 ≤ a ≤ b` the
variation of `γ` on `[a, b]` is `b - a`. -/
def IsArcLengthParam (γ : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)

/-- `γ` (arc length parametrised on `[0, ∞)`) is an asymptotic path of `f`:
$f(\gamma(t))\to\infty$ as $t\to\infty$. -/
def IsAsymptoticPath (f : ℂ → ℂ) (γ : ℝ → ℂ) : Prop :=
  IsArcLengthParam γ ∧ Tendsto (fun t : ℝ ↦ ‖f (γ t)‖) atTop atTop

/-- The length $\ell(r)$ of the path `γ` in the disc $\lvert z\rvert<r$, that is, the Lebesgue
measure of $\{t\ge 0 : \lvert\gamma(t)\rvert<r\}$, counted with multiplicity. -/
noncomputable def lengthInDisc (γ : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

theorem erdos_1115 :
    ¬ ∀ f : ℂ → ℂ, Erdos516.OfFiniteOrder f → (¬ ∃ a : ℂ, ∀ z, f z = a) →
      ∃ γ : ℝ → ℂ, IsAsymptoticPath f γ ∧
        ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r) := by
  sorry

end Erdos1115
