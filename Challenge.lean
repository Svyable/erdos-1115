module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Erdős Problem 1115: statements

This is the surface a reader should audit. It imports only Mathlib.

[erdosproblems.com/1115](https://www.erdosproblems.com/1115) (Hayman's Problem 2.41) asks whether
every entire function of finite order has an asymptotic path `Γ` whose length `ℓ(r)` in
`|z| < r` satisfies `ℓ(r) ≪ r`. Gol'dberg and Eremenko (Mat. Sb. 1979) proved that the answer is
no. Formal Conjectures records this as `Erdos1115.erdos_1115` (see `Target.lean`).

**That theorem is not proved in this repository.** This file states two results that are:

1. `no_linear_asymptotic_path_of_gateBarriers`: if a continuous `f` has alternating gate barriers
   with arbitrarily many gates at arbitrarily large scales (`HasGateBarriers`), then no asymptotic
   path of `f` has `lengthInDisc γ r ≤ C r` for all large `r`.
2. `erdos_1115_of_gateBarriers`: the Formal Conjectures statement follows from the existence of
   one nonconstant entire function of finite order with gate barriers.

The remaining step, constructing such a function, is the classical barrier construction
(polynomial approximation on disc-and-arc compacta plus an infinite product). It is the open
formalization target of this project.

The definitions `Erdos516.OfFiniteOrder`, `IsArcLengthParam`, `IsAsymptoticPath` and
`lengthInDisc` are copied from Google DeepMind's Formal Conjectures project (Apache-2.0).
`GateBarrier` and `HasGateBarriers` are this project's.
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

/-- `f` has `k` alternating gate barriers at scale `R`. There are radii
`2R < Rρ₀ < Rρ₁ < ⋯ < 3R`. On the circle of radius `Rρⱼ`, `‖f‖ ≤ 1` everywhere except in an
open gate: for even `j` the gate is `Re z > Rρⱼ/2`, for odd `j` it is `Re z < -Rρⱼ/2`. -/
def GateBarrier (f : ℂ → ℂ) (k : ℕ) (R : ℝ) : Prop :=
  0 < R ∧ ∃ ρ : ℕ → ℝ, StrictMono ρ ∧ (∀ j, 2 < ρ j ∧ ρ j < 3) ∧
    ∀ j < k, ∀ z : ℂ, ‖z‖ = R * ρ j →
      (Even j → z.re ≤ R * ρ j / 2 → ‖f z‖ ≤ 1) ∧
      (Odd j → -(R * ρ j / 2) ≤ z.re → ‖f z‖ ≤ 1)

/-- `f` has arbitrarily many gate barriers at arbitrarily large scales. -/
def HasGateBarriers (f : ℂ → ℂ) : Prop :=
  ∀ k : ℕ, ∀ N : ℝ, ∃ R ≥ N, GateBarrier f k R

/-- Gate barriers rule out linear length for every asymptotic path. -/
theorem no_linear_asymptotic_path_of_gateBarriers {f : ℂ → ℂ} (hf : Continuous f)
    (hb : HasGateBarriers f) (γ : ℝ → ℂ) (hγ : IsAsymptoticPath f γ) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r) := by
  sorry

/-- The Formal Conjectures statement of Erdős 1115, conditional only on the existence of a
nonconstant entire function of finite order with gate barriers. -/
theorem erdos_1115_of_gateBarriers
    (h : ∃ f : ℂ → ℂ, Erdos516.OfFiniteOrder f ∧ (¬ ∃ a : ℂ, ∀ z, f z = a) ∧
      HasGateBarriers f) :
    ¬ ∀ f : ℂ → ℂ, Erdos516.OfFiniteOrder f → (¬ ∃ a : ℂ, ∀ z, f z = a) →
      ∃ γ : ℝ → ℂ, IsAsymptoticPath f γ ∧
        ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r) := by
  sorry

end Erdos1115
