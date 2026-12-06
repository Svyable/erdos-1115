module

public import Erdos1115

/-!
# Erdős Problem 1115: proofs

Every theorem of `Challenge.lean` is available here under the same name and statement.
`no_linear_asymptotic_path_of_gateBarriers` is proved in `Erdos1115.Gates`; the reduction
`erdos_1115_of_gateBarriers` is proved below. The definitions come from `Erdos1115.Defs`.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace Erdos1115

theorem erdos_1115_of_gateBarriers
    (h : ∃ f : ℂ → ℂ, Erdos516.OfFiniteOrder f ∧ (¬ ∃ a : ℂ, ∀ z, f z = a) ∧
      HasGateBarriers f) :
    ¬ ∀ f : ℂ → ℂ, Erdos516.OfFiniteOrder f → (¬ ∃ a : ℂ, ∀ z, f z = a) →
      ∃ γ : ℝ → ℂ, IsAsymptoticPath f γ ∧
        ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨f, hf, hnc, hb⟩ := h
  intro hall
  obtain ⟨γ, hγ, hC⟩ := hall f hf hnc
  exact no_linear_asymptotic_path_of_gateBarriers hf.1.continuous hb γ hγ hC

end Erdos1115
