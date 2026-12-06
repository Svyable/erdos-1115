module

public import Erdos1115.Bridge

@[expose] public section

open Filter Set MeasureTheory Asymptotics
open scoped ENNReal Topology

namespace Erdos1115

/-- Cap the prescribed divergent excess by log r. The imported construction
then has log M(r) ≤ (log r)^3, and hence order zero. -/
theorem order_zero_threshold : SlowGrowthStatement := by
  intro φ hφ
  let ψ : ℝ → ℝ := fun r => min (φ r) (Real.log r)
  have hψ : Tendsto ψ atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hφ.eventually_ge_atTop b, Real.tendsto_log_atTop.eventually_ge_atTop b] with r h₁ h₂
    exact le_min h₁ h₂
  let f := Erdos1115Imported.counterexampleFunction ψ hψ
  have hf : Differentiable ℂ f := Erdos1115Imported.counterexampleFunction_differentiable ψ hψ
  obtain ⟨z, w, hne⟩ := Erdos1115Imported.counterexampleFunction_nonconstant ψ hψ
  refine ⟨f, hf, ?_, ?_, ?_, no_linear_of_barriers hf.continuous
    (Erdos1115Imported.counterexampleFunction_hasEscapingBarriers ψ hψ)⟩
  · rintro ⟨c, hc⟩
    exact hne ((hc z).trans (hc w).symm)
  · intro a ha
    have hsmall := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) ha).bound
      (show (0 : ℝ) < 1 by norm_num)
    obtain ⟨R, hR⟩ := eventually_atTop.1 hsmall
    let B := max (max 1 R) (Erdos1115Imported.constructionActivation ψ hψ 0)
    have hB : 0 ≤ B := (zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _)
    refine ⟨Real.exp (B ^ a), (Real.exp_pos _).le, ?_⟩
    intro z
    let r := max B ‖z‖
    have hr1 : 1 ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hrR : R ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
    have hract : Erdos1115Imported.constructionActivation ψ hψ 0 ≤ r :=
      (le_max_right _ _).trans (le_max_left _ _)
    have hlog : 0 ≤ Real.log r := Real.log_nonneg hr1
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    have hpow := hR r hrR
    have hcube : Real.log r ^ (3 : ℕ) ≤ r ^ a := by
      simpa [Real.rpow_natCast, abs_of_nonneg hlog, Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
        Real.norm_of_nonneg (Real.rpow_nonneg hr0 _)] using hpow
    have hψle : ψ r ≤ Real.log r := min_le_right _ _
    have hbound : ψ r * (Real.log r) ^ 2 ≤ r ^ a := by
      calc
        _ ≤ Real.log r * (Real.log r) ^ 2 := mul_le_mul_of_nonneg_right hψle (sq_nonneg _)
        _ = Real.log r ^ (3 : ℕ) := by ring
        _ ≤ _ := hcube
    have hrpow : r ^ a ≤ B ^ a + ‖z‖ ^ a := by
      dsimp [r]
      rcases le_total B ‖z‖ with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hB _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      ‖f z‖ ≤ Real.exp (ψ r * (Real.log r) ^ 2) :=
        Erdos1115Imported.counterexampleFunction_pointwise_growth ψ hψ hract (le_max_right _ _)
      _ ≤ Real.exp (r ^ a) := Real.exp_le_exp.mpr hbound
      _ ≤ Real.exp (B ^ a + ‖z‖ ^ a) := Real.exp_le_exp.mpr hrpow
      _ = _ := Real.exp_add _ _
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [eventually_ge_atTop (Erdos1115Imported.constructionActivation ψ hψ 0)] with r hr
    have h := Erdos1115Imported.counterexampleFunction_maximumModulus_growth ψ hψ hr
    change Real.log (maxModulus f r) ≤ ψ r * Real.log r ^ 2 at h
    simpa only [one_mul] using h.trans (mul_le_mul_of_nonneg_right
      (min_le_left (φ r) (Real.log r)) (sq_nonneg _))

end Erdos1115
