module

public import Erdos1115.Statement
public import Erdos1115.Imported.GoldbergEremenko

@[expose] public section

open Filter Set MeasureTheory Asymptotics
open scoped ENNReal NNReal Topology

namespace Erdos1115

/-- A curve given by its arclength has displacement at most elapsed time. -/
theorem dist_le_duration {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : dist (γ a) (γ b) ≤ b - a := by
  have hh := eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [hγ a b ha hab, edist_dist] at hh
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa [ENNReal.toReal_ofReal, dist_nonneg, sub_nonneg.mpr hab] using h

def extendPath (γ : ℝ → ℂ) (t : ℝ) : ℂ := γ (max t 0)

theorem extendPath_eq {γ : ℝ → ℂ} {t : ℝ} (ht : 0 ≤ t) :
    extendPath γ t = γ t := by simp [extendPath, max_eq_left ht]

theorem extendPath_lipschitz {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ) :
    LipschitzWith 1 (extendPath γ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, extendPath]
  have hmax : dist (max x 0) (max y 0) ≤ dist x y := by
    simpa only [NNReal.coe_one, dist_prod_same_right, one_mul] using
      (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_max (x, (0 : ℝ)) (y, (0 : ℝ)))
  rcases le_total (max x 0) (max y 0) with h | h
  · calc
      _ ≤ max y 0 - max x 0 := dist_le_duration hγ (le_max_right _ _) h
      _ = dist (max x 0) (max y 0) := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      _ ≤ dist x y := hmax
  · rw [dist_comm (γ (max x 0))]
    calc
      _ ≤ max x 0 - max y 0 := dist_le_duration hγ (le_max_right _ _) h
      _ = dist (max x 0) (max y 0) := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      _ ≤ dist x y := hmax

theorem escape_of_values {f : ℂ → ℂ} (hf : Continuous f) {γ : ℝ → ℂ}
    (h : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) :
    Tendsto (fun t => ‖γ t‖) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  have hc := (isCompact_closedBall (0 : ℂ) (max R 0)).image hf.norm
  obtain ⟨B, hB⟩ := hc.bddAbove
  filter_upwards [h.eventually_gt_atTop B] with t ht
  by_contra hn
  have hm : γ t ∈ Metric.closedBall (0 : ℂ) (max R 0) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lt_of_not_ge hn).le.trans (le_max_left _ _)
  exact (not_lt_of_ge (hB ⟨γ t, hm, rfl⟩)) ht

theorem extendPath_asymptotic {f : ℂ → ℂ} (hf : Continuous f)
    {γ : ℝ → ℂ} (hγ : IsAsymptoticPath f γ) :
    Erdos1115Imported.IsAsymptoticPath f (extendPath γ) := by
  have hv : Tendsto (fun t => ‖f (extendPath γ t)‖) atTop atTop := by
    apply hγ.2.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [extendPath_eq ht]
  exact ⟨extendPath_lipschitz hγ.1, escape_of_values hf hv, hv⟩

theorem extendPath_length (γ : ℝ → ℂ) (r : ℝ) :
    Erdos1115Imported.lengthInDisc (extendPath γ) r = (lengthInDisc γ r).toReal := by
  unfold Erdos1115Imported.lengthInDisc lengthInDisc
  congr 2
  ext t
  constructor
  · rintro ⟨ht, h⟩
    exact ⟨ht, by simpa [extendPath_eq ht] using h⟩
  · rintro ⟨ht, h⟩
    exact ⟨ht, by simpa [extendPath_eq ht] using h⟩

theorem extendPath_linear {γ : ℝ → ℂ}
    (h : ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r)) :
    Erdos1115Imported.HasLinearLength (extendPath γ) := by
  obtain ⟨C, hC⟩ := h
  unfold Erdos1115Imported.HasLinearLength
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with r hr hr0
  rw [extendPath_length, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hr0]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  calc
    _ ≤ (ENNReal.ofReal (C * r)).toReal := hh
    _ ≤ max C 0 * r := by
      rw [ENNReal.toReal_ofReal']
      exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0)
        (mul_nonneg (le_max_right _ _) hr0)

/-- Transport the imported obstruction to exact upstream arc-length paths. -/
theorem no_linear_of_barriers {f : ℂ → ℂ} (hf : Continuous f)
    (hb : Erdos1115Imported.HasEscapingBarriers f) :
    ∀ γ : ℝ → ℂ, IsAsymptoticPath f γ →
      ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r) := by
  intro γ hγ hlin
  exact Erdos1115Imported.not_hasLinearLength_of_hasEscapingBarriers hb
    (extendPath_asymptotic hf hγ) (extendPath_linear hlin)

end Erdos1115
