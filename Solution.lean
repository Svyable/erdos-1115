module

public import Erdos1115.OrderZero
public import Erdos1115.CommonRadii

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal

namespace Erdos1115

theorem erdos_1115 : MainStatement := by
  intro h
  obtain ⟨f, hf, hn, hz, _, hbad⟩ :=
    order_zero_threshold (fun r : ℝ => r) tendsto_id
  obtain ⟨c, hc, hg⟩ := hz 1 zero_lt_one
  have hfinite : Erdos516.OfFiniteOrder f :=
    ⟨hf, c, hc, 1, zero_le_one, fun z => by simpa [Real.rpow_one, pow_one] using hg z⟩
  obtain ⟨γ, hγ, hlin⟩ := h f hfinite hn
  exact hbad γ hγ hlin

theorem erdos_1115.variants.slow_growth_counterexample : SlowGrowthStatement :=
  order_zero_threshold

end Erdos1115
