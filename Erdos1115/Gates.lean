module

public import Erdos1115.Defs

/-!
# Gate barriers force long asymptotic paths

This file proves the geometric half of the barrier argument for Erdős Problem 1115.

If a continuous `f : ℂ → ℂ` has `k` alternating gate barriers at scale `R`
(`Erdos1115.GateBarrier`), then every asymptotic path that starts its tail inside `|z| ≤ R`
spends parameter time at least `2(k-1)R` in the disc `|z| < 3R`. If `f` has gate barriers at
arbitrarily large scales with arbitrarily many gates (`Erdos1115.HasGateBarriers`), no
asymptotic path of `f` has `lengthInDisc γ r = O(r)`.

The analytic half, an entire function of finite order with `HasGateBarriers`, is the classical
barrier construction of Gol'dberg and Eremenko (Mat. Sb. 1979, Theorem 1); its alternating-gate
version needs polynomial (Runge) approximation and an infinite product. It is not proved here.

The lemmas `dist_le_duration`, `duration_le_lengthInDisc` and `duration_ge_of_crossings` are
adapted from `Erdos514/PathLength.lean` in `Svyable/erdos-514` (PR #16, Apache-2.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace Erdos1115

/-- Arc length parametrization gives the elementary endpoint bound. -/
theorem dist_le_duration {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : dist (γ a) (γ b) ≤ b - a := by
  have hh := eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [hγ a b ha hab, edist_dist] at hh
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa [ENNReal.toReal_ofReal, dist_nonneg, sub_nonneg.mpr hab] using h

/-- An arc-length parametrized path is `1`-Lipschitz, hence continuous, on `[0, ∞)`. -/
theorem continuousOn_Ici {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ) :
    ContinuousOn γ (Ici 0) := by
  have hL : LipschitzOnWith 1 γ (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    simp only [NNReal.coe_one, one_mul]
    rcases le_total x y with hxy | hxy
    · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact dist_le_duration hγ hx hxy
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact dist_le_duration hγ hy hxy
  exact hL.continuousOn

/-- An interval of parameter times in the disc contributes its full duration. -/
theorem duration_le_lengthInDisc {γ : ℝ → ℂ} {a b r : ℝ}
    (ha : 0 ≤ a) (hinside : ∀ t ∈ Icc a b, ‖γ t‖ < r) :
    ENNReal.ofReal (b - a) ≤ lengthInDisc γ r := by
  rw [← Real.volume_Icc]
  exact measure_mono (fun t ht => ⟨ha.trans ht.1, hinside t ht⟩)

/-- Many ordered, separated crossings force a long parameter segment. -/
theorem duration_ge_of_crossings {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ)
    (t : ℕ → ℝ) (D : ℝ) (k : ℕ) (ht : ∀ i, 0 ≤ t i)
    (horder : ∀ i < k, t i ≤ t (i + 1))
    (hsep : ∀ i < k, D ≤ dist (γ (t i)) (γ (t (i + 1)))) :
    (k : ℝ) * D ≤ t k - t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (fun i hi => horder i (Nat.lt_succ_of_lt hi))
        (fun i hi => hsep i (Nat.lt_succ_of_lt hi))
      have hnext := (hsep k (Nat.lt_succ_self k)).trans
        (dist_le_duration hγ (ht k) (horder k (Nat.lt_succ_self k)))
      push_cast
      linarith

/-- An asymptotic path of a continuous function leaves every disc for good. -/
theorem eventually_lt_norm {f : ℂ → ℂ} (hf : Continuous f) {γ : ℝ → ℂ}
    (hγ : IsAsymptoticPath f γ) (R : ℝ) : ∀ᶠ t in atTop, R < ‖γ t‖ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hf.continuousOn
  filter_upwards [hγ.2.eventually_gt_atTop B] with t ht
  by_contra hle
  push Not at hle
  have hmem : γ t ∈ Metric.closedBall (0 : ℂ) R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hle
  exact absurd (hB _ hmem) (not_le.mpr ht)

/-- First hitting time of a circle by a path that is continuous on `[0, ∞)`. -/
theorem exists_first_hit {γ : ℝ → ℂ} (hc : ContinuousOn γ (Ici 0)) {T s t₁ : ℝ}
    (hT : 0 ≤ T) (hs : ‖γ T‖ < s) (ht₁ : T ≤ t₁) (hs₁ : s ≤ ‖γ t₁‖) :
    ∃ τ, T ≤ τ ∧ ‖γ τ‖ = s ∧ ∀ u, T ≤ u → u < τ → ‖γ u‖ < s := by
  have hcI : ContinuousOn (fun t => ‖γ t‖) (Icc T t₁) :=
    (hc.mono fun x hx => hT.trans hx.1).norm
  set S : Set ℝ := Icc T t₁ ∩ (fun t => ‖γ t‖) ⁻¹' Ici s with hS
  have hSc : IsClosed S := hcI.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, hs₁⟩
  have hSbdd : BddBelow S := ⟨T, fun x hx => hx.1.1⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
  have hTτ : T ≤ τ := hτS.1.1
  have hbelow : ∀ u, T ≤ u → u < τ → ‖γ u‖ < s := by
    intro u hu huτ
    by_contra hge
    push Not at hge
    have huS : u ∈ S := ⟨⟨hu, huτ.le.trans hτS.1.2⟩, hge⟩
    exact absurd (csInf_le hSbdd huS) (not_le.mpr huτ)
  refine ⟨τ, hTτ, ?_, hbelow⟩
  have hIVT : s ∈ Icc ‖γ T‖ ‖γ τ‖ := ⟨hs.le, hτS.2⟩
  obtain ⟨c, hc', hcs⟩ := intermediate_value_Icc hTτ
    (hcI.mono (Icc_subset_Icc le_rfl hτS.1.2)) hIVT
  have hcS : c ∈ S := ⟨⟨hc'.1, hc'.2.trans hτS.1.2⟩, by simp [hcs]⟩
  have hτc : τ ≤ c := csInf_le hSbdd hcS
  rw [le_antisymm hc'.2 hτc] at hcs
  exact hcs

/-- On a circle of a gate barrier, a point where `‖f‖ > 1` lies in its gate. -/
theorem gate_re {f : ℂ → ℂ} {k : ℕ} {R : ℝ} {ρ : ℕ → ℝ}
    (hb : ∀ j < k, ∀ z : ℂ, ‖z‖ = R * ρ j →
      (Even j → z.re ≤ R * ρ j / 2 → ‖f z‖ ≤ 1) ∧
      (Odd j → -(R * ρ j / 2) ≤ z.re → ‖f z‖ ≤ 1))
    {j : ℕ} (hj : j < k) {z : ℂ} (hz : ‖z‖ = R * ρ j) (hfz : 1 < ‖f z‖) :
    (Even j → R * ρ j / 2 < z.re) ∧ (Odd j → z.re < -(R * ρ j / 2)) := by
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · by_contra h
    exact absurd ((hb j hj z hz).1 he (not_lt.mp h)) (not_le.mpr hfz)
  · by_contra h
    exact absurd ((hb j hj z hz).2 ho (not_lt.mp h)) (not_le.mpr hfz)

/-- **Gate lemma.** Let `f` be continuous with `k` gate barriers at scale `R`, and let `γ` be an
asymptotic path with `‖f (γ t)‖ > 1` for `t ≥ T ≥ 0` and `‖γ T‖ ≤ R`. Then `γ` spends
parameter time at least `2(k-1)R` in the disc `|z| < 3R`. -/
theorem lengthInDisc_ge_of_gateBarrier {f : ℂ → ℂ} (hf : Continuous f) {γ : ℝ → ℂ}
    (hγ : IsAsymptoticPath f γ) {k : ℕ} {R T : ℝ} (hbar : GateBarrier f k R)
    (hk : 1 ≤ k) (hT : 0 ≤ T) (hγT : ‖γ T‖ ≤ R) (hbig : ∀ t ≥ T, 1 < ‖f (γ t)‖) :
    ENNReal.ofReal (2 * ((k : ℝ) - 1) * R) ≤ lengthInDisc γ (3 * R) := by
  obtain ⟨hR, ρ, hmono, hρ, hb⟩ := hbar
  have hc := continuousOn_Ici hγ.1
  -- first hitting times of every circle
  have hhit : ∀ j : ℕ, ∃ τ, T ≤ τ ∧ ‖γ τ‖ = R * ρ j ∧
      ∀ u, T ≤ u → u < τ → ‖γ u‖ < R * ρ j := by
    intro j
    have hlt : ‖γ T‖ < R * ρ j := by nlinarith [(hρ j).1]
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (eventually_lt_norm hf hγ (R * ρ j))
    exact exists_first_hit hc hT hlt (le_max_right t₀ T)
      (ht₀ _ (le_max_left _ _)).le
  choose τ hτT hτs hτb using hhit
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => hT.trans (hτT i)
  have horder : ∀ i, τ i ≤ τ (i + 1) := by
    intro i
    by_contra h
    push Not at h
    have h1 := hτb i _ (hτT (i + 1)) h
    rw [hτs (i + 1)] at h1
    have : ρ i < ρ (i + 1) := hmono (Nat.lt_succ_self i)
    nlinarith
  -- consecutive gate points are at distance at least `2R`
  have hsep : ∀ i < k - 1, 2 * R ≤ dist (γ (τ i)) (γ (τ (i + 1))) := by
    intro i hi
    have hi1 : i + 1 < k := by omega
    have hi0 : i < k := by omega
    have g0 := gate_re hb hi0 (hτs i) (hbig _ (hτT i))
    have g1 := gate_re hb hi1 (hτs (i + 1)) (hbig _ (hτT (i + 1)))
    have hre : |(γ (τ i)).re - (γ (τ (i + 1))).re| ≤ dist (γ (τ i)) (γ (τ (i + 1))) := by
      rw [dist_eq_norm, ← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hρi := (hρ i).1
    have hρi1 := (hρ (i + 1)).1
    rcases Nat.even_or_odd i with he | ho
    · have a := g0.1 he
      have b := g1.2 (he.add_one)
      have : 2 * R ≤ (γ (τ i)).re - (γ (τ (i + 1))).re := by nlinarith
      exact this.trans ((le_abs_self _).trans hre)
    · have a := g0.2 ho
      have b := g1.1 (ho.add_one)
      have : 2 * R ≤ (γ (τ (i + 1))).re - (γ (τ i)).re := by nlinarith
      have habs : (γ (τ (i + 1))).re - (γ (τ i)).re ≤
          |(γ (τ i)).re - (γ (τ (i + 1))).re| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
  have hdur := duration_ge_of_crossings hγ.1 τ (2 * R) (k - 1) hτ0
    (fun i _ => horder i) hsep
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hcast] at hdur
  -- the whole segment `[τ 0, τ (k-1)]` stays inside `|z| < 3R`
  have hinside : ∀ t ∈ Icc (τ 0) (τ (k - 1)), ‖γ t‖ < 3 * R := by
    intro t ht
    have h3 : R * ρ (k - 1) < 3 * R := by nlinarith [(hρ (k - 1)).2]
    rcases eq_or_lt_of_le ht.2 with heq | hlt
    · rw [heq, hτs]; exact h3
    · exact (hτb _ t ((hτT 0).trans ht.1) hlt).trans h3
  calc ENNReal.ofReal (2 * ((k : ℝ) - 1) * R)
      ≤ ENNReal.ofReal (τ (k - 1) - τ 0) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)
    _ ≤ lengthInDisc γ (3 * R) := duration_le_lengthInDisc (hτ0 0) hinside

/-- **Gate barriers rule out linear length.** If a continuous `f` has gate barriers with
arbitrarily many gates at arbitrarily large scales, then no asymptotic path of `f` has
`lengthInDisc γ r ≤ C r` for all large `r`. -/
theorem no_linear_asymptotic_path_of_gateBarriers {f : ℂ → ℂ} (hf : Continuous f)
    (hb : HasGateBarriers f) (γ : ℝ → ℂ) (hγ : IsAsymptoticPath f γ) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ ENNReal.ofReal (C * r) := by
  rintro ⟨C, hC⟩
  obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hC
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hγ.2.eventually_gt_atTop 1)
  set T := max T₀ 0
  have hT : 0 ≤ T := le_max_right _ _
  have hbig : ∀ t ≥ T, 1 < ‖f (γ t)‖ := fun t ht => hT₀ t ((le_max_left _ _).trans ht)
  set k : ℕ := ⌈3 * |C|⌉₊ + 2
  obtain ⟨R, hRN, hbar⟩ := hb k (max 1 (max r₀ ‖γ T‖))
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hRN
  have hRr : r₀ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hRN
  have hRγ : ‖γ T‖ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans hRN
  have hk : 1 ≤ k := by omega
  have hlow := lengthInDisc_ge_of_gateBarrier hf hγ hbar hk hT hRγ hbig
  have hup := hr₀ (3 * R) (by linarith)
  have hle := ENNReal.ofReal_le_ofReal_iff'.1 (hlow.trans hup)
  have hkC : 3 * |C| + 1 ≤ (k : ℝ) - 1 := by
    have := Nat.le_ceil (3 * |C|)
    simp only [k]; push_cast; linarith
  rcases hle with h | h
  · nlinarith [le_abs_self C, abs_nonneg C]
  · nlinarith [abs_nonneg C]

/-- Length in the closed disc is at most length in the open disc of twice the radius, so the
closed-disc obstruction of Gol'dberg and Eremenko transfers to `lengthInDisc`. -/
theorem lengthInClosedDisc_le {γ : ℝ → ℂ} {r : ℝ} (hr : 0 < r) :
    volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ ≤ r} ≤ lengthInDisc γ (2 * r) :=
  measure_mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩

end Erdos1115
