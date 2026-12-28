module

public import Erdos1115.Imported.GoldbergEremenko

@[expose] public section

/-!
# Common radii for bounded-value length barriers

The imported Gol'dberg–Eremenko certificate `HasEscapingBarriers` is used upstream only to
refute `ℓ(r) = O(r)` for each asymptotic path separately. This module extracts the stronger
quantifier order already implicit in the certificate (research/generic-escape-barriers.md §2):
the barrier radii `outer n` are fixed by `f` alone, and along that single sequence the
length ratio tends to infinity for *every* speed-at-most-one escaping curve on which
`‖f‖ > 1` eventually — no requirement that `‖f(γ t)‖ → ∞`. The profile `h` is arbitrary
(positive at the barrier radii; no monotonicity or continuity).

No new analytic input: this is the purely geometric/filter step, stated generally.
-/

open Filter

namespace Erdos1115Imported

/-- Bounded-value walls whose unavoidable cost beats an arbitrary profile `h` at the
outer radii. `HasEscapingBarriers` is the case `h = id`. -/
def HasEscapingBarriersFor (h : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ (S : ℕ → Set ℂ) (inner outer cost : ℕ → ℝ),
    (∀ n, 0 < h (outer n)) ∧
    Tendsto inner atTop atTop ∧
    Tendsto (fun n ↦ cost n / h (outer n)) atTop atTop ∧
    ∀ n, (∀ z ∈ S n, ‖f z‖ ≤ 1) ∧
      IsLengthBarrier (S n) (inner n) (outer n) (cost n)

theorem hasEscapingBarriersFor_id_of_hasEscapingBarriers {f : ℂ → ℂ}
    (hf : HasEscapingBarriers f) : HasEscapingBarriersFor id f := by
  obtain ⟨S, inner, outer, cost, hpos, hinner, -, hratio, hwall⟩ := hf
  exact ⟨S, inner, outer, cost, hpos, hinner, hratio, hwall⟩

/-- Eventually every barrier cost is paid by any eligible curve. -/
theorem eventually_cost_le_lengthInDisc {f : ℂ → ℂ}
    {S : ℕ → Set ℂ} {inner outer cost : ℕ → ℝ}
    (hinner : Tendsto inner atTop atTop)
    (hwall : ∀ n, (∀ z ∈ S n, ‖f z‖ ≤ 1) ∧
      IsLengthBarrier (S n) (inner n) (outer n) (cost n))
    {γ : ℝ → ℂ} (hLip : IsArcLengthPath γ)
    (hesc : Tendsto (fun t ↦ ‖γ t‖) atTop atTop)
    (hbig : ∀ᶠ t in atTop, 1 < ‖f (γ t)‖) :
    ∀ᶠ n : ℕ in atTop, cost n ≤ lengthInDisc γ (outer n) := by
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hbig
  let t₁ : ℝ := max t₀ 0
  filter_upwards [hinner.eventually (eventually_gt_atTop ‖γ t₁‖)] with n hn
  refine (hwall n).2 γ hLip hesc t₁ (le_max_right _ _) hn ?_
  intro t ht hmem
  exact (not_lt_of_ge ((hwall n).1 _ hmem)) (ht₀ t (le_trans (le_max_left _ _) ht))

/-- **Common radii.** One sequence of radii, depending only on `f`, along which
`lengthInDisc γ (outer n) / h (outer n) → ∞` for every speed-at-most-one escaping curve
with `‖f ∘ γ‖ > 1` eventually. -/
theorem tendsto_lengthInDisc_div_of_hasEscapingBarriersFor {h : ℝ → ℝ} {f : ℂ → ℂ}
    (hf : HasEscapingBarriersFor h f) :
    ∃ outer : ℕ → ℝ, (∀ n, 0 < h (outer n)) ∧
      ∀ γ : ℝ → ℂ, IsArcLengthPath γ → Tendsto (fun t ↦ ‖γ t‖) atTop atTop →
        (∀ᶠ t in atTop, 1 < ‖f (γ t)‖) →
        Tendsto (fun n ↦ lengthInDisc γ (outer n) / h (outer n)) atTop atTop := by
  obtain ⟨S, inner, outer, cost, hpos, hinner, hratio, hwall⟩ := hf
  refine ⟨outer, hpos, fun γ hLip hesc hbig ↦ ?_⟩
  refine tendsto_atTop_mono' atTop ?_ hratio
  filter_upwards [eventually_cost_le_lengthInDisc hinner hwall hLip hesc hbig]
    with n hn
  exact div_le_div_of_nonneg_right hn (hpos n).le

/-- Linear profile: the Gol'dberg–Eremenko certificate yields one sequence `r_n → ∞`,
fixed by `f`, with `ℓ_γ(r_n)/r_n → ∞` simultaneously for every eligible curve, in particular
for every asymptotic path. -/
theorem common_radii_of_hasEscapingBarriers {f : ℂ → ℂ} (hf : HasEscapingBarriers f) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      ∀ γ : ℝ → ℂ, IsArcLengthPath γ → Tendsto (fun t ↦ ‖γ t‖) atTop atTop →
        (∀ᶠ t in atTop, 1 < ‖f (γ t)‖) →
        Tendsto (fun n ↦ lengthInDisc γ (r n) / r n) atTop atTop := by
  obtain ⟨S, inner, outer, cost, hpos, hinner, houter, hratio, hwall⟩ := hf
  refine ⟨outer, hpos, houter, fun γ hLip hesc hbig ↦ ?_⟩
  refine tendsto_atTop_mono' atTop ?_ hratio
  filter_upwards [eventually_cost_le_lengthInDisc hinner hwall hLip hesc hbig]
    with n hn
  exact div_le_div_of_nonneg_right hn (hpos n).le

/-- Asymptotic paths are eligible curves. -/
theorem common_radii_asymptoticPath {f : ℂ → ℂ} (hf : HasEscapingBarriers f) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ γ : ℝ → ℂ, IsAsymptoticPath f γ →
        Tendsto (fun n ↦ lengthInDisc γ (r n) / r n) atTop atTop := by
  obtain ⟨r, -, hr, hmain⟩ := common_radii_of_hasEscapingBarriers hf
  exact ⟨r, hr, fun γ hγ ↦ hmain γ hγ.1 hγ.2.1 (hγ.2.2.eventually (eventually_gt_atTop 1))⟩

end Erdos1115Imported
