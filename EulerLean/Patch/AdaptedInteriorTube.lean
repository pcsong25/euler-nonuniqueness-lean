import EulerLean.Patch.AdaptedMomentTransport

/-!
# Actual compact adapted support tubes on interior physical intervals

Source PDF pp.78--79. The selected tube is the existing actual full
compact parameter/rotating-ball image intersected with a CLOSED band in
its literal time coordinate. The original parameterPath has first
coordinate EXACTLY the physical time, so only separation and receiving
ball inclusion on the selected interval are used for domain clearance.

Actual AC center/angle/Omega paths prove compactness through the existing
full-tube theorem. Original per-time AE centered carriers and genuine
inverse coordinates put active support points in the selected tube.
No scalar regularity, moment law, prescribed center ODE or arbitrary
tube certificate is an input. No endpoint physical-domain membership is
required outside the selected interval, and no density is changed.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedInteriorTube
open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar
open scoped Topology

def tube {ι : Type*} (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ) (i : ι)
    (R a c : ℝ) : Set (Parameters ι × Plane) :=
  AdaptedMomentTransport.tube b θ Ω i R ∩ {p | p.1.1 ∈ Icc a c}

theorem isCompact_tube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 1)
    (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1)
    (i : ι) (R a c : ℝ) : IsCompact (tube b θ Ω i R a c) :=
  (AdaptedMomentTransport.isCompact_tube hb hθ hΩ i R).inter_right
    (isClosed_Icc.preimage continuous_fst.fst)

theorem ae_mem_tube {ι : Type*} {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} (i : ι)
    {μ : ℝ → Plane → ℝ} {R a c t : ℝ} (ha : 0 ≤ a) (hc : c ≤ 1) (ht : t ∈ Icc a c)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i t) R → μ t x = 0) :
    ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 →
      (parameterPath b θ Ω t, x) ∈ tube b θ Ω i R a c := by
  have ht0 : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hc⟩
  filter_upwards [AdaptedMomentTransport.ae_mem_tube (b := b) (θ := θ) (Ω := Ω) i ht0 hs]
    with x hx
  intro hn
  exact ⟨hx hn, ht⟩

theorem tube_subset_domain {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ} (i : ι) {R r ell a c : ℝ}
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hsep : ∀ t ∈ Icc a c, ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {U : Set (ℝ × Plane)}
    (hU : ∀ t ∈ Icc a c, ∀ x : Plane, ‖x - b i t‖ < r → (t, x) ∈ U) :
    tube b θ Ω i R a c ⊆ domain i U := by
  rintro p ⟨⟨⟨t, y⟩, ⟨_, hy⟩, rfl⟩, htime⟩
  change t ∈ Icc a c at htime
  have hyn : ‖y‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hx : ‖CenteredRotatingDensity.coordinates (b i t) (θ t) y - b i t‖ < r := by
    rw [CenteredRotatingDensity.norm_coordinates_sub]
    exact hyn.trans_lt hRr
  exact mem_domain_of_separation i hell hrl (hsep t htime) hx
    (hU t htime _ hx) (hU t htime _ (by
      simpa only [AdaptedMomentTransport.tubeMap, parameterPath, sub_self, norm_zero] using hr))

theorem exists_local_tube {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 1)
    (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1)
    (i : ι) {μ : ℝ → Plane → ℝ} {R r ell a c : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Ioo (0 : ℝ) 1)
    (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hsep : ∀ t ∈ Icc a c, ∀ j, j ≠ i → ell ≤ ‖b i t - b j t‖)
    {U : Set (ℝ × Plane)}
    (hU : ∀ t ∈ Icc a c, ∀ x : Plane, ‖x - b i t‖ < r → (t, x) ∈ U)
    (hs : ∀ t ∈ Icc a c, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b i t) R → μ t x = 0) :
    ∃ K : Set (Parameters ι × Plane), IsCompact K ∧ K ⊆ domain i U ∧
      ∀ t ∈ Icc a c, ∀ᵐ x ∂(volume : Measure Plane), μ t x ≠ 0 →
        (parameterPath b θ Ω t, x) ∈ K :=
  ⟨tube b θ Ω i R a c, isCompact_tube hb hθ hΩ i R a c,
    tube_subset_domain i hr hell hrl hRr hsep hU,
    fun t ht => ae_mem_tube i ha.1.le hc.2.le ht (hs t ht)⟩

end EulerLean.Patch.AdaptedInteriorTube
