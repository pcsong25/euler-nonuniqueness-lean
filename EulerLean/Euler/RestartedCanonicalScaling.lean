import EulerLean.Euler.CanonicalSpatialFlowScaling
import EulerLean.Euler.RestartedIntervalFlow

/-!
# Actual restart followed by the source space/time normalization

Source: (3.11), PDF page23. With a=d²/Gamma, the actual forward map is
d⁻¹ X(t₀+a s,Y(t₀,d y)), its inverse is d⁻¹ X(t₀,Y(t₀+a s,d x)), and
the velocity is (d/Gamma) u(t₀+a s,d x). Restarting on the physical
length a S and then using the proved dilation conjugacy gives an actual
regular Lagrangian flow on EXACTLY [0,S], including S=0.

The density divisor Lambda is independent of the time circulation Gamma:
Lambda=1 gives the probability components d² mu, while Lambda=Gamma gives
normalized total vorticity. Joint density AE measurability is transferred
by genuine restricted translation and space/time nonsingularity, rather
than inferred from separate time slices. No Euler momentum, Lp-path or
concentration rescaling is asserted here.
-/

noncomputable section
namespace EulerLean.Euler.RestartedCanonicalScaling

open Set Filter MeasureTheory
open scoped ENNReal Topology

open CanonicalSpatialFlowScaling (slope)

def velocity (d Γ t₀ : ℝ) (u : ℝ → Plane → Plane) (s : ℝ) (x : Plane) : Plane :=
  (d / Γ) • u (t₀ + slope d Γ * s) (d • x)

def forward (d Γ t₀ : ℝ) (X Y : ℝ → Plane → Plane) (s : ℝ) (x : Plane) : Plane :=
  d⁻¹ • X (t₀ + slope d Γ * s) (Y t₀ (d • x))

def inverse (d Γ t₀ : ℝ) (X Y : ℝ → Plane → Plane) (s : ℝ) (x : Plane) : Plane :=
  d⁻¹ • X t₀ (Y (t₀ + slope d Γ * s) (d • x))

def density (d Γ t₀ Λ : ℝ) (μ : ℝ → Plane → ℝ) (s : ℝ) : Plane → ℝ :=
  CanonicalSpatialRescaling.density d Λ (μ (t₀ + slope d Γ * s))

def component (d Γ t₀ : ℝ) (μ : ℝ → Plane → ℝ) : ℝ → Plane → ℝ :=
  density d Γ t₀ 1 μ

def vorticity (d Γ t₀ : ℝ) (ω : ℝ → Plane → ℝ) : ℝ → Plane → ℝ :=
  density d Γ t₀ Γ ω

theorem time_mem {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) S) :
    t₀ + CanonicalSpatialFlowScaling.slope d Γ * s ∈ Icc (0 : ℝ) T :=
  ⟨add_nonneg ht₀ (mul_nonneg (CanonicalSpatialFlowScaling.slope_pos hd hΓ).le hs.1),
    (add_le_add_right (mul_le_mul_of_nonneg_left hs.2
      (CanonicalSpatialFlowScaling.slope_pos hd hΓ).le) t₀).trans hEnd⟩

/-- Genuine nonsingularity of translation on the actual restricted
closed intervals, including a zero-length restart interval. -/
theorem quasiMeasurePreserving_shift {T t₀ L : ℝ} (ht₀ : 0 ≤ t₀) (hEnd : t₀ + L ≤ T) :
    Measure.QuasiMeasurePreserving (fun s : ℝ => t₀ + s)
      ((volume : Measure ℝ).restrict (Icc 0 L)) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  exact (measurePreserving_add_left (volume : Measure ℝ) t₀).quasiMeasurePreserving.restrict
    (fun s hs => ⟨add_nonneg ht₀ hs.1, (add_le_add_right hs.2 t₀).trans hEnd⟩)

/-- Original joint density measurability pulls back FIRST through
restricted translation times identity, THEN through slope times dilation. -/
theorem aestronglyMeasurable_density {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {μ : ℝ → Plane → ℝ}
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) (Λ : ℝ) :
    AEStronglyMeasurable (Function.uncurry (density d Γ t₀ Λ μ))
      (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane)) := by
  have ha := CanonicalSpatialFlowScaling.slope_pos hd hΓ
  have hp := MeasureTheory.QuasiMeasurePreserving.prodMap
    (quasiMeasurePreserving_shift ht₀ hEnd)
    (Measure.QuasiMeasurePreserving.id (volume : Measure Plane))
  have hshift : AEStronglyMeasurable (Function.uncurry (Flow.RestartedIntervalFlow.density t₀ μ))
      (((volume : Measure ℝ).restrict (Icc 0 (slope d Γ * S))).prod (volume : Measure Plane)) :=
    hμ.comp_quasiMeasurePreserving hp
  have hh := CanonicalSpatialFlowScaling.aestronglyMeasurable_density hd hΓ hshift Λ
  change AEStronglyMeasurable (Function.uncurry (density d Γ t₀ Λ μ))
    (((volume : Measure ℝ).restrict (Icc 0 (slope d Γ * S / slope d Γ))).prod
      (volume : Measure Plane)) at hh
  simpa only [mul_div_cancel_left₀ S ha.ne'] using hh

/-- Composition of the two proved flow constructions, with the physical
restart length a S cancelled to the literal normalized interval S. -/
theorem regularLagrangianFlow {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y) :
    Flow.IsInvertibleRegularLagrangianFlowOn S (velocity d Γ t₀ u)
      (forward d Γ t₀ X Y) (inverse d Γ t₀ X Y) := by
  have ha := CanonicalSpatialFlowScaling.slope_pos hd hΓ
  have hr := Flow.RestartedIntervalFlow.regularFlow hflow ht₀ (mul_nonneg ha.le hS) hEnd
  have hs := CanonicalSpatialFlowScaling.regularLagrangianFlow hd hΓ (mul_nonneg ha.le hS) hr
  change Flow.IsInvertibleRegularLagrangianFlowOn (slope d Γ * S / slope d Γ)
    (velocity d Γ t₀ u) (forward d Γ t₀ X Y) (inverse d Γ t₀ X Y) at hs
  simpa only [mul_div_cancel_left₀ S ha.ne'] using hs

/-- Actual restart transport is from the original CURRENT density at
t₀. Its density divisor is independent of the physical circulation. -/
theorem exactTransport_density {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (hμ : Flow.ExactTransportOn T μ μ₀ X) (Λ : ℝ) :
    Flow.ExactTransportOn S (density d Γ t₀ Λ μ)
      (CanonicalSpatialRescaling.density d Λ (μ t₀)) (forward d Γ t₀ X Y) := by
  have ha := CanonicalSpatialFlowScaling.slope_pos hd hΓ
  have hr := Flow.RestartedIntervalFlow.exactTransport hflow ht₀ (mul_nonneg ha.le hS) hEnd hμ
  have hs := CanonicalSpatialFlowScaling.exactTransport_density hd hΓ hr Λ
  change Flow.ExactTransportOn (slope d Γ * S / slope d Γ)
    (density d Γ t₀ Λ μ) (CanonicalSpatialRescaling.density d Λ (μ t₀))
    (forward d Γ t₀ X Y) at hs
  simpa only [mul_div_cancel_left₀ S ha.ne'] using hs

theorem exactTransport_component {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (hμ : Flow.ExactTransportOn T μ μ₀ X) :
    Flow.ExactTransportOn S (component d Γ t₀ μ)
      (CanonicalSpatialRescaling.density d 1 (μ t₀)) (forward d Γ t₀ X Y) :=
  exactTransport_density hd hΓ ht₀ hS hEnd hflow hμ 1

theorem exactTransport_vorticity {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (hω : Flow.ExactTransportOn T ω ω₀ X) :
    Flow.ExactTransportOn S (vorticity d Γ t₀ ω)
      (CanonicalSpatialRescaling.density d Γ (ω t₀)) (forward d Γ t₀ X Y) :=
  exactTransport_density hd hΓ ht₀ hS hEnd hflow hω Γ

/-- The actual original and transformed singular rows are integrable
before identifying the normalized total-vorticity canonical velocity. -/
theorem canonicalVelocity_vorticity {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) S) (x : Plane) :
    Integrable (fun y : Plane => vorticity d Γ t₀ ω s y • kernel (x - y)) volume ∧
      canonicalVelocity (vorticity d Γ t₀ ω s) x =
        velocity d Γ t₀ (fun t => canonicalVelocity (ω t)) s x :=
  CanonicalSpatialRescaling.canonicalVelocity_density hd Γ
    (h1 _ (time_mem hd hΓ ht₀ hEnd hs)) (h3 _ (time_mem hd hΓ ht₀ hEnd hs)) x

/-- The SAME original canonical flow therefore yields an actual
restarted canonical flow on exactly S, rather than a supplied ODE law. -/
theorem regularLagrangianFlow_canonical {d Γ T t₀ S : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (ht₀ : 0 ≤ t₀) (hS : 0 ≤ S)
    (hEnd : t₀ + CanonicalSpatialFlowScaling.slope d Γ * S ≤ T)
    {ω : ℝ → Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ω t)) X Y)
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume) :
    Flow.IsInvertibleRegularLagrangianFlowOn S
      (fun s => canonicalVelocity (vorticity d Γ t₀ ω s))
      (forward d Γ t₀ X Y) (inverse d Γ t₀ X Y) := by
  have hr := regularLagrangianFlow hd hΓ ht₀ hS hEnd hflow
  refine ⟨hr.measurable, hr.inverse_at, ?_⟩
  filter_upwards [hr.trajectories] with x hx
  refine ⟨hx.1, hx.2.1, ?_⟩
  filter_upwards [hx.2.2, ae_restrict_mem measurableSet_Ioo] with s hs hsm
  rw [(canonicalVelocity_vorticity hd hΓ ht₀ hEnd h1 h3 (Ioo_subset_Icc_self hsm) _).2]
  exact hs

end EulerLean.Euler.RestartedCanonicalScaling
