import EulerLean.Foundation.LocalACTrajectoryBarrier
import EulerLean.Euler.IntervalFlowRestriction
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Patch.CenteredDensityEstimate

/-!
# Short-time carriers along the original active trajectories

Only the original velocity inside a fixed initial ball is bounded. The
actual common-label AC/ODE properties and a genuine first-exit argument
give active-label displacement and fixed carriers. Inverse MP and exact
transport transfer these to the current density. Genuine first-moment
integrability precedes the centroid change of variables and its sharper
displacement estimate. Thus a carrier initially centered at its literal
centroid remains in the centered ball of radius rho+2*U*t.

No global velocity bound, future carrier, current moment certificate,
centroid continuity, auxiliary flow or concentration conclusion is assumed.
Zero-length time intervals are allowed.
-/

noncomputable section
namespace EulerLean.Patch.ShortTimeTransportCarrier

open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem active_paths {T τ ρ R U : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ₀ : ℂ → ℝ} {c : ℂ} (hτ : τ ∈ Icc (0 : ℝ) T)
    (hρ : 0 ≤ ρ ∧ ρ < R) (hU : 0 ≤ U)
    (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ Metric.closedBall c ρ → μ₀ a = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) τ, ∀ x ∈ Metric.closedBall c R, ‖u t x‖ ≤ U)
    (hsmall : ρ + U * τ < R) :
    ∀ᵐ a ∂(volume : Measure ℂ), μ₀ a ≠ 0 → ∀ t ∈ Icc (0 : ℝ) τ,
      ‖X t a - a‖ ≤ U * t ∧ ‖X t a - c‖ ≤ ρ + U * t ∧ ρ + U * t < R := by
  have hshort := hflow.restrict hτ.1 hτ.2
  filter_upwards [hshort.trajectories, hs] with a ha has
  intro hactive
  have hain : a ∈ Metric.closedBall c ρ := by
    by_contra hn
    exact hactive (has hn)
  have hi : ‖X 0 a - c‖ ≤ ρ := by
    simpa only [ha.2.1, Metric.mem_closedBall, dist_eq_norm] using hain
  have hv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 τ)),
      X t a ∈ Metric.closedBall c R → ‖u t (X t a)‖ ≤ U := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hspeed t ⟨ht.1.le, ht.2.le⟩ (X t a)
  simpa only [ha.2.1] using LocalACTrajectoryBarrier.bound_of_local_speed
    hτ.1 hρ hU ha.1 hi ha.2.2 hv hsmall

theorem fixed_carrier {T τ ρ R U : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T μ μ₀ X)
    {c : ℂ} (hτ : τ ∈ Icc (0 : ℝ) T) (hρ : 0 ≤ ρ ∧ ρ < R) (hU : 0 ≤ U)
    (hs : ∀ᵐ a ∂(volume : Measure ℂ), a ∉ Metric.closedBall c ρ → μ₀ a = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) τ, ∀ x ∈ Metric.closedBall c R, ‖u t x‖ ≤ U)
    (hsmall : ρ + U * τ < R) :
    ∀ t ∈ Icc (0 : ℝ) τ, ∀ᵐ x ∂(volume : Measure ℂ),
      x ∉ Metric.closedBall c (ρ + U * t) → μ t x = 0 := by
  have hap := active_paths hflow hτ hρ hU hs hspeed hsmall
  intro t htm
  have hi := hflow.inverse_at t ⟨htm.1, htm.2.trans hτ.2⟩
  have hb := (hi.transport_iff (μ t) μ₀).mp (ht t ⟨htm.1, htm.2.trans hτ.2⟩)
  filter_upwards [hb, hi.right_inverse_ae,
    hi.inverse_measurePreserving.quasiMeasurePreserving.ae hap] with x hx hix hax
  intro hout
  rw [hx]
  by_contra hn
  have hh := (hax hn t htm).2.1
  rw [hix] at hh
  exact hout (Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hh))

theorem carrier_and_centroid {T τ ρ R U : ℝ} {u X Y : ℝ → ℂ → ℂ}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → ℂ → ℝ} {μ₀ : ℂ → ℝ} (ht : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hpos : ∀ᵐ a ∂(volume : Measure ℂ), 0 ≤ μ₀ a) (hmass : (∫ a : ℂ, μ₀ a) = 1)
    (hτ : τ ∈ Icc (0 : ℝ) T) (hρ : 0 ≤ ρ ∧ ρ < R) (hU : 0 ≤ U)
    (hs : ∀ᵐ a ∂(volume : Measure ℂ),
      a ∉ Metric.closedBall (∫ z : ℂ, μ₀ z • z) ρ → μ₀ a = 0)
    (hspeed : ∀ t ∈ Icc (0 : ℝ) τ,
      ∀ x ∈ Metric.closedBall (∫ z : ℂ, μ₀ z • z) R, ‖u t x‖ ≤ U)
    (hsmall : ρ + U * τ < R) :
    ∀ t ∈ Icc (0 : ℝ) τ,
      Integrable (fun x : ℂ => μ t x • x) volume ∧
      ‖(∫ x : ℂ, μ t x • x) - (∫ a : ℂ, μ₀ a • a)‖ ≤ U * t ∧
      (∀ᵐ x ∂(volume : Measure ℂ),
        x ∉ Metric.closedBall (∫ a : ℂ, μ₀ a • a) (ρ + U * t) → μ t x = 0) ∧
      (∀ᵐ x ∂(volume : Measure ℂ),
        x ∉ Metric.closedBall (∫ z : ℂ, μ t z • z) (ρ + 2 * U * t) → μ t x = 0) := by
  have hap := active_paths hflow hτ hρ hU hs hspeed hsmall
  have hfixed := fixed_carrier hflow ht hτ hρ hU hs hspeed hsmall
  have hfirst₀ : Integrable (fun a : ℂ => μ₀ a • a) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs continuousOn_id
  intro t htm
  have htT : t ∈ Icc (0 : ℝ) T := ⟨htm.1, htm.2.trans hτ.2⟩
  have hi := hflow.inverse_at t htT
  have hTopT := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow ht hTop t htT).1
  have hfirst : Integrable (fun x : ℂ => μ t x • x) volume :=
    CenteredDensityEstimate.integrable_weighted hTopT (hfixed t htm) continuousOn_id
  have hlabel : Integrable (fun a : ℂ => μ₀ a • X t a) volume := by
    apply (hi.measurePreserving.integrable_comp_of_integrable hfirst).congr
    filter_upwards [ht t htT] with a ha
    simp only [Function.comp_apply, ha]
  have hmap : AEStronglyMeasurable (fun x : ℂ => μ t x • x)
      (Measure.map (X t) volume) := by
    rw [hi.measurePreserving.map_eq]
    exact hfirst.aestronglyMeasurable
  have hchange : (∫ x : ℂ, μ t x • x) = ∫ a : ℂ, μ₀ a • X t a := by
    calc
      _ = ∫ a : ℂ, μ t (X t a) • X t a := by
        simpa only [hi.measurePreserving.map_eq] using
          integral_map hi.measurePreserving.measurable.aemeasurable hmap
      _ = _ := integral_congr_ae ((ht t htT).mono fun a ha =>
        congrArg (fun r : ℝ => r • X t a) ha)
  have hdiff : Integrable (fun a : ℂ => μ₀ a • (X t a - a)) volume := by
    exact (hlabel.sub hfirst₀).congr (Eventually.of_forall fun a => (smul_sub _ _ _).symm)
  have hdiff_eq : (∫ a : ℂ, μ₀ a • (X t a - a)) =
      (∫ x : ℂ, μ t x • x) - ∫ a : ℂ, μ₀ a • a := by
    simp only [smul_sub, integral_sub hlabel hfirst₀, ← hchange]
  have hbound : ∀ᵐ a ∂(volume : Measure ℂ),
      ‖μ₀ a • (X t a - a)‖ ≤ (U * t) * μ₀ a := by
    filter_upwards [hpos, hap] with a hpa haa
    by_cases hz : μ₀ a = 0
    · simp only [hz, zero_smul, norm_zero, mul_zero, le_refl]
    · rw [norm_smul, Real.norm_of_nonneg hpa]
      nlinarith [(haa hz t htm).1]
  have hcentroid : ‖(∫ x : ℂ, μ t x • x) - (∫ a : ℂ, μ₀ a • a)‖ ≤ U * t := by
    rw [← hdiff_eq]
    calc
      _ ≤ ∫ a : ℂ, (U * t) * μ₀ a :=
        norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp h1).const_mul _) hbound
      _ = U * t := by rw [integral_const_mul, hmass, mul_one]
  refine ⟨hfirst, hcentroid, hfixed t htm, ?_⟩
  filter_upwards [hfixed t htm] with x hx
  intro hout
  apply hx
  intro hin
  apply hout
  apply Metric.mem_closedBall.mpr
  have hn := Metric.mem_closedBall.mp hin
  have hd := dist_triangle x (∫ a : ℂ, μ₀ a • a) (∫ z : ℂ, μ t z • z)
  rw [norm_sub_rev] at hcentroid
  simp only [dist_eq_norm] at hn hd ⊢
  linarith

end EulerLean.Patch.ShortTimeTransportCarrier
