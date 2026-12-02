import EulerLean.Patch.MaterialForcingAC
import EulerLean.Patch.TransportedCentroidContinuity
import EulerLean.Patch.DiskExteriorForcing

/-!
# Literal material disk forcing from closed physical C0 data

Source PDF pp.85--87. Genuine compact angular integration gives each
actual disk coefficient's continuity on the CLOSED physical slab. The
exterior needs only actual joint C0 there, with no time derivative or
joint time infinity. Original transport and the legitimate provisional
own-centroid carrier derive centroid continuity and weighted first
integrability before applying this result to the literal material force.

At each closed time, honest spatial differentiability/div-curl and a
sphere Jacobian bound give genuine order-one Fourier summability BEFORE
the sharp 4*Cd*A*eta^2 bound. All actual disk means and original clocks
are retained. No forcing membership, coefficient limit, corrected energy
law, contour path, uniform continuation or desired PDE is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialDiskForcingC0
open Set Filter MeasureTheory Euler CircularMultiplier
open scoped Topology

theorem continuous_disk_coefficients {H η : ℝ} (hη : 0<η)
    {V : ℝ→Plane→Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    {b : ℝ→Plane} (hb : ContinuousOn b (Icc (0:ℝ) H)) (m : ℤ) :
    ContinuousOn (fun t=>WienerActualForcingCorrection.disk η (V t) (b t) m) (Icc (0:ℝ) H) := by
  let W : Icc (0:ℝ) H → Plane → Plane := fun t y=>V t (b t+y)
  have hb' := continuousOn_iff_continuous_domRestrict.mp hb
  have hW : Continuous (Function.uncurry W) := hV.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((hb'.comp continuous_fst).add continuous_snd)) (fun p=>⟨p.1.property,mem_univ _⟩)
  have hh := RadialExteriorTimeContinuity.continuous_fourier_coefficient
    (S:=univ) hW.continuousOn (f:=0) (by simp) (by simp)
    (b:=0) (R:=4*η) (by simp) hη (by linarith : η≤4*η/4) m
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun t:Icc (0:ℝ) H=>WienerActualForcingCorrection.disk η (V t) (b t) m)
  simpa only [W,WienerDiskForcingIdentity.areaNormal_zero,DiskExteriorForcing.normal,
    zero_add,WienerActualForcingCorrection.disk,Set.domRestrict_apply] using hh

/-- All properties are derived for the ORIGINAL transported tag and force. -/
theorem properties {H η R Rtag A : ℝ} (hη : 0<η) (hR : 0<R)
    (hRtag : 0≤Rtag) (hηR : η≤R/4)
    {u X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ : ℝ→Plane→ℝ} {μ₀ : Plane→ℝ} (htransport : Flow.ExactTransportOn H μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hmass : (∫x:Plane,μ₀ x)=1)
    (hCarrier : ∀t∈Icc (0:ℝ) H,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) Rtag→μ t x=0)
    {V : ℝ→Plane→Plane}
    (hV : ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    {S : ℝ→Set Plane} (hS : ∀t∈Icc (0:ℝ) H,IsOpen (S t))
    (hDV : ∀t∈Icc (0:ℝ) H,DifferentiableOn ℝ (V t) (S t))
    (hDiv : ∀t∈Icc (0:ℝ) H,∀x∈S t,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0)
    (hCurl : ∀t∈Icc (0:ℝ) H,∀x∈S t,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    (hBall : ∀t∈Icc (0:ℝ) H,
      Metric.closedBall (MaterialDiskForcingTime.firstMoment μ t) R⊆S t)
    (hA : ∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment μ t) R,
      ‖fderiv ℝ (V t) x‖≤A) :
    (∀t∈Icc (0:ℝ) H,Integrable (fun x:Plane=>μ t x • x) volume) ∧
    ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) H) ∧
    (∀m:ℤ,ContinuousOn (fun t=>MaterialDiskForcingTime.forcing η V μ (t/η^2) m) (Icc (0:ℝ) H)) ∧
    ∀σ≤1/4,∀t∈Icc (0:ℝ) H,
      Summable (fun m=>weight σ 1 m*‖MaterialDiskForcingTime.forcing η V μ (t/η^2) m‖) ∧
      wienerNorm σ 1 (MaterialDiskForcingTime.forcing η V μ (t/η^2))≤
        (4*DiskForcingCoefficients.boundConstant)*A*η^2 := by
  have hFirst (t:ℝ) (ht:t∈Icc (0:ℝ) H) : Integrable (fun x:Plane=>μ t x • x) volume :=
    CenteredDensityEstimate.integrable_weighted
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport hTop t ht).1
      (hCarrier t ht) continuousOn_id
  have hb : ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) H) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (TransportedCentroidContinuity.continuous_centroid hRtag hflow htransport h1 hTop hmass hCarrier)
  have hClock (t:ℝ) : η^2*(t/η^2)=t := mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hForce (t:ℝ) : MaterialDiskForcingTime.forcing η V μ (t/η^2)=
      WienerActualForcingCorrection.disk η (V t) (MaterialDiskForcingTime.firstMoment μ t) := by
    simp only [MaterialDiskForcingTime.forcing,DiskExteriorForcingTime.coefficients,hClock,
      WienerActualForcingCorrection.disk]
  refine ⟨hFirst,hb,?_,?_⟩
  · intro m
    exact (continuous_disk_coefficients hη hV hb m).congr (fun t ht=>congrFun (hForce t) m)
  · intro σ hσ t ht
    rw [hForce t]
    have hh := DiskExteriorForcing.forcing_properties (hS t ht) (hDV t ht) (hDiv t ht) (hCurl t ht)
      hR (hBall t ht) (hA t ht) hη hηR hσ
    exact ⟨hh.1,hh.2.1⟩

end EulerLean.Patch.MaterialDiskForcingC0
