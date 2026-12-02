import EulerLean.Patch.ContinuousCompactExteriorExtension
import EulerLean.Patch.WienerPhysicalCoreIdentity

/-!
# One compact physical exterior matching the SAME original contour paths

Source PDF86. A continuous original center path and a genuine open
neighborhood of its closed 4*eta physical tube supply ONE compact smooth
PHYSICAL stream. The existing continuous-center extension is applied to
the singleton tube, with internal radius 2*eta; separation is vacuous.
No moving-center smoothness, replacement coefficient path or stream
existence oracle is assumed.

For the SAME selected small chart, both literal density-weighted exterior
fields are genuinely integrable before their actual means are identified.
Agreement is required only on the closed 2*eta tube: outside the actual
radial density support the tested expressions vanish. True boundary value
and center/radius first-jet transfers preserve the original g and c.
The jet adapters explicitly consume original jets proved upstream; they
do not assert a transport equation, trajectory identification or Euler PDE.
-/

noncomputable section
namespace EulerLean.Patch.WienerExteriorMatching
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exists_stream {η T:ℝ} (hη:0<η) (hT:0≤T) {c:ℝ→Plane}
    (hc:ContinuousOn c (Icc 0 T)) {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)}
    (hU:IsOpen U) (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hdiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hTube:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (4*η),(η^2*s,x)∈U):
    ∃Pe:ℝ×Plane→ℝ,∃N:Set (ℝ×Plane),ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧
      IsOpen N ∧ N⊆U ∧
      (∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),(η^2*s,x)∈N) ∧
      EqOn (StreamTestDerivatives.streamTest Pe) (Function.uncurry V) N := by
  let b:PUnit.{1}→ℝ→Plane:=fun _ τ=>c (τ/η^2)
  have hb (i:PUnit.{1}):ContinuousOn (b i) (Icc (0:ℝ) (η^2*T)):=
    hc.comp (continuous_id.div_const (η^2)).continuousOn (fun τ hτ=>WienerPhysicalDensityFlow.clock_mem hη hτ)
  have hsep:∀τ∈Icc (0:ℝ) (η^2*T),∀i j:PUnit.{1},i≠j→64*η≤‖b i τ-b j τ‖:=by
    intro τ hτ i j hij
    exact (hij (Subsingleton.elim _ _)).elim
  have hTu:ClusterSupportTube.tube b (η^2*T) (2*(2*η))⊆U:=by
    intro p hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    obtain ⟨ht,hx⟩:=(ClusterSupportTube.mem_componentTube_iff b i (η^2*T) (2*(2*η)) p).mp hi
    have hs:=WienerPhysicalDensityFlow.clock_mem hη ht
    have hclock:η^2*(p.1/η^2)=p.1:=by field_simp
    have hh:=hTube (p.1/η^2) hs p.2 (by simpa only [b,show 2*(2*η)=4*η by ring] using hx)
    simpa only [hclock] using hh
  obtain ⟨Pe,W,N,hPe,hcPe,hW,_,_,_,_,hN,hTN,hNU,hEq,_⟩:=
    ContinuousCompactExteriorExtension.exists_compact_exterior
      (mul_nonneg (sq_nonneg η) hT) (by positivity:0<2*η) (by positivity:0<64*η)
      (by linarith:2*η≤64*η/16) hb hsep hU hV hdiv hTu
  refine ⟨Pe,N,hPe,hcPe,hN,hNU,?_,?_⟩
  · intro s hs x hx
    have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
      ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
    apply hTN (ClusterSupportTube.mem_tube b PUnit.unit ht ?_)
    simpa only [b,mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using hx
  · simpa only [hW] using hEq

theorem mean_eq {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (g:ℝ→E) (c:ℝ→Plane)
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe)
    {V:ℝ→Plane→Plane}
    (he:∀x∈Metric.closedBall (c s) (2*η),StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x):
    let R:=WienerCoreIntervalField.radius hρ g s
    Integrable (fun y:Plane=>RadialAreaCentroid.density R y • (η • V (η^2*s) (c s+η • y))) volume ∧
      Integrable (fun y:Plane=>RadialAreaCentroid.density R y •
        (η • StreamTestDerivatives.streamTest Pe (η^2*s,c s+η • y))) volume ∧
      RadialExteriorOperator.mean η (V (η^2*s)) (c s) (WienerAreaChartGeometry.radialCoefficients hρ (g s))=
        WienerCoreIntervalField.mean hρ η Pe g c s := by
  let R:=WienerCoreIntervalField.radius hρ g s
  let F:Plane→Plane:=fun y=>η • StreamTestDerivatives.streamTest Pe (η^2*s,c s+η • y)
  have hR:Continuous R:=(WienerAreaChartGeometry.contDiff_one_radius hρ (g s)).continuous
  have hRhi (θ:ℝ):R θ≤2:=(WienerRadiusGeometry.radius_bounds hρ _ hsmall θ).2
  have hμTop:=RadialExteriorOperator.memLp_density hR ⊤
  have hsupp:∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (0:Plane) 2→RadialAreaCentroid.density R y=0:=
    Eventually.of_forall (fun y hy=>RadialPatchMeanContinuity.density_zero_outside hRhi hy)
  have hF:Continuous F:=((StreamTestDerivatives.contDiff_streamTest hPe).continuous.comp
    (continuous_const.prodMk (continuous_const.add (continuous_id.const_smul η)))).const_smul η
  have hI:=CenteredDensityEstimate.integrable_weighted hμTop hsupp hF.continuousOn
  have hpoint (y:Plane):RadialAreaCentroid.density R y • F y=
      RadialAreaCentroid.density R y • (η • V (η^2*s) (c s+η • y)):=by
    by_cases hy:y∈RadialDomain.domain R
    · have hn:‖y‖≤2:=hy.le.trans (hRhi _)
      have hx:c s+η • y∈Metric.closedBall (c s) (2*η):=by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le]
        nlinarith
      change _ • (η • StreamTestDerivatives.streamTest Pe _) = _
      rw [he _ hx]
    · simp only [RadialAreaCentroid.density,indicator_of_notMem hy,zero_smul]
  exact ⟨hI.congr (Eventually.of_forall hpoint),hI,
    integral_congr_ae (Eventually.of_forall (fun y=>(hpoint y).symm))⟩

theorem boundary_eq {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (g:ℝ→E) (c:ℝ→Plane)
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} {V:ℝ→Plane→Plane}
    (he:∀x∈Metric.closedBall (c s) (2*η),StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
    (θ:ℝ):
    StreamTestDerivatives.streamTest Pe (η^2*s,c s+η • RadialDomain.contour (WienerCoreIntervalField.radius hρ g s) θ)=
      V (η^2*s) (c s+η • RadialDomain.contour (WienerCoreIntervalField.radius hρ g s) θ) := by
  apply he
  have hb:=WienerRadiusGeometry.radius_bounds hρ (g s) hsmall θ
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hη.le,
    RadialDomain.contour,norm_smul,Real.norm_of_nonneg (by change 0≤WienerRadialChart.radius hρ _ θ;linarith only [hb.1]),
    norm_kernelCircle_eq_abs,abs_one,mul_one]
  change η*WienerRadialChart.radius hρ (coordinate hρ (g s)) θ≤2*η
  nlinarith only [hb.2,hη]

theorem center_jet_transfer {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (g:ℝ→E) {c:ℝ→Plane}
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe)
    {V:ℝ→Plane→Plane}
    (he:∀x∈Metric.closedBall (c s) (2*η),StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
    (h:HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
      (WienerAreaChartGeometry.radialCoefficients hρ (g s))) s):
    HasDerivAt c (η • WienerCoreIntervalField.mean hρ η Pe g c s) s := by
  rw [(mean_eq hρ hη g c hsmall hPe he).2.2] at h
  exact h

theorem radius_jet_transfer {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ) (g:ℝ→E) (c:ℝ→Plane)
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) Pe)
    {V:ℝ→Plane→Plane}
    (he:∀x∈Metric.closedBall (c s) (2*η),StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
    (θ:ℝ)
    (h:HasDerivAt (fun t=>WienerCoreIntervalField.radius hρ g t θ)
      (inner ℝ (RadialNormalProjection.normal (WienerCoreIntervalField.radius hρ g s θ)
        (deriv (WienerCoreIntervalField.radius hρ g s) θ) (kernelCircle 1 θ))
        (RadialCanonicalFlux.velocity ε (WienerCoreIntervalField.radius hρ g s)
            (RadialDomain.contour (WienerCoreIntervalField.radius hρ g s) θ)+
          η • V (η^2*s) (c s+η • RadialDomain.contour (WienerCoreIntervalField.radius hρ g s) θ)-
          RadialExteriorOperator.mean η (V (η^2*s)) (c s)
            (WienerAreaChartGeometry.radialCoefficients hρ (g s)))) s):
    HasDerivAt (fun t=>WienerCoreIntervalField.radius hρ g t θ)
      (inner ℝ (RadialNormalProjection.normal (WienerCoreIntervalField.radius hρ g s θ)
        (deriv (WienerCoreIntervalField.radius hρ g s) θ) (kernelCircle 1 θ))
        (WienerCoreIntervalField.field hρ η ε Pe g c s
          (RadialDomain.contour (WienerCoreIntervalField.radius hρ g s) θ))) s := by
  rw [(mean_eq hρ hη g c hsmall hPe he).2.2,←boundary_eq hρ hη g c hsmall he θ] at h
  exact h

end EulerLean.Patch.WienerExteriorMatching
