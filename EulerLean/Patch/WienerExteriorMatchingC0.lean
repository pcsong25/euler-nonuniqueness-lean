import EulerLean.Patch.CompactMatchingStreamC0
import EulerLean.Patch.WienerExteriorMatching

/-!
# One compact exterior matching the SAME Wiener contour under time continuity

Source PDF p.86. The actual closed physical field and spatial derivative
are continuous, its spatial slices are smooth and divergence free, and
the SAME chosen center is continuous. A genuine compact stream is then
constructed around that center, with the original eta-squared clock and
exact physical value/spatial-derivative matching on the smaller tube.

Both literal density-weighted exterior rows are integrable before their
means are equated. The original center/radius derivatives transfer for
the SAME g and c using only actual stream smoothness at the queried
spatial slice. No time jet, new contour, flow, transport, prescribed-stream
oracle or global joint smoothness is assumed or concluded.
-/

noncomputable section
namespace EulerLean.Patch.WienerExteriorMatchingC0
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerAreaChart
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exists_stream {η T:ℝ} (hη:0<η) (hT:0≤T) {c:ℝ→Plane}
    (hc:ContinuousOn c (Icc 0 T)) {V:ℝ→Plane→Plane}
    (hC:ContinuousOn (Function.uncurry V)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) (η^2*T) ∧ p.2∈Metric.ball (c (p.1/η^2)) (4*η)})
    (hSlice:∀τ∈Icc (0:ℝ) (η^2*T),
      ContDiffOn ℝ (⊤:ℕ∞) (V τ) (Metric.ball (c (τ/η^2)) (4*η)))
    (hG:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) (η^2*T) ∧ p.2∈Metric.ball (c (p.1/η^2)) (4*η)})
    (hdiv:∀τ∈Icc (0:ℝ) (η^2*T),∀x∈Metric.ball (c (τ/η^2)) (4*η),
      LinearMap.trace ℝ Plane (fderiv ℝ (V τ) x).toLinearMap=0):
    ∃(Pe:ℝ×Plane→ℝ)(N:Set (ℝ×Plane))(B:Set Plane),
      Continuous Pe ∧ (∀τ:ℝ,ContDiff ℝ (⊤:ℕ∞) (fun x=>Pe (τ,x))) ∧
      Continuous (fun p:ℝ×Plane=>fderiv ℝ (fun x=>Pe (p.1,x)) p.2) ∧
      Continuous (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>Pe (p.1,x))) p.2) ∧
      HasCompactSupport Pe ∧ IsCompact B ∧ (∀τ x,x∉B→Pe (τ,x)=0) ∧ IsOpen N ∧
      (∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),(η^2*s,x)∈N) ∧
      (∀p∈N,p.1∈Icc (0:ℝ) (η^2*T)→p.2∈Metric.ball (c (p.1/η^2)) (4*η)) ∧
      ∀p∈N,p.1∈Icc (0:ℝ) (η^2*T)→
        StreamTestDerivatives.streamTest Pe p=V p.1 p.2 ∧
        fderiv ℝ (fun x=>StreamTestDerivatives.streamTest Pe (p.1,x)) p.2=
          fderiv ℝ (V p.1) p.2 := by
  let b:ℝ→Plane:=fun τ=>c (τ/η^2)
  have hb:ContinuousOn b (Icc (0:ℝ) (η^2*T)):=
    hc.comp (continuous_id.div_const (η^2)).continuousOn
      (fun τ hτ=>WienerPhysicalDensityFlow.clock_mem hη hτ)
  obtain ⟨Pe,N,B,hP,hPs,hPD,hPH,hCS,hB,hPB,hN,hKN,hNB,hEq⟩:=
    CompactMatchingStreamC0.exists_compact_stream
      (mul_nonneg (sq_nonneg η) hT) (by positivity:0<4*η) (by linarith:2*η<4*η)
      (b:=b) hb (V:=Function.uncurry V) hC hSlice hG hdiv
  refine ⟨Pe,N,B,hP,hPs,hPD,hPH,hCS,hB,hPB,hN,?_,hNB,hEq⟩
  intro s hs x hx
  have ht:η^2*s∈Icc (0:ℝ) (η^2*T):=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  apply hKN (η^2*s) ht x
  simpa only [b,mul_div_cancel_left₀ s (pow_ne_zero 2 hη.ne')] using hx

theorem mean_eq {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (g:ℝ→E) (c:ℝ→Plane)
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) (fun x:Plane=>Pe (η^2*s,x)))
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
  have hW:Continuous (fun x:Plane=>StreamTestDerivatives.streamTest Pe (η^2*s,x)):=by
    change Continuous (fun x:Plane=>Complex.I*((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (fun z:Plane=>Pe (η^2*s,z)) x)))
    exact continuous_const.mul ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (contDiff_infty_iff_fderiv.mp hPe).2.continuous)
  have hF:Continuous F:=(hW.comp
    (continuous_const.add (continuous_id.const_smul η))).const_smul η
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

theorem center_jet_transfer {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (g:ℝ→E) {c:ℝ→Plane}
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) (fun x:Plane=>Pe (η^2*s,x)))
    {V:ℝ→Plane→Plane}
    (he:∀x∈Metric.closedBall (c s) (2*η),StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x)
    (h:HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
      (WienerAreaChartGeometry.radialCoefficients hρ (g s))) s):
    HasDerivAt c (η • WienerCoreIntervalField.mean hρ η Pe g c s) s := by
  rw [(mean_eq hρ hη g c hsmall hPe he).2.2] at h
  exact h

theorem radius_jet_transfer {ρ η s:ℝ} (hρ:0≤ρ) (hη:0<η) (ε:ℝ) (g:ℝ→E) (c:ℝ→Plane)
    (hsmall:‖g s‖≤1/64) {Pe:ℝ×Plane→ℝ} (hPe:ContDiff ℝ (⊤:ℕ∞) (fun x:Plane=>Pe (η^2*s,x)))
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
  rw [(mean_eq hρ hη g c hsmall hPe he).2.2,←WienerExteriorMatching.boundary_eq hρ hη g c hsmall he θ] at h
  exact h

end EulerLean.Patch.WienerExteriorMatchingC0
