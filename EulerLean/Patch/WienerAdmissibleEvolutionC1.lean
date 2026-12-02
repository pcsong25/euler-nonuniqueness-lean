import EulerLean.Patch.WienerAdmissibleRegularityC1
import EulerLean.Patch.WienerInitialDiskCoefficients

/-!
# The same global material path and its actual original equations

Source PDF26/86--88. Closed spatial data and actual past C0 restarts
suffice; no joint temporal infinity or endpoint time jet is assumed.
Proved pointwise admissibility selects ONE continuous fixed-base path. Actual past restarts identify its coefficients
before transferring the interior C1 and ORIGINAL center/coefficient jets.
True available-strip sums and caps are retained at the GLOBAL paper strip,
which need not equal any local producer's slower moving strip. No global
local-growth estimate, incoming path, regularity or PDE law is assumed.
The literal initial disk implies the zero initial graph by static physical
injectivity. Endpoints carry continuity, not unsupported two-sided jets.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissibleEvolutionC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem exists_path {H η ε κstar Λ M Q₀ L ρ κmin Rext A eStop:ℝ}
    (hH:0≤H) (hη:0<η) (hε:ε≠0) (hκstar:κstar≤1/4) (hΛ:0≤Λ)
    (hρ:0<ρ) (hrk:ρ<κmin) (hRext:0<Rext) (hA:0≤A)
    (hStop:0<eStop) (hStopCap:eStop≤min ((Rext/32)/64) (1/1024:ℝ))
    (hInitial:M≤eStop/8) (hηR:η≤(Rext/32)/16)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn H μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hmass:(∫x:Plane,μ₀ x)=1)
    (hμ:AEMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    {V:ℝ→Plane→Plane}
    (hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) H ×ˢ univ))
    (hSlice:∀s∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V s)
      (Metric.ball (MaterialDiskForcingTime.firstMoment μ s) Rext))
    (hJ:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧ p.2∈Metric.ball (MaterialDiskForcingTime.firstMoment μ p.1) Rext})
    (hDivClosed:∀s∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ s) Rext,
      LinearMap.trace ℝ Plane (fderiv ℝ (V s) x).toLinearMap=0)
    (hCurlClosed:∀s∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment μ s) Rext,
      PlanarConvection.curlMap (fderiv ℝ (V s) x)=0)
    (hBound:∀s∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ s) Rext,
      ‖fderiv ℝ (V s) x‖≤A)
    (hfield:∀s∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment μ s) Rext,
      u s x=canonicalVelocity (PrescribedExteriorTagTransport.density ε μ s) x+V s x)
    (hRange:∀s∈Icc (0:ℝ) H,κmin≤κstar-Λ*s)
    (hAd:∀s∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ M Q₀ L V μ s):
    ∃g:ℝ→E,Continuous g ∧ ContDiffOn ℝ 1 g (Ioo 0 (H/η^2)) ∧
      ContinuousOn (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Icc 0 (H/η^2)) ∧
      ContDiffOn ℝ 1 (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Ioo 0 (H/η^2)) ∧
      (∀s∈Icc (0:ℝ) (H/η^2),WienerReality.reality (g s)=g s ∧ WienerProjections.low (g s)=0 ∧ ‖g s‖≤M ∧
        μ (η^2*s)=ᵐ[volume] initialDensity hρ.le η (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (g s) ∧
        coefficients (weight ρ 1) (g s)=WienerIntrinsicProfile.modes η (μ (η^2*s)) ∧
        Integrable (fun x:Plane=>μ (η^2*s) x • x) volume ∧
        Summable (fun m=>weight ρ 2 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
        wienerNorm ρ 2 (coefficients (weight ρ 1) (g s))≤WienerDerivativeGain.gainConstant ρ κmin*M ∧
        Summable (fun m=>weight (κstar-(Λ*η^2)*s) 1 m*‖coefficients (weight ρ 1) (g s) m‖) ∧
        wienerNorm (κstar-(Λ*η^2)*s) 1 (coefficients (weight ρ 1) (g s))≤M) ∧
      (∀s∈Ioo (0:ℝ) (H/η^2),
        HasDerivAt (fun z=>MaterialDiskForcingTime.firstMoment μ (η^2*z))
          (η • RadialExteriorOperator.mean η (V (η^2*s)) (MaterialDiskForcingTime.firstMoment μ (η^2*s))
            (WienerAreaChartGeometry.radialCoefficients hρ.le (g s))) s ∧
        ∀m:ℤ,HasDerivAt (fun z=>coefficients (weight ρ 1) (g z) m)
          (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (g s)) m+
            ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (g s) m+
            WienerSourceNormalRate.forcing hρ.le η (V (η^2*s))
              (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (g s) m else 0) s) ∧
      ∀b:Plane,(μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b))→g 0=0:=by
  have hSmall:M≤1/1024:=by
    have hs:=hStopCap.trans (min_le_right _ _)
    linarith only [hInitial,hs]
  obtain ⟨f,hf,hb,hmc,hfGood⟩:=WienerAdmissiblePath.exists_path hη hρ hrk hSmall
    hflow htransport h1 hTop hmass hRange hAd
  let g:ℝ→E:=fun s=>WienerGalerkinTimeDynamics.extension hH f (η^2*s)
  have hg:Continuous g:=(WienerGalerkinTimeDynamics.continuous_extension hH hf).comp
    (continuous_const.mul continuous_id)
  have hClock (s:ℝ) (hs:s∈Icc (0:ℝ) (H/η^2)):η^2*s∈Icc (0:ℝ) H:=
    ⟨mul_nonneg (sq_nonneg η) hs.1,
      by nlinarith only [(le_div_iff₀ (sq_pos_of_pos hη)).mp hs.2]⟩
  have hgEq (s:ℝ) (hs:s∈Icc (0:ℝ) (H/η^2)):g s=f ⟨η^2*s,hClock s hs⟩:=
    WienerGalerkinTimeDynamics.extension_eq hH f (hClock s hs)
  have hModes:∀s∈Icc (0:ℝ) (H/η^2),coefficients (weight ρ 1) (g s)=
      WienerIntrinsicProfile.modes η (μ (η^2*s)):=by
    intro s hs
    rw [hgEq s hs]
    exact (hfGood ⟨η^2*s,hClock s hs⟩).2.2.2.2.1
  have hReg:=WienerAdmissibleRegularityC1.regularity hη hε hκstar hΛ hρ hrk hRext hA
    hStop hStopCap hInitial hηR hflow htransport h1 hTop hmass hμ hVC hSlice hJ hDivClosed hCurlClosed hBound hfield hRange hAd hModes
  have hbPhys:ContinuousOn (MaterialDiskForcingTime.firstMoment μ) (Icc (0:ℝ) H):=
    continuousOn_iff_continuous_domRestrict.mpr hb
  have hbC:ContinuousOn (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Icc 0 (H/η^2)):=
    hbPhys.comp (show ContinuousOn (fun s:ℝ=>η^2*s) (Icc (0:ℝ) (H/η^2)) from
      (continuous_const.mul continuous_id).continuousOn) hClock
  refine ⟨g,hg,hReg.1,hbC,hReg.2.1,?_,hReg.2.2,?_⟩
  · intro s hs
    have hh:=hfGood ⟨η^2*s,hClock s hs⟩
    rw [←hgEq s hs] at hh
    obtain ⟨hσ,G,hGN,hGR,hGH,hProf,_⟩:=hAd (η^2*s) (hClock s hs)
    have hRep:WienerIntrinsicProfile.Represents η (μ (η^2*s)) (κstar-Λ*(η^2*s))
        (MaterialDiskForcingTime.firstMoment μ (η^2*s)) G:=
      ⟨hσ,hGN.trans (hSmall.trans (by norm_num)),hGH,hGR,hProf⟩
    have hCoeff:coefficients (weight (κstar-Λ*(η^2*s)) 1) G=coefficients (weight ρ 1) (g s):=
      (WienerIntrinsicProfile.modes_eq hη hRep).symm.trans (hModes s hs).symm
    have hSum:=summable_coefficients (weight_pos (κstar-Λ*(η^2*s)) 1) G
    have hBoundG:wienerNorm (κstar-Λ*(η^2*s)) 1 (coefficients (weight (κstar-Λ*(η^2*s)) 1) G)≤M:=by
      rw [←norm_eq_wienerNorm]
      exact hGN
    rw [hCoeff] at hSum hBoundG
    have hRadius:κstar-Λ*(η^2*s)=κstar-(Λ*η^2)*s:=by ring
    rw [hRadius] at hSum hBoundG
    exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,
      hh.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2,hSum,hBoundG⟩
  · intro b hDisk
    apply WienerInitialDiskCoefficients.state_eq_zero hη hDisk
    simpa only [mul_zero] using hModes 0 ⟨le_rfl,div_nonneg hH (sq_nonneg η)⟩

end EulerLean.Patch.WienerAdmissibleEvolutionC1
