import EulerLean.Patch.WienerAdmissibleGermC1

/-!
# Global original coefficient jets from actual overlapping restarts

Source PDF26/86--87. The supplied state is identified algebraically with
the intrinsic physical modes of the original tag. For each interior
point an actual earlier restart supplies a neighborhood, and coefficient
injectivity identifies the SAME state before C1 and jet transfer.
Closed spatial data and actual C0 past restarts suffice; no temporal
infinity is inferred. No continuity, derivative, global ODE, future
slow-strip bound or energy certificate of this state is assumed. Only
interior jets are asserted.
A source-only path factory discharges the intrinsic-mode identity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissibleRegularityC1
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerSlowPhysicalEvolution WienerAdmissiblePrefix
open scoped Topology
local notation "E"=>Space ℤ

theorem regularity {H η ε κstar Λ M Q₀ L ρ κmin Rext A eStop:ℝ}
    (hη:0<η) (hε:ε≠0) (hκstar:κstar≤1/4) (hΛ:0≤Λ)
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
    (hAd:∀s∈Icc (0:ℝ) H,AdmissibleAt η ε κstar Λ M Q₀ L V μ s)
    {G:ℝ→E} (hModes:∀s∈Icc (0:ℝ) (H/η^2),
      coefficients (weight ρ 1) (G s)=WienerIntrinsicProfile.modes η (μ (η^2*s))):
    ContDiffOn ℝ 1 G (Ioo 0 (H/η^2)) ∧
      ContDiffOn ℝ 1 (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) (Ioo 0 (H/η^2)) ∧
      ∀s∈Ioo (0:ℝ) (H/η^2),
        HasDerivAt (fun z=>MaterialDiskForcingTime.firstMoment μ (η^2*z))
          (η • RadialExteriorOperator.mean η (V (η^2*s)) (MaterialDiskForcingTime.firstMoment μ (η^2*s))
            (WienerAreaChartGeometry.radialCoefficients hρ.le (G s))) s ∧
        ∀m:ℤ,HasDerivAt (fun z=>coefficients (weight ρ 1) (G z) m)
          (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (G s)) m+
            ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (G s) m+
            WienerSourceNormalRate.forcing hρ.le η (V (η^2*s))
              (MaterialDiskForcingTime.firstMoment μ (η^2*s)) (G s) m else 0) s:=by
  have hηsq:0<η^2:=sq_pos_of_pos hη
  have hAt (ζ:ℝ) (hζ:ζ∈Ioo (0:ℝ) (H/η^2)):
      ContDiffAt ℝ 1 G ζ ∧
      ContDiffAt ℝ 1 (fun s=>MaterialDiskForcingTime.firstMoment μ (η^2*s)) ζ ∧
      HasDerivAt (fun z=>MaterialDiskForcingTime.firstMoment μ (η^2*z))
        (η • RadialExteriorOperator.mean η (V (η^2*ζ)) (MaterialDiskForcingTime.firstMoment μ (η^2*ζ))
          (WienerAreaChartGeometry.radialCoefficients hρ.le (G ζ))) ζ ∧
      ∀m:ℤ,HasDerivAt (fun z=>coefficients (weight ρ 1) (G z) m)
        (if 2≤|(m:ℝ)| then diagonal ε (coefficients (weight ρ 1) (G ζ)) m+
          ChartAreaNormalRemainder.reducedCoefficients hρ.le ε (G ζ) m+
          WienerSourceNormalRate.forcing hρ.le η (V (η^2*ζ))
            (MaterialDiskForcingTime.firstMoment μ (η^2*ζ)) (G ζ) m else 0) ζ:=by
    have ht:η^2*ζ∈Ioo (0:ℝ) H:=⟨mul_pos hηsq hζ.1,
      by nlinarith only [(lt_div_iff₀ hηsq).mp hζ.2]⟩
    obtain ⟨a,ha,T,hT,hTarget,hEnd,g,c,hgD,hcD,hLocal⟩:=WienerAdmissibleGermC1.exists_germ
      ht hη hε hκstar hΛ hρ hrk hRext hA hStop hStopCap hInitial hηR
      hflow htransport h1 hTop hmass hμ hVC hSlice hJ hDivClosed hCurlClosed hBound hfield hRange hAd
    have hTarget':ζ-a/η^2∈Ioo (0:ℝ) T:=by
      have he:(η^2*ζ-a)/η^2=ζ-a/η^2:=by field_simp
      rwa [he] at hTarget
    have hClock (z:ℝ):a+η^2*(z-a/η^2)=η^2*z:=by
      rw [mul_sub,mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')]
      ring
    have hCore (z:ℝ) (hz:z-a/η^2∈Ioo (0:ℝ) T):z∈Icc (0:ℝ) (H/η^2):=by
      have hc:=hClock z
      refine ⟨?_,(le_div_iff₀ hηsq).mpr ?_⟩
      · nlinarith only [hz.1,ha,hηsq,hc]
      · nlinarith only [hz.2,hEnd,hηsq,hc]
    have hEqG: G=ᶠ[𝓝 ζ] (fun z=>g (z-a/η^2)):=by
      have hn:∀ᶠz in 𝓝 ζ,z-a/η^2∈Ioo (0:ℝ) T:=
        (continuous_id.sub continuous_const).continuousAt.eventually (isOpen_Ioo.mem_nhds hTarget')
      filter_upwards [hn] with z hz
      apply WeightedWienerAlgebra.coefficients_injective (weight_pos ρ 1)
      rw [hModes z (hCore z hz),(hLocal _ hz).1,hClock]
    have hEqc: (fun z=>MaterialDiskForcingTime.firstMoment μ (η^2*z))=ᶠ[𝓝 ζ]
        (fun z=>c (z-a/η^2)):=by
      have hn:∀ᶠz in 𝓝 ζ,z-a/η^2∈Ioo (0:ℝ) T:=
        (continuous_id.sub continuous_const).continuousAt.eventually (isOpen_Ioo.mem_nhds hTarget')
      filter_upwards [hn] with z hz
      rw [(hLocal _ hz).2.1,hClock]
    have hgValue:g (ζ-a/η^2)=G ζ:=hEqG.self_of_nhds.symm
    have hcValue:c (ζ-a/η^2)=MaterialDiskForcingTime.firstMoment μ (η^2*ζ):=hEqc.self_of_nhds.symm
    have hShift:ContDiffAt ℝ 1 (fun z:ℝ=>z-a/η^2) ζ:=by fun_prop
    have hGC:=((hgD.contDiffAt (isOpen_Ioo.mem_nhds hTarget')).comp ζ hShift).congr_of_eventuallyEq hEqG
    have hCC:=((hcD.contDiffAt (isOpen_Ioo.mem_nhds hTarget')).comp ζ hShift).congr_of_eventuallyEq hEqc
    refine ⟨hGC,hCC,?_,?_⟩
    · have hd:=((hLocal _ hTarget').2.2.1.comp_sub_const ζ (a/η^2)).congr_of_eventuallyEq hEqc
      simpa only [hClock,hgValue,hcValue] using hd
    · intro m
      have he:(fun z=>coefficients (weight ρ 1) (G z) m)=ᶠ[𝓝 ζ]
          (fun z=>coefficients (weight ρ 1) (g (z-a/η^2)) m):=
        hEqG.mono (fun z hz=>congrArg (fun f:E=>coefficients (weight ρ 1) f m) hz)
      have hd:=((hLocal _ hTarget').2.2.2 m).comp_sub_const ζ (a/η^2)
      have hd':=hd.congr_of_eventuallyEq he
      simpa only [hClock,hgValue,hcValue] using hd'
  refine ⟨isOpen_Ioo.contDiffOn_iff.mpr (fun _ hs=>(hAt _ hs).1),
    isOpen_Ioo.contDiffOn_iff.mpr (fun _ hs=>(hAt _ hs).2.1),?_⟩
  intro s hs
  exact (hAt s hs).2.2

end EulerLean.Patch.WienerAdmissibleRegularityC1
