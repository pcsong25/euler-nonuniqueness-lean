/-
Physical transport for PROVIDED actual normal-contour paths, source86.
No new coefficient or center path is selected. One compact physical
exterior is constructed along the SAME continuous center tube; genuine
mean and normal-jet equality transfer the actual original exterior.
The true core boundary characteristics, affine Osgood identification and
positive radial gauge then construct the SAME physical RLF transporting
BOTH the unsigned and signed literal densities at every closed time.

The initial profile is arbitrary within the actual small real/high chart;
transport starts from its ACTUAL time-zero density, permitting later
nonzero-initial analytic restarts. Genuine weighted first moments give
the exact probability centroid. Normal/center jets are explicit generic
intermediate inputs, to be DISCHARGED by the source-only coupled producer.
They are not postulated PDE fields or assumptions on the final theorem.
No second center derivative or global moving-frame smoothness is used.
Uniform lifetime and proportional differences remain separate.
-/
import EulerLean.Patch.WienerExteriorMatching
import EulerLean.Patch.WienerPhysicalPatchTransport
import EulerLean.Patch.WienerPhysicalCentroid

noncomputable section
namespace EulerLean.Patch.WienerNormalTransport
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry FourierRadialConstraints
open scoped Topology
local notation "E" => Space ℤ

theorem exists_transport {ρ η T:ℝ} (hρ:0<ρ) (hη:0<η) (hT:0<T) (ε:ℝ)
    {g:ℝ→E} {c:ℝ→Plane}
    (hgC1:ContDiffOn ℝ 1 g (Ioo 0 T)) (hg:ContinuousOn g (Icc 0 T)) (hc:ContinuousOn c (Icc 0 T))
    (hsmall:∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
    (hReal:∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
    (hHigh:∀s∈Icc (0:ℝ) T,low (g s)=0)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    (hTube:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (4*η),(η^2*s,x)∈U)
    (hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • RadialExteriorOperator.mean η (V (η^2*s)) (c s)
      (radialCoefficients hρ.le (g s))) s)
    (hNormal:∀s∈Ioo (0:ℝ) T,∀θ:ℝ,
      HasDerivAt (fun t=>WienerRadialChart.radius hρ.le (coordinate hρ.le (g t)) θ)
        (inner ℝ (RadialNormalProjection.normal (profile (radialCoefficients hρ.le (g s)) θ)
          (deriv (profile (radialCoefficients hρ.le (g s))) θ) (kernelCircle 1 θ))
          (RadialCanonicalFlux.velocity ε (profile (radialCoefficients hρ.le (g s)))
              (RadialDomain.contour (profile (radialCoefficients hρ.le (g s))) θ)+
            η • V (η^2*s) (c s+η • RadialDomain.contour (profile (radialCoefficients hρ.le (g s))) θ)-
            RadialExteriorOperator.mean η (V (η^2*s)) (c s) (radialCoefficients hρ.le (g s)))) s):
    ∃Pe:ℝ×Plane→ℝ,∃N:Set (ℝ×Plane),
      ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N⊆U ∧
      (∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),(η^2*s,x)∈N) ∧
      EqOn (StreamTestDerivatives.streamTest Pe) (Function.uncurry V) N ∧
      let μ:=WienerPhysicalDensityFlow.density hρ.le 1 η g c
      let ω:=WienerPhysicalDensityFlow.density hρ.le ε η g c
      let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest Pe)
      let X:=IntervalContinuousFlow.forward (η^2*T) u
      let Y:=IntervalContinuousFlow.inverse (η^2*T) u
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
        Flow.ExactTransportOn (η^2*T) μ (μ 0) X ∧
        Flow.ExactTransportOn (η^2*T) ω (ω 0) X ∧
        AEStronglyMeasurable (Function.uncurry μ)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ω)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        ∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
          (∫x:Plane,μ τ x • x)=c (τ/η^2) := by
  have hSmall (s:ℝ) (hs:s∈Icc (0:ℝ) T):‖g s‖<1/64:=(hsmall s hs).trans_lt (by norm_num)
  obtain ⟨Pe,N,hPe,hcPe,hN,hNU,hTN,hEq⟩:=
    WienerExteriorMatching.exists_stream hη hT.le hc hU hV hDiv hTube
  have he (s:ℝ) (hs:s∈Icc (0:ℝ) T) (x:Plane) (hx:x∈Metric.closedBall (c s) (2*η)):
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x:=hEq (hTN s hs x hx)
  have hCDPe:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s:=by
    intro s hs
    exact WienerExteriorMatching.center_jet_transfer hρ.le hη g (c:=c) (hSmall s (Ioo_subset_Icc_self hs)).le
      hPe (he s (Ioo_subset_Icc_self hs)) (hCD s hs)
  obtain ⟨_,hW,Uo,hUo,Ao,hAo,C,hC,hRange,hSpeed,_,hMod⟩:=
    WienerCoreIntervalField.properties hρ hT.le hη hg hsmall hReal hHigh hPe hcPe hc ε
  have hBD:∀s∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T (WienerCoreIntervalField.field hρ.le η ε Pe g c) s ''
        Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g 0))=
      Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g s)):=by
    apply WienerOsgoodBoundaryImage.boundary_image hρ hT hUo hAo hC hRange.le
      hW hSpeed hMod hg hgC1 hSmall
    intro s hs θ
    exact WienerExteriorMatching.radius_jet_transfer hρ.le hη ε g c (hSmall s (Ioo_subset_Icc_self hs)).le
      hPe (he s (Ioo_subset_Icc_self hs)) θ (hNormal s hs θ)
  obtain ⟨hμT,hωT⟩:=WienerPhysicalPatchTransport.exactTransport hρ hη hT ε hg hc
    hsmall hReal hHigh hPe hcPe hCDPe hBD
  refine ⟨Pe,N,hPe,hcPe,hN,hNU,hTN,hEq,?_,hμT,hωT,?_,?_,?_⟩
  · exact (WienerPhysicalDensityFlow.regularFlow hρ hη hg hc hSmall hT hPe hcPe (ε:=ε)).1
  · exact WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg hc hSmall (ε:=1)
  · exact WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg hc hSmall (ε:=ε)
  · intro τ hτ
    have hs:=WienerPhysicalDensityFlow.clock_mem hη hτ
    simpa only [one_smul] using WienerPhysicalCentroid.physical_density_first_moment hρ.le hη 1 g c
      ((hSmall _ hs).le) (hHigh _ hs) (hReal _ hs)

end EulerLean.Patch.WienerNormalTransport
