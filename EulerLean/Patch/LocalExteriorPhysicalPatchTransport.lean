/-
# An actual local patch for the original local exterior field

Source PDF82--86. The actual source-only contour path is selected ONCE
for the ORIGINAL local smooth solenoidal/irrotational V. Only afterward
is one compact physical exterior stream constructed along its continuous
center tube. True mean and normal-jet equality retain the SAME g and c.
Actual core boundary characteristics, physical/core Osgood identification
and the positive radial gauge then construct exact transport of BOTH the
unsigned probability patch and signed vorticity by the SAME physical RLF.
Its literal probability centroid is proved equal to the selected center.

All curves, center jets, normal equations, boundary maps, physical flows
and transport identities are conclusions. Smoothness is local in the
original physical variables; no globally smooth moving-frame stream or
second center derivative is assumed. The open neighborhood formulation
includes the closed physical time slab and both endpoint densities.

This is a LOCAL auxiliary construction. The stream matches the analytic
2*eta tube; matching a larger carrier for an independently given patch,
identifying that patch, the source-uniform interval and proportional
same-disk difference estimates remain separate obligations. In particular
this is neither the full Lemma3.4 nor the final unforced Euler pair.
-/
import EulerLean.Patch.WienerExteriorMatching
import EulerLean.Patch.WienerPhysicalPatchTransport
import EulerLean.Patch.WienerPhysicalCentroid

noncomputable section
namespace EulerLean.Patch.LocalExteriorPhysicalPatchTransport
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ
local notation "ρ" => (1/256:ℝ)

theorem exists_local_evolution (ε:ℝ) {Ptime:ℝ} (hPtime:0<Ptime)
    {V:ℝ→Plane→Plane} {U:Set (ℝ×Plane)} (hU:IsOpen U)
    (hV:ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry V) U)
    (hDiv:∀p∈U,LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap=0)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCover:Icc (0:ℝ) Ptime ×ˢ S ⊆ U)
    (hCurl:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarConvection.curlMap (fderiv ℝ (V t) x)=0)
    {b:Plane} {r R A η:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) Ptime,∀x∈S,‖fderiv ℝ (V t) x‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    ∃T>0,η^2*T≤Ptime ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c
        (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t) (radialCoefficients (by norm_num:0≤ρ) (g t))) t) ∧
      ∃Pe:ℝ×Plane→ℝ,∃N:Set (ℝ×Plane),
        ContDiff ℝ (⊤:ℕ∞) Pe ∧ HasCompactSupport Pe ∧ IsOpen N ∧ N⊆U ∧
        (∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (2*η),(η^2*s,x)∈N) ∧
        EqOn (StreamTestDerivatives.streamTest Pe) (Function.uncurry V) N ∧
        let μ:=WienerPhysicalDensityFlow.density (by norm_num:0≤ρ) 1 η g c
        let ω:=WienerPhysicalDensityFlow.density (by norm_num:0≤ρ) ε η g c
        let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest Pe)
        let X:=IntervalContinuousFlow.forward (η^2*T) u
        let Y:=IntervalContinuousFlow.inverse (η^2*T) u
        Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
          Flow.ExactTransportOn (η^2*T) μ (fun x=>DiskDensity.density η (x-b)) X ∧
          Flow.ExactTransportOn (η^2*T) ω (fun x=>ε*DiskDensity.density η (x-b)) X ∧
          AEStronglyMeasurable (Function.uncurry μ)
            (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
          AEStronglyMeasurable (Function.uncurry ω)
            (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
          ∀τ∈Icc (0:ℝ) (η^2*T),Integrable (fun x:Plane=>μ τ x • x) volume ∧
            (∫x:Plane,μ τ x • x)=c (τ/η^2) := by
  have hVC:ContinuousOn (Function.uncurry V) (Icc (0:ℝ) Ptime ×ˢ S):=
    hV.continuousOn.mono hCover
  have hDV:∀t∈Icc (0:ℝ) Ptime,DifferentiableOn ℝ (V t) S:=by
    intro t ht x hx
    have hAt:=hV.contDiffAt (hU.mem_nhds (hCover (show (t,x)∈Icc (0:ℝ) Ptime ×ˢ S from ⟨ht,hx⟩)))
    have hComp:=hAt.comp x (contDiffAt_const.prodMk contDiffAt_id)
    exact (hComp.differentiableAt (by simp)).differentiableWithinAt
  have hDivS:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    intro t ht x hx
    simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv (t,x) (hCover ⟨ht,hx⟩)
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,_,hg0,hc0,hGood,hHD⟩:=
    WienerClosedNormalEvolution.exists_local_evolution ε hPtime hS hconv hVC hDV hDivS hCurl
      hr hR hA0 hBalls hA hη hηR
  have hρ:0<ρ:=by norm_num
  have hSmall (s:ℝ) (hs:s∈Icc (0:ℝ) T):‖g s‖<1/64:=
    (hGood s hs).2.2.1.trans_lt (by norm_num)
  have hTube:∀s∈Icc (0:ℝ) T,∀x∈Metric.closedBall (c s) (4*η),(η^2*s,x)∈U:=by
    intro s hs x hx
    have ht:η^2*s∈Icc (0:ℝ) Ptime:=
      ⟨mul_nonneg (sq_nonneg η) hs.1,(mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)).trans hTP⟩
    have hb:c s∈Metric.closedBall b r:=by
      rw [Metric.mem_closedBall,dist_eq_norm]
      exact (hGood s hs).2.2.2.2.le
    exact hCover ⟨ht,hBalls _ hb (Metric.closedBall_subset_closedBall (by linarith) hx)⟩
  obtain ⟨Pe,N,hPe,hcPe,hN,hNU,hTN,hEq⟩:=
    WienerExteriorMatching.exists_stream hη hT.le hc.continuousOn hU hV hDiv hTube
  have he (s:ℝ) (hs:s∈Icc (0:ℝ) T) (x:Plane) (hx:x∈Metric.closedBall (c s) (2*η)):
      StreamTestDerivatives.streamTest Pe (η^2*s,x)=V (η^2*s) x:=hEq (hTN s hs x hx)
  have hCD:∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η Pe g c s) s:=by
    intro s hs
    exact WienerExteriorMatching.center_jet_transfer hρ.le hη g (c:=c) (hSmall s (Ioo_subset_Icc_self hs)).le
      hPe (he s (Ioo_subset_Icc_self hs)) (hHD s hs).1
  obtain ⟨_,hW,Uo,hUo,Ao,hAo,C,hC,hRange,hSpeed,_,hMod⟩:=
    WienerCoreIntervalField.properties hρ hT.le hη hg.continuousOn
      (fun s hs=>(hGood s hs).2.2.1) (fun s hs=>(hGood s hs).1)
      (fun s hs=>(hGood s hs).2.1) hPe hcPe hc.continuousOn ε
  have hBD:∀s∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T (WienerCoreIntervalField.field hρ.le η ε Pe g c) s ''
        Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g 0))=
      Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g s)):=by
    apply WienerOsgoodBoundaryImage.boundary_image hρ hT hUo hAo hC hRange.le
      hW hSpeed hMod hg.continuousOn hgC1 hSmall
    intro s hs θ
    exact WienerExteriorMatching.radius_jet_transfer hρ.le hη ε g c (hSmall s (Ioo_subset_Icc_self hs)).le
      hPe (he s (Ioo_subset_Icc_self hs)) θ ((hHD s hs).2 θ)
  obtain ⟨hμT,hωT⟩:=WienerPhysicalPatchTransport.exactTransport hρ hη hT ε hg.continuousOn
    hc.continuousOn (fun s hs=>(hGood s hs).2.2.1) (fun s hs=>(hGood s hs).1)
    (fun s hs=>(hGood s hs).2.1) hPe hcPe hCD hBD
  have hμ0:WienerPhysicalDensityFlow.density hρ.le 1 η g c 0=fun x=>DiskDensity.density η (x-b):=by
    funext x
    simpa only [one_mul] using WienerPhysicalDensityFlow.initial_density hρ.le hη 1 hg0 hc0 x
  have hω0:WienerPhysicalDensityFlow.density hρ.le ε η g c 0=fun x=>ε*DiskDensity.density η (x-b):=by
    funext x
    exact WienerPhysicalDensityFlow.initial_density hρ.le hη ε hg0 hc0 x
  rw [hμ0] at hμT
  rw [hω0] at hωT
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,(fun s hs=>(hHD s hs).1),
    Pe,N,hPe,hcPe,hN,hNU,hTN,hEq,?_,hμT,hωT,?_,?_,?_⟩
  · exact (WienerPhysicalDensityFlow.regularFlow hρ hη hg.continuousOn hc.continuousOn hSmall hT hPe hcPe (ε:=ε)).1
  · exact WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg.continuousOn hc.continuousOn hSmall (ε:=1)
  · exact WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg.continuousOn hc.continuousOn hSmall (ε:=ε)
  · intro τ hτ
    have hs:=WienerPhysicalDensityFlow.clock_mem hη hτ
    simpa only [one_smul] using WienerPhysicalCentroid.physical_density_first_moment hρ.le hη 1 g c
      ((hSmall _ hs).le) (hGood _ hs).2.1 (hGood _ hs).1

end EulerLean.Patch.LocalExteriorPhysicalPatchTransport
