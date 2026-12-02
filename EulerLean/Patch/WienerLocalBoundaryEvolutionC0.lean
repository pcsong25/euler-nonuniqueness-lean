import EulerLean.Patch.WienerClosedNormalEvolution
import EulerLean.Patch.WienerCoreIntervalFieldC0
import EulerLean.Patch.CompactStreamVorticityC0Path

/-!
# Actual local boundary evolution for the SAME C0-time prescribed stream

Closed-time continuity of the actual spatial gradient/Hessian, smooth
spatial slices and one scalar carrier derive the physical field data.
The original source contour producer selects g,c ONCE. Genuine chart
radius geometry and the actual core-field/Osgood construction then prove
its FULL contour-range image at EVERY closed time, including endpoints.

The prescribed stream is fixed before the contour and is never replaced.
No time jet, supplied coefficient/centroid path, normal equation, boundary
image, flow or transport is an input. Source PDF pp.82--86. Actual physical
indicator transport and identification remain separate consumers.
-/

noncomputable section
namespace EulerLean.Patch.WienerLocalBoundaryEvolutionC0
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry WienerCoreIntervalField
open scoped Topology ContDiff
local notation "E" => Space ℤ
local notation "ρ" => (1/256:ℝ)

theorem exists_local_evolution (ε:ℝ) {Ptime:ℝ} (hPtime:0<Ptime)
    {P:ℝ×Plane→ℝ} {K:Set Plane} (hK:IsCompact K)
    (hs:∀τ∈Icc (0:ℝ) Ptime,∀x∉K,P (τ,x)=0)
    (hP:∀τ∈Icc (0:ℝ) Ptime,ContDiff ℝ (⊤:ℕ∞) (fun x=>P (τ,x)))
    (hPD:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fun x=>P (p.1,x)) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ))
    (hPH:ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (fun x=>P (p.1,x))) p.2)
      (Icc (0:ℝ) Ptime ×ˢ univ))
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCurl:∀t∈Icc (0:ℝ) Ptime,∀x∈S,
      PlanarConvection.curlMap (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x)=0)
    {b:Plane} {r R A η:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) Ptime,∀x∈S,
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    ∃T>0,η^2*T≤Ptime ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c (η • mean (by norm_num:0≤ρ) η P g c t) t) ∧
      ∀t∈Icc (0:ℝ) T,
        IntervalContinuousFlow.forward T (field (by norm_num:0≤ρ) η ε P g c) t ''
          Set.range (RadialDomain.contour (radius (by norm_num:0≤ρ) g 0))=
        Set.range (RadialDomain.contour (radius (by norm_num:0≤ρ) g t)) := by
  let V:ℝ→Plane→Plane:=fun t x=>StreamTestDerivatives.streamTest P (t,x)
  have hVs (t:ℝ) (ht:t∈Icc (0:ℝ) Ptime):ContDiff ℝ (⊤:ℕ∞) (V t):=by
    change ContDiff ℝ (⊤:ℕ∞) (fun x:Plane=>Complex.I*((InnerProductSpace.toDual ℝ Plane).symm
      (fderiv ℝ (fun y:Plane=>P (t,y)) x)))
    exact contDiff_const.mul ((InnerProductSpace.toDual ℝ Plane).symm.contDiff.comp
      (contDiff_infty_iff_fderiv.mp (hP t ht)).2)
  have hV:ContinuousOn (Function.uncurry V) (Icc 0 Ptime ×ˢ S):=
    (CompactStreamVorticityC0Path.continuous_field hPD).mono (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hDV:∀t∈Icc (0:ℝ) Ptime,DifferentiableOn ℝ (V t) S:=
    fun t ht=>(hVs t ht).differentiable (by simp) |>.differentiableOn
  have hDiv:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    intro t ht x _
    simpa only [PlanarDivCurl.divergenceMap_apply,V,ConvectionIntegration.streamTest,
      StreamTestDerivatives.streamTest,Function.comp_def,id_eq] using!
      ConvectionIntegration.trace_fderiv_streamTest (hP t ht) x
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,_,hg0,hc0,hGood,hHD⟩:=
    WienerClosedNormalEvolution.exists_local_evolution ε hPtime hS hconv hV hDV hDiv hCurl
      hr hR hA0 hBalls hA hη hηR
  have hSub:Icc (0:ℝ) (η^2*T)⊆Icc (0:ℝ) Ptime:=Icc_subset_Icc le_rfl hTP
  obtain ⟨_,hW,U,hU,Ao,hAo,C,hC,hRange,hSpeed,_,hMod⟩:=
    WienerCoreIntervalFieldC0.properties (by norm_num:0<ρ) hT.le hη hg.continuousOn
      (fun t ht=>(hGood t ht).2.2.1) (fun t ht=>(hGood t ht).1)
      (fun t ht=>(hGood t ht).2.1) hK (fun t ht=>hs t (hSub ht))
      (fun t ht=>hP t (hSub ht))
      (hPD.mono (fun p hp=>⟨hSub hp.1,hp.2⟩))
      (hPH.mono (fun p hp=>⟨hSub hp.1,hp.2⟩)) hc.continuousOn ε
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,?_,?_⟩
  · intro t ht
    exact (hHD t ht).1
  · apply WienerOsgoodBoundaryImage.boundary_image (by norm_num:0<ρ) hT hU hAo hC hRange.le
      hW hSpeed hMod hg.continuousOn hgC1
      (fun t ht=>(hGood t ht).2.2.1.trans_lt (by norm_num))
    intro t ht θ
    exact (hHD t ht).2 θ

end EulerLean.Patch.WienerLocalBoundaryEvolutionC0
