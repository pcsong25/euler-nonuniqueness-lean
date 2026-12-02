/-
Source-data-only local BOUNDARY evolution for an actual physical compact
smooth stream. The source local harmonicity is imposed only on its genuine
provided spatial region. Its solenoidal identity and all qualitative core
field/mean estimates are derived, without asserting a smooth moving-frame
stream. The SAME selected source coefficient/centroid path has its true
centroid mean jet and FULL contour-range transport by the actual core
point flow at EVERY closed time.

No coefficient curve, mean, core regularity, angular flow, boundary image,
normal equation or radius geometry is an input oracle. The physical
regular-flow construction and its moving-affine identification, literal
density transport and full quantitative Lemma3.4 interval remain separate.
-/
import EulerLean.Patch.WienerClosedNormalEvolution
import EulerLean.Patch.WienerCoreIntervalField

noncomputable section
namespace EulerLean.Patch.WienerLocalBoundaryEvolution
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry WienerCoreIntervalField
open scoped Topology ContDiff
local notation "E" => Space ℤ
local notation "ρ" => (1/256:ℝ)

theorem exists_local_evolution (ε:ℝ) {Ptime:ℝ} (hPtime:0<Ptime)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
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
  have hVs:ContDiff ℝ (⊤:ℕ∞) (StreamTestDerivatives.streamTest P):=
    StreamTestDerivatives.contDiff_streamTest hP
  have hV:ContinuousOn (Function.uncurry V) (Icc 0 Ptime ×ˢ S):=hVs.continuous.continuousOn
  have hDV:∀t∈Icc (0:ℝ) Ptime,DifferentiableOn ℝ (V t) S:=
    fun t _=>(hVs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) |>.differentiableOn
  have hDiv:∀t∈Icc (0:ℝ) Ptime,∀x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V t) x)=0:=by
    intro t _ x _
    simpa only [PlanarDivCurl.divergenceMap_apply,V,ConvectionIntegration.streamTest,
      StreamTestDerivatives.streamTest,Function.comp_def,id_eq] using!
      ConvectionIntegration.trace_fderiv_streamTest (hP.comp (contDiff_const.prodMk contDiff_id)) x
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,_,hg0,hc0,hGood,hHD⟩:=
    WienerClosedNormalEvolution.exists_local_evolution ε hPtime hS hconv hV hDV hDiv hCurl
      hr hR hA0 hBalls hA hη hηR
  obtain ⟨_,hW,U,hU,Ao,hAo,C,hC,hRange,hSpeed,_,hMod⟩:=
    WienerCoreIntervalField.properties (by norm_num:0<ρ) hT.le hη hg.continuousOn
      (fun t ht=>(hGood t ht).2.2.1) (fun t ht=>(hGood t ht).1)
      (fun t ht=>(hGood t ht).2.1) hP hcP hc.continuousOn ε
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,?_,?_⟩
  · intro t ht
    exact (hHD t ht).1
  · apply WienerOsgoodBoundaryImage.boundary_image (by norm_num:0<ρ) hT hU hAo hC hRange.le
      hW hSpeed hMod hg.continuousOn hgC1
      (fun t ht=>(hGood t ht).2.2.1.trans_lt (by norm_num))
    intro t ht θ
    exact (hHD t ht).2 θ

end EulerLean.Patch.WienerLocalBoundaryEvolution
