/-
GLOBAL original observer bound from actual material admissibility,
source PDF27 (3.19), PDF88. The SAME provided base-radius profiles are
identified with actual admissible patches by intrinsic physical modes.
Their true GLOBAL large-strip sums give all smaller-strip/difference sums
before the static graph/field estimate. The original smooth solenoidal
exteriors admit actual compact continuous extensions on the true small
carriers; both physical and core weighted integrals precede the literal
observer-error identity. Delta is the finite original gradient-difference
norm at the actual raw centroids, with continuity/integrability derived.
No local slow-growth law, Delta derivative, supplied stream/weighted
integrability, incoming error identity or O(eta²) graph cap is assumed.
Admissibility itself is the already proved continuation output upstream.
-/
import EulerLean.Patch.WienerAdmissibleDeformation
import EulerLean.Patch.MaterialObserverIntegral
import EulerLean.Patch.WeightedRadialObserverDifference
import EulerLean.Patch.ContinuousCompactExteriorExtension
import EulerLean.Patch.TranslatedGradientDifference

noncomputable section
namespace EulerLean.Patch.WienerAdmissibleObserver
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAreaChart WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

theorem bound {H η ε κ Λ J Q₀ L ρ R A:ℝ} (hH:0≤H) (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hR:0<R) (hηR:η≤R/4) (hA0:0≤A) (hCap:J*η^2≤1/1024)
    {V:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ}
    {U:Fin 2→Set (ℝ×Plane)}
    (hAd:∀i,∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Fin 2→Icc (0:ℝ) H→E)
    (hModes:∀i,∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g i t)=WienerIntrinsicProfile.modes η (μ i t))
    (hb:∀i,ContinuousOn (MaterialDiskForcingTime.firstMoment (μ i)) (Icc 0 H))
    (hU:∀i,IsOpen (U i)) (hV:∀i,ContDiffOn ℝ (⊤:ℕ∞) (Function.uncurry (V i)) (U i))
    (hDiv:∀i,∀p∈U i,LinearMap.trace ℝ Plane (fderiv ℝ (V i p.1) p.2).toLinearMap=0)
    (hCurl:∀i,∀p∈U i,PlanarConvection.curlMap (fderiv ℝ (V i p.1) p.2)=0)
    (hTube:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) t) R,(t,x)∈U i)
    (hA:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.sphere (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      ‖fderiv ℝ (V i t) x‖≤A):
    let Δ:=TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1))
    ContinuousOn Δ (Icc 0 H) ∧ IntervalIntegrable Δ volume 0 H ∧
      ∀t:Icc (0:ℝ) H,
        let D:=wienerNorm (κ/2-Λ*t) 1 (coefficients (weight ρ 1) (g 0 t-g 1 t))
        let O:=fun i:Fin 2=>(∫x:Plane,μ i t x • V i t x)-V i t (MaterialDiskForcingTime.firstMoment (μ i) t)
        (∀i,Integrable (fun x:Plane=>μ i t x • V i t x) volume ∧
          Integrable (fun y:Plane=>RadialAreaCentroid.density
            (WienerRadialChart.radius hρ (coordinate hρ (g i t))) y •
              V i t (MaterialDiskForcingTime.firstMoment (μ i) t+η • y)) volume ∧
          O i=RadialExteriorAveragingError.error η (V i t) (MaterialDiskForcingTime.firstMoment (μ i) t)
            (radialCoefficients hρ (g i t))) ∧
          ‖O 0-O 1‖≤96*η^2/R*(A*D+J*η^2*Δ t):=by
  classical
  let b:Fin 2→ℝ→Plane:=fun i=>MaterialDiskForcingTime.firstMoment (μ i)
  have hFour:4*η≤R:=by linarith only [hηR]
  have hExtension (i:Fin 2):∃F:ℝ×Plane→Plane,Continuous F ∧
      ∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (b i t) (2*η),F (t,x)=V i t x:=by
    let c:PUnit.{1}→ℝ→Plane:=fun _=>b i
    have hC (j:PUnit.{1}):ContinuousOn (c j) (Icc 0 H):=hb i
    have hSep:∀t∈Icc (0:ℝ) H,∀j k:PUnit.{1},j≠k→64*η≤‖c j t-c k t‖:=by
      intro t ht j k hjk
      exact (hjk (Subsingleton.elim _ _)).elim
    have hTu:ClusterSupportTube.tube c H (2*(2*η))⊆U i:=by
      intro p hp
      obtain ⟨j,hj⟩:=mem_iUnion.mp hp
      obtain ⟨ht,hx⟩:=(ClusterSupportTube.mem_componentTube_iff c j H (2*(2*η)) p).mp hj
      apply hTube i p.1 ht p.2
      exact Metric.closedBall_subset_closedBall (by linarith only [hFour]) hx
    obtain ⟨Pe,W,N,_,_,_,hW,_,_,_,_,hTN,_,hEq,_⟩:=
      ContinuousCompactExteriorExtension.exists_compact_exterior hH (by positivity:0<2*η)
        (by positivity:0<64*η) (by linarith:2*η≤64*η/16) hC hSep (hU i) (hV i) (hDiv i) hTu
    refine ⟨W,hW.continuous,?_⟩
    intro t ht x hx
    exact hEq (hTN (ClusterSupportTube.mem_tube c PUnit.unit ht hx))
  choose F hF hFEq using hExtension
  have hOffset (i:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) H) (z:Plane) (hz:z∈Metric.closedBall (0:Plane) R):
      (t,b i t+z)∈U i:=by
    apply hTube i t ht (b i t+z)
    simpa only [b,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,dist_zero_right,sub_zero] using hz
  have hDelta:=TranslatedGradientDifference.properties hH hR (hb 0) (hb 1)
    (hU 0) (hU 1) (hV 0) (hV 1) (hOffset 0) (hOffset 1)
  have hDef (i:Fin 2):=WienerAdmissibleDeformation.bounds hρ hη hκ hCap (hAd i) hRange (g i) (hModes i)
  refine ⟨hDelta.2.1,hDelta.2.2,?_⟩
  intro t
  obtain ⟨hR0,hH0,hN0,hP0,hB0,hBN0,hS0,_,_,_,_⟩:=hDef 0 t
  obtain ⟨hR1,hH1,hN1,hP1,hB1,hBN1,hS1,_,_,_,_⟩:=hDef 1 t
  have hSmall:J*η^2≤1/64:=hCap.trans (by norm_num)
  have hNorm (i:Fin 2):‖g i t‖≤1/64:=(hDef i t).2.2.1.trans hSmall
  have hTag (i:Fin 2):μ i t=ᵐ[volume] WienerSlowPhysicalEvolution.initialDensity hρ η (b i t) (g i t):=
    (hDef i t).2.2.2.1
  have hSum (i:Fin 2):Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖coefficients (weight ρ 1) (g i t) m‖):=
    (WienerNormalRemainder.summable_lower (k:=1) (hDef i t).2.2.2.2.2.2.1).1
  have hDiff:Summable (fun m=>weight (κ/2-Λ*t) 1 m*‖coefficients (weight ρ 1) (g 0 t-g 1 t) m‖):=by
    rw [WienerLogDifference.coefficients_sub]
    exact (RadialExteriorMonomialBounds.sub_bound (hSum 0) (hSum 1)).1
  let S:Fin 2→Set Plane:=fun i=>(fun x:Plane=>((t:ℝ),x)) ⁻¹' U i
  have hS (i:Fin 2):IsOpen (S i):=(hU i).preimage (continuous_const.prodMk continuous_id)
  have hVs (i:Fin 2):DifferentiableOn ℝ (V i t) (S i):=
    ((hV i).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx=>hx)).differentiableOn (by simp)
  have hBalls (i:Fin 2):Metric.closedBall (b i t) R⊆S i:=hTube i t t.property
  have hMapDiv (i:Fin 2) (x:Plane) (hx:x∈S i):PlanarDivCurl.divergenceMap (fderiv ℝ (V i t) x)=0:=by
    simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv i (t,x) hx
  have hOriginal (i:Fin 2):=MaterialObserverIntegral.error_eq hρ hη (g i t) (hNorm i) (b i t)
    ((hF i).comp (continuous_const.prodMk continuous_id)) (hFEq i t t.property) (hTag i)
  have hStatic:=WeightedRadialObserverDifference.weighted_difference hρ (hρ.trans (hRange t t.property))
    ((hRange t t.property).trans (by linarith only [hκ]:κ/2-Λ*t≤κ-Λ*t))
    (g 0 t) (g 1 t) (hNorm 0) (hNorm 1) hH0 hH1 hR0 hR1 hDiff hB1
    (hS 0) (hS 1) (hVs 0) (hVs 1) (hMapDiv 0) (fun x hx=>hCurl 0 (t,x) hx)
    (hMapDiv 1) (fun x hx=>hCurl 1 (t,x) hx) hR hA0 ENNReal.toReal_nonneg
    (hBalls 0) (hBalls 1) (hA 0 t t.property)
    (fun z hz=>(hDelta.1 t t.property).2 z (Metric.sphere_subset_closedBall hz)) hη hηR
  refine ⟨hOriginal,?_⟩
  dsimp only
  rw [(hOriginal 0).2.2,(hOriginal 1).2.2]
  apply hStatic.trans
  have hDeltaNonneg:0≤TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=ENNReal.toReal_nonneg
  have hh:=mul_le_mul_of_nonneg_left hBN1 hDeltaNonneg
  apply mul_le_mul_of_nonneg_left _ (by positivity:0≤96*η^2/R)
  dsimp only [TranslatedGradientDifference.norm] at hh ⊢
  nlinarith only [hh]

end EulerLean.Patch.WienerAdmissibleObserver
