/-
GLOBAL original observer bound from actual material admissibility,
source PDF27 (3.19), PDF88. The SAME provided base-radius profiles are
identified with actual admissible patches by intrinsic physical modes.
Their true GLOBAL large-strip sums give all smaller-strip/difference sums
before the static graph/field estimate. Actual closed field/Jacobian C0,
smooth spatial slices and divergence zero construct ONE compact stream
per branch. Its globally continuous actual field matches on the true
closed2eta carriers, so BOTH weighted integrals precede the literal
observer-error identity. Static harmonic estimates use closedR/2 inside
the spatially smooth OPEN R ball; hence the honest numeric factor is192.
Delta REMAINS the finite original FULL-R gradient-difference norm at the
actual raw centroids, with continuity/integrability derived before use.
No local slow-growth law, Delta derivative, supplied stream/weighted
integrability, incoming error identity or O(eta²) graph cap is assumed.
Admissibility itself is the already proved continuation output upstream.
No temporal-infinity or outside-slab Euler extension is asserted.
-/
import EulerLean.Patch.WienerAdmissibleDeformation
import EulerLean.Patch.MaterialObserverIntegral
import EulerLean.Patch.WeightedRadialObserverDifference
import EulerLean.Patch.CompactMatchingStreamC0
import EulerLean.Patch.TranslatedGradientDifferenceC0

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WienerAdmissibleObserverC0
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open WienerAreaChart WienerAreaChartGeometry
open scoped Topology
local notation "E"=>Space ℤ

theorem bound {H η ε κ Λ J Q₀ L ρ R A:ℝ} (hH:0≤H) (hρ:0≤ρ) (hη:0<η) (hκ:0<κ)
    (hR:0<R) (hηR:η≤R/8) (hA0:0≤A) (hCap:J*η^2≤1/1024)
    {V:Fin 2→ℝ→Plane→Plane} {μ:Fin 2→ℝ→Plane→ℝ}
    (hAd:∀i,∀t∈Icc (0:ℝ) H,WienerAdmissiblePrefix.AdmissibleAt η ε κ Λ (J*η^2) Q₀ L (V i) (μ i) t)
    (hRange:∀t∈Icc (0:ℝ) H,ρ≤κ/2-Λ*t)
    (g:Fin 2→Icc (0:ℝ) H→E)
    (hModes:∀i,∀t:Icc (0:ℝ) H,coefficients (weight ρ 1) (g i t)=WienerIntrinsicProfile.modes η (μ i t))
    (hb:∀i,ContinuousOn (MaterialDiskForcingTime.firstMoment (μ i)) (Icc 0 H))
    (hVC:∀i,ContinuousOn (Function.uncurry (V i))
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧
        p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) p.1) R})
    (hSlice:∀i,∀t∈Icc (0:ℝ) H,ContDiffOn ℝ (⊤:ℕ∞) (V i t)
      (Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) t) R))
    (hJac:∀i,ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V i p.1) p.2)
      {p:ℝ×Plane | p.1∈Icc (0:ℝ) H ∧
        p.2∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) p.1) R})
    (hDiv:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      LinearMap.trace ℝ Plane (fderiv ℝ (V i t) x).toLinearMap=0)
    (hCurl:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.ball (MaterialDiskForcingTime.firstMoment (μ i) t) R,
      PlanarConvection.curlMap (fderiv ℝ (V i t) x)=0)
    (hA:∀i,∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (MaterialDiskForcingTime.firstMoment (μ i) t) R,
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
          ‖O 0-O 1‖≤192*η^2/R*(A*D+J*η^2*Δ t):=by
  classical
  let b:Fin 2→ℝ→Plane:=fun i=>MaterialDiskForcingTime.firstMoment (μ i)
  have hEtaHalf:2*η≤R/2:=by linarith only [hηR,hR]
  have hExtension (i:Fin 2):∃F:ℝ×Plane→Plane,Continuous F ∧
      ∀t∈Icc (0:ℝ) H,∀x∈Metric.closedBall (b i t) (2*η),F (t,x)=V i t x:=by
    obtain ⟨P,N,B,_,_,hPD,_,_,_,_,_,hTN,_,hEq⟩:=
      CompactMatchingStreamC0.exists_compact_stream hH hR (by linarith only [hR]:R/2<R)
        (hb i) ((hVC i).mono (fun p hp=>⟨hp.1,Metric.ball_subset_closedBall hp.2⟩))
        (hSlice i) ((hJac i).mono (fun p hp=>⟨hp.1,Metric.ball_subset_closedBall hp.2⟩)) (hDiv i)
    refine ⟨StreamTestDerivatives.streamTest P,?_,?_⟩
    · change Continuous (fun p:ℝ×Plane=>Complex.I*
        ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (fun x=>P (p.1,x)) p.2)))
      exact continuous_const.mul ((InnerProductSpace.toDual ℝ Plane).symm.continuous.comp hPD)
    · intro t ht x hx
      exact (hEq (t,x) (hTN t ht x (Metric.closedBall_subset_closedBall hEtaHalf hx)) ht).1
  choose F hF hFEq using hExtension
  have hDelta:=TranslatedGradientDifferenceC0.properties hH hR (hb 0) (hb 1) (hJac 0) (hJac 1)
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
  let S:Fin 2→Set Plane:=fun i=>Metric.ball (b i t) R
  have hS (i:Fin 2):IsOpen (S i):=Metric.isOpen_ball
  have hVs (i:Fin 2):DifferentiableOn ℝ (V i t) (S i):=
    (hSlice i t t.property).differentiableOn (by simp)
  have hBalls (i:Fin 2):Metric.closedBall (b i t) (R/2)⊆S i:=
    Metric.closedBall_subset_ball (by linarith only [hR])
  have hMapDiv (i:Fin 2) (x:Plane) (hx:x∈S i):PlanarDivCurl.divergenceMap (fderiv ℝ (V i t) x)=0:=by
    simpa only [PlanarDivCurl.divergenceMap_apply] using hDiv i t t.property x hx
  have hAB (i:Fin 2) (x:Plane) (hx:x∈Metric.sphere (b i t) (R/2)):
      ‖fderiv ℝ (V i t) x‖≤A:=
    hA i t t.property x (Metric.closedBall_subset_closedBall (by linarith only [hR])
      (Metric.sphere_subset_closedBall hx))
  have hOriginal (i:Fin 2):=MaterialObserverIntegral.error_eq hρ hη (g i t) (hNorm i) (b i t)
    ((hF i).comp (continuous_const.prodMk continuous_id)) (hFEq i t t.property) (hTag i)
  have hStatic:=WeightedRadialObserverDifference.weighted_difference hρ (hρ.trans (hRange t t.property))
    ((hRange t t.property).trans (by linarith only [hκ]:κ/2-Λ*t≤κ-Λ*t))
    (g 0 t) (g 1 t) (hNorm 0) (hNorm 1) hH0 hH1 hR0 hR1 hDiff hB1
    (hS 0) (hS 1) (hVs 0) (hVs 1) (hMapDiv 0) (fun x hx=>hCurl 0 t t.property x hx)
    (hMapDiv 1) (fun x hx=>hCurl 1 t t.property x hx) (half_pos hR) hA0 ENNReal.toReal_nonneg
    (hBalls 0) (hBalls 1) (hAB 0)
    (fun z hz=>(hDelta.1 t t.property).2 z
      (Metric.closedBall_subset_closedBall (by linarith only [hR]) (Metric.sphere_subset_closedBall hz)))
    hη (by linarith only [hηR]:η≤(R/2)/4)
  refine ⟨hOriginal,?_⟩
  dsimp only
  rw [(hOriginal 0).2.2,(hOriginal 1).2.2]
  apply hStatic.trans
  have hDeltaNonneg:0≤TranslatedGradientDifference.norm R (V 0) (V 1)
      (MaterialDiskForcingTime.firstMoment (μ 0)) (MaterialDiskForcingTime.firstMoment (μ 1)) t:=ENNReal.toReal_nonneg
  have hh:=mul_le_mul_of_nonneg_left hBN1 hDeltaNonneg
  have hFactor:96*η^2/(R/2)=192*η^2/R:=by field_simp;ring
  rw [hFactor]
  apply mul_le_mul_of_nonneg_left _ (by positivity:0≤192*η^2/R)
  dsimp only [TranslatedGradientDifference.norm] at hh ⊢
  nlinarith only [hh]

end EulerLean.Patch.WienerAdmissibleObserverC0
