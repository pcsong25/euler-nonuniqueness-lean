import EulerLean.Patch.HierarchySourceShapeResidualC1
import EulerLean.Patch.HierarchyNormalizedRemoteShapeSplitC1
import EulerLean.Vortex.SourceQuadraticShapeDifference

/-! Actual triggered-minus-quiet A/U/V equation, source53–54.
BOTH original canonical/tag transports and current source geometry feed the
proved centroid equation. The same normalized lower/upper fields appear
in the exact vector difference; the offset difference retains its quadratic
weights and patch errors retain ALL four genuine current variances.
No supplied jet, field law, time-dependent phase regularity, desired
proportional estimate, future crossing or reset transport is an input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceShapeDifferenceC1
open Set MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField FullChartSmooth
open SourceQuadraticShapeDifference HierarchyNormalizedRemoteSplit
open scoped ENNReal Topology

theorem exists_bound : ∃ Cpatch : ℝ, 0 < Cpatch ∧ ∃ Cquad : ℝ, 0 < Cquad ∧
    ∀ {T q L δ S : ℝ} (_hT:0<T) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    {n N:ℕ} (_hnN:n≤N) (_hS:0≤S) {tin:ℝ} (_htin:0≤tin)
    (_hEnd:tin+Scales.tau q L n*S≤T)
    (Ω:Fin 2 → ℝ → Plane → ℝ) (Ω₀:Fin 2 → Plane → ℝ) (X Y:Fin 2 → ℝ → Plane → Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn T (Ω κ) (Ω₀ κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω₀ κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω₀ κ) ⊤ volume)
    (μ:Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀:Fin 2 → ℕ → Fin 4 → Plane → ℝ)
    (_htr:∀κ,∀k≤N,∀j,Flow.ExactTransportOn T (μ κ k j) (μ₀ κ k j) (X κ))
    (_hInit:∀κ,Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ₀ κ))
    (_h1:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) 1 volume)
    (_hTop:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ κ k j x)
    (_hmass:∀κ,∀k≤N,∀j,(∫x:Plane,μ₀ κ k j x)=1)
    (_hCS:∀κ,∀k≤N,∀j,HasCompactSupport (μ₀ κ k j))
    (_hμ:∀κ,∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ κ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
    let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
    let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
    let y:=fun h z j=>centers (ν h) j z
    ∀s∈Ioo (0:ℝ) S,∀Z:Fin 2 → Plane,
    (∀h,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ h k j (time tin τ s) x=0) →
    (∀h j,centers (μ h n) j (time tin τ s)∈
      Metric.closedBall (Z h+(Scales.R L n:Plane)) (δ*Scales.R L n)) →
    ∀r ell:ℝ,0<r → 0<ell → r≤ell/8 → 4*(d*r)<δ*Scales.R L n →
    (∀h j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν h) j s) r → ν h j s x=0) →
    (∀h i j,j≠i → ell≤‖centers (ν h) i s-centers (ν h) j s‖) →
    ∀p:Fin 2 → FullChartSmooth.Parameters,
    (∀h,(p h).1∈smallSaddleBox) → (∀h,‖(p h).2.2‖≤1/16) →
    (∀h,CenteredChart.axesCLM (y h s)=inverseTuple (p h)) →
    let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
    let Hlower:=fun h=>centered tin τ d (lower q L n strength (μ h)) s (m h)
    let Hupper:=fun h=>centered tin τ d (upper q L N n strength (μ h)) s (m h)
    let Plower:=fun h=>SourceShapeProjection.projected (p h) (Hlower h)
    let Pupper:=fun h=>SourceShapeProjection.projected (p h) (Hupper h)
    let e:=fun h j=>deriv (centroid (ν h j)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
    let E:=fun h=>(1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r)
      (centers (ν h)) (Vn h) s)*(∑j,CorrectedEnergyStatic.variance (ν h j s))
    let Q:=fun h z=>SourceShapeProjection.shapeMap (CenteredChart.axesCLM (y h z))
    let central:=fun h:Fin 2=>
      ((0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2):SourceShapeProjection.Shape)
    let patch:=fun h=>HierarchySourceShapeResidualC1.patch (p h) (e h)
    let R:=coordinateError (p 1)-coordinateError (p 0)+
      (Plower 1-Plower 0)+(Pupper 1-Pupper 0)+(patch 1-patch 0)
    (∀h,(∀j,Integrable (fun x:Plane=>ν h j s x*‖x-centers (ν h) j s‖^2) volume) ∧
      (∀j,Integrable (fun x:Plane=>ν h j s x • un h s x) volume) ∧
      HasDerivAt (y h) (fun j=>centroidRate (ν h j) (un h) s) s) ∧
    HasDerivAt (fun z=>Q 1 z-Q 0 z) (central 1-central 0+R) s ∧
    deriv (fun z=>Q 1 z-Q 0 z) s=central 1-central 0+R ∧
    ‖coordinateError (p 1)-coordinateError (p 0)‖≤Cquad*
      ((‖(p 1).2.2‖+‖(p 0).2.2‖)*‖(p 1).2.2-(p 0).2.2‖+
        ‖(p 0).2.2‖^2*‖SourceQuadraticOffsetDifference.shapeCoordinates (p 1)-
          SourceQuadraticOffsetDifference.shapeCoordinates (p 0)‖) ∧
    (∀h,‖patch h‖≤Cpatch*E h) ∧ ‖patch 1-patch 0‖≤Cpatch*(E 1+E 0) := by
  obtain ⟨Cpatch,hCpatch,hActual⟩:=HierarchySourceShapeResidualC1.exists_bound
  obtain ⟨Cquad,hCquad,hQuad⟩:=SourceQuadraticShapeDifference.exists_bound
  refine ⟨Cpatch,hCpatch,Cquad,hCquad,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z j=>centers (ν h) j z
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep p hp hξ hchart
  let m:=fun h=>Vortex.centroid (y h s 0) (y h s 1) (y h s 2) (y h s 3)
  let Hlower:=fun h=>centered tin τ d (lower q L n strength (μ h)) s (m h)
  let Hupper:=fun h=>centered tin τ d (upper q L N n strength (μ h)) s (m h)
  let Plower:=fun h=>SourceShapeProjection.projected (p h) (Hlower h)
  let Pupper:=fun h=>SourceShapeProjection.projected (p h) (Hupper h)
  let e:=fun h j=>deriv (centroid (ν h j)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s j
  let Q:=fun h z=>SourceShapeProjection.shapeMap (CenteredChart.axesCLM (y h z))
  let central:=fun h:Fin 2=>
    ((0,coordinateRate (p h).1*(p h).1.2.1,-coordinateRate (p h).1*(p h).1.2.2):SourceShapeProjection.Shape)
  let patch:=fun h=>HierarchySourceShapeResidualC1.patch (p h) (e h)
  have hData (h:Fin 2):=hActual hT hq hL hScale hδ hδmax hnN hS htin hEnd
    (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h) (μ h) (μ₀ h) (htr h) (hInit h)
    (h1 h) (hTop h) (hpos h) (hmass h) (hCS h) (hμ h) s hs (Z h) (hcarrier h)
    (hCenters h) r ell hr hell hrl hMargin (hsupp h) (hsep h) (p h) (hp h) (hξ h) (hchart h)
  have ht:time tin τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg (Scales.tau_pos q L n).le hs.1.le),
      by nlinarith only [hEnd,mul_le_mul_of_nonneg_left hs.2.le (Scales.tau_pos q L n).le]⟩
  have hSplit (h:Fin 2):
      SourceShapeProjection.projected (p h) (fun x=>Vn h s (m h+x))=Plower h+Pupper h:=
    (HierarchyNormalizedRemoteShapeSplitC1.normalized_exterior_shape_split q L hnN strength
      (hflow h) (hΩtr h) (μ h) (μ₀ h) (htr h) (hInit h) (h1 h) (hTop h) tin s ht).2.2.2.2.2 (m h) (p h)
  have hQ (h:Fin 2):HasDerivAt (Q h)
      (central h+coordinateError (p h)+(Plower h+Pupper h)+patch h) s:=by
    have hh:=(hData h).2.2.2.1
    rw [hSplit h] at hh
    exact hh
  let R:=coordinateError (p 1)-coordinateError (p 0)+
    (Plower 1-Plower 0)+(Pupper 1-Pupper 0)+(patch 1-patch 0)
  have hDelta:HasDerivAt (fun z=>Q 1 z-Q 0 z) (central 1-central 0+R) s:=by
    apply ((hQ 1).sub (hQ 0)).congr_deriv
    dsimp only [R]
    simp only [add_sub_add_comm,add_assoc]
  refine ⟨fun h=>⟨(hData h).1,(hData h).2.1,(hData h).2.2.1⟩,
    hDelta,hDelta.deriv,hQuad (p 1) (p 0) (hp 1) (hp 0) (hξ 1) (hξ 0),
    fun h=>(hData h).2.2.2.2.2.2,?_⟩
  exact (norm_sub_le _ _).trans
    ((add_le_add (hData 1).2.2.2.2.2.2 (hData 0).2.2.2.2.2.2).trans_eq (by ring))

end EulerLean.Patch.HierarchySourceShapeDifferenceC1
