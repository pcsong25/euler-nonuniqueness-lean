import EulerLean.Patch.HierarchySourceShapeRateC1
import EulerLean.Patch.SourceShapePathRegularity

/-!
# Actual normalized source A/U/V paths and scalar dynamics

Source PDF pp.23--24,33,(3.11),(4.7). Original transported centroid AC
and the honest WHOLE-prefix source chart derive actual A/U/V AC, with
no phase continuity premise. The selected-time hierarchy shape producer
then gives TRUE scalar jets on the SAME paths. A temporary fixed chart
anchor is the existing phase VALUE at the query, solely to differentiate
angle-free coordinates; neither phase nor flow is changed. Closed-prefix
value identities hold on an actual neighborhood of each interior query
before transferring derivatives. No coordinate AC/jet/rate or future
comparison certificate is an input. This normalized-clock theorem leaves
physical conversion and stable/unstable integration separate.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceShapeDynamicsC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField
open scoped ENNReal Topology

/-- The original whole-prefix chart gives AC paths and genuine source scalar jets. -/
theorem exists_bound : ∃ C : ℝ, 0 < C ∧
    ∀ {T q L δ S : ℝ} (_hT : 0 < T) (_hq : 3 ≤ q) (_hL : Real.log 8 ≤ L)
    (_hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (_hδ : 0 < δ) (_hδmax : δ ≤ 1/64)
    {n N : ℕ} (_hnN : n ≤ N) (_hS : 0 ≤ S) {tin : ℝ} (_htin : 0 ≤ tin)
    (_hEnd : tin+Scales.tau q L n*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (_hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1 : MemLp Ω₀ 1 volume) (_hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (_htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (_h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (_hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (_hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (_hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (_hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (_hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))),
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
    let Vn := ClusterVarianceDynamics.exteriorField strength ν un
    let y := fun z j => centers ν j z
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s∈Icc (0:ℝ) S, |A s-1|≤1/16) →
    (∀ s∈Icc (0:ℝ) S, |U s|≤1/16) → (∀ s∈Icc (0:ℝ) S, |V s|≤1/16) →
    (∀ s∈Icc (0:ℝ) S, ‖ξ s‖≤1/16) →
    (∀ s∈Icc (0:ℝ) S, CenteredChart.axesCLM (y s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    AbsolutelyContinuousOnInterval A 0 S ∧ AbsolutelyContinuousOnInterval U 0 S ∧
      AbsolutelyContinuousOnInterval V 0 S ∧
    ∀ s ∈ Ioo (0 : ℝ) S, ∀ Z : Plane,
      (∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
        x ∉ Metric.closedBall (Z+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j (time tin τ s) x=0) →
      (∀ j, centers (μ n) j (time tin τ s) ∈
        Metric.closedBall (Z+(Scales.R L n : Plane)) (δ*Scales.R L n)) →
      ∀ r ell : ℝ, 0 < r → 0 < ell → r ≤ ell/8 → 4*(d*r) < δ*Scales.R L n →
      (∀ j, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
      (∀ i j, j ≠ i → ell ≤ ‖centers ν i s-centers ν j s‖) →
      ∃ AD UD VD : ℝ, HasDerivAt A AD s ∧ HasDerivAt U UD s ∧ HasDerivAt V VD s ∧
        |AD|+|UD-coordinateRate (A s,U s,V s)*U s|+|VD+coordinateRate (A s,U s,V s)*V s| ≤
          C*(‖ξ s‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
              (∑ j, CorrectedEnergyStatic.variance (ν j s))) := by
  obtain ⟨C₀,hC₀,hRate⟩ := HierarchySourceShapeRateC1.exists_bound
  refine ⟨3*C₀,by positivity,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un := velocity tin τ d (fun t => canonicalVelocity (Ω t))
  let Vn := ClusterVarianceDynamics.exteriorField strength ν un
  let y := fun z j => centers ν j z
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  intro A U V θ ξ hA hU hV hξ hchart
  have hb (j:Fin 4) : AbsolutelyContinuousOnInterval (fun z=>y z j) 0 S:=
    (SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd hflow hΩtr hΩ1 hΩTop
      (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hc n hnN j) (hμ n hnN j)).1
  have hAxes:=SourceShapePathRegularity.axes_ac hb
  have hAC:=SourceShapePathRegularity.coordinates_ac hAxes A U V θ ξ
    (fun z hz=>hA z (by simpa only [uIcc_of_le hS] using hz))
    (fun z hz=>hU z (by simpa only [uIcc_of_le hS] using hz))
    (fun z hz=>hV z (by simpa only [uIcc_of_le hS] using hz))
    (fun z hz=>hchart z (by simpa only [uIcc_of_le hS] using hz))
  have hBox (z:ℝ) (hz:z∈Icc (0:ℝ) S) : (A z,U z,V z)∈smallSaddleBox:=by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp (hA z hz)).1,(abs_le.mp (hA z hz)).2,
        (abs_le.mp (hU z hz)).1,(abs_le.mp (hU z hz)).2,
        (abs_le.mp (hV z hz)).1,(abs_le.mp (hV z hz)).2]
  have hcoord (z:ℝ) (hz:z∈Icc (0:ℝ) S) :
      Intrinsic.A (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2=A z ∧
      ActualSaddle.U (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2=U z ∧
      ActualSaddle.V (CenteredChart.axesCLM (y z)).1.1 (CenteredChart.axesCLM (y z)).1.2=V z :=
    SourceShapePathRegularity.coordinates_eq ((A z,U z,V z),(θ z,ξ z)) (hBox z hz) (hchart z hz)
  refine ⟨hAC.1,hAC.2.1,hAC.2.2,?_⟩
  intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep
  have hsC:=Ioo_subset_Icc_self hs
  obtain ⟨_,_,v,hJet,hBound⟩:=hRate hT hq hL hScale hδ hδmax hnN hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ s hs Z hcarrier hCenters
    r ell hr hell hrl hMargin hsupp hsep (θ s) ((A s,U s,V s),(θ s,ξ s)) (hBox s hsC)
    (by simp only [sub_self,abs_zero];positivity) (hξ s hsC) (hchart s hsC)
  let PA : FullChartSmooth.Parameters →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ×ℝ×ℝ) (ℝ×Plane))
  let PU : FullChartSmooth.Parameters →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ×ℝ×ℝ) (ℝ×Plane)))
  let PV : FullChartSmooth.Parameters →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)).comp
      (ContinuousLinearMap.fst ℝ (ℝ×ℝ×ℝ) (ℝ×Plane)))
  have hAD : HasDerivAt A v.1.1 s:=by
    have hh : HasDerivAt (fun z=>Intrinsic.A (CenteredChart.axesCLM (y z)).1.1
        (CenteredChart.axesCLM (y z)).1.2) v.1.1 s:=by
      simpa only [PA,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',Function.comp_def,ForwardChart.forward] using!
        PA.hasFDerivAt.comp_hasDerivAt s hJet
    apply hh.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
    exact (hcoord z hz).1.symm
  have hUD : HasDerivAt U v.1.2.1 s:=by
    have hh : HasDerivAt (fun z=>ActualSaddle.U (CenteredChart.axesCLM (y z)).1.1
        (CenteredChart.axesCLM (y z)).1.2) v.1.2.1 s:=by
      simpa only [PU,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',Function.comp_def,ForwardChart.forward] using!
        PU.hasFDerivAt.comp_hasDerivAt s hJet
    apply hh.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
    exact (hcoord z hz).2.1.symm
  have hVD : HasDerivAt V v.1.2.2 s:=by
    have hh : HasDerivAt (fun z=>ActualSaddle.V (CenteredChart.axesCLM (y z)).1.1
        (CenteredChart.axesCLM (y z)).1.2) v.1.2.2 s:=by
      simpa only [PV,ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',Function.comp_def,ForwardChart.forward] using!
        PV.hasFDerivAt.comp_hasDerivAt s hJet
    apply hh.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with z hz
    exact (hcoord z hz).2.2.symm
  let e:=v-OffsetErrors.centralShapeVelocity (CenteredChart.axesCLM (y s))
  have hEA : |v.1.1|≤‖e‖:=by
    have hh:=(norm_fst_le e.1).trans (norm_fst_le e)
    simpa only [e,OffsetErrors.centralShapeVelocity,Prod.fst_sub,Prod.snd_sub,sub_zero,Real.norm_eq_abs] using hh
  have hEU : |v.1.2.1-coordinateRate (A s,U s,V s)*U s|≤‖e‖:=by
    have hh:=((norm_fst_le e.1.2).trans (norm_snd_le e.1)).trans (norm_fst_le e)
    simpa only [e,OffsetErrors.centralShapeVelocity,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
      (hcoord s hsC).1,(hcoord s hsC).2.1,(hcoord s hsC).2.2] using hh
  have hEV : |v.1.2.2+coordinateRate (A s,U s,V s)*V s|≤‖e‖:=by
    have hh:=((norm_snd_le e.1.2).trans (norm_snd_le e.1)).trans (norm_fst_le e)
    simpa only [e,OffsetErrors.centralShapeVelocity,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,neg_mul,sub_neg_eq_add,
      (hcoord s hsC).1,(hcoord s hsC).2.1,(hcoord s hsC).2.2] using hh
  refine ⟨v.1.1,v.1.2.1,v.1.2.2,hAD,hUD,hVD,?_⟩
  calc
    _ ≤ 3*‖e‖:=by linarith only [hEA,hEU,hEV]
    _ ≤ 3*(C₀*(‖ξ s‖^2+τ*Scales.h L^Scales.beta q+
        (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn s)*
          (∑ j,CorrectedEnergyStatic.variance (ν j s)))):=
      mul_le_mul_of_nonneg_left hBound (by norm_num)
    _ = _:=by ring

end EulerLean.Patch.HierarchySourceShapeDynamicsC1
