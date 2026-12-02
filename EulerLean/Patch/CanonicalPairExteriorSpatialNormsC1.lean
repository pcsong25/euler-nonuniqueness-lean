import EulerLean.Patch.CanonicalPairExteriorRegularityC1
import EulerLean.Patch.NeutralPairSourceNorms

/-!
# Actual closed-time pair A/H from original canonical histories

Source PDF25,31--32. The SAME literal total-minus-pair field and original
transports produce closed V/gradient/Hessian continuity on EACH 3r tube.
True fixed compact offsets of radius2r give exact raw essential-norm
identities and finiteness BEFORE toReal. Compact-max continuity then
proves the literal pair A (including the true cross-center quotient), H,
and genuine L1 of A,H,H squared on the ENTIRE closed physical interval.

The receiving labels are fixed e:Fin2->P and their paths are DEFINED as
actual transported centroids. Only honest original geometry and a positive
closed pair separation are input. No union-continuity shortcut, assigned
center path/current norm/cap, endpoint time jet, temporal infinity,
numerical budget or concentration conclusion is supplied or claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairExteriorSpatialNormsC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

private theorem norm_properties {E:Type*} [NormedAddCommGroup E]
    {a R T:ℝ} (ha:0<a) (haR:a≤R) {b:Fin 2→ℝ→Plane}
    (hb:∀i,ContinuousOn (b i) (Icc (0:ℝ) T)) {F:ℝ×Plane→E}
    (hF:∀i,ContinuousOn F {p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (b i p.1) R}) :
    let raw:=fun t=>eLpNorm (fun x=>F (t,x)) ⊤
      ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood a b t))
    let C:=SourceExteriorNormRegularity.coefficient a b (fun _ t x=>F (t,x))
    (∀t∈Icc (0:ℝ) T,
      MemLp (fun x=>F (t,x)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood a b t)) ∧
      raw t<⊤ ∧ raw t=ENNReal.ofReal (C t)) ∧
    ContinuousOn (fun t=>(raw t).toReal) (Icc (0:ℝ) T):=by
  let raw:=fun t=>eLpNorm (fun x=>F (t,x)) ⊤
    ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood a b t))
  let C:=SourceExteriorNormRegularity.coefficient a b (fun _ t x=>F (t,x))
  have hFields (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 2):
      ContinuousOn (fun x=>F (t,x)) (Metric.closedBall (b i t) a):=
    (hF i).comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx=>⟨ht,Metric.closedBall_subset_closedBall haR hx⟩)
  have hEq (t:ℝ) (ht:t∈Icc (0:ℝ) T):raw t=ENNReal.ofReal (C t):=by
    have hh:=CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq ha (hFields t ht)
    simp_rw [CompactBallEssentialNorm.closedBallsNorm,CompactBallEssentialNorm.closedBallNorm_eq_offset] at hh
    simpa only [raw,C,SourceExteriorNormIdentification.neighborhood,
      SourceExteriorNormRegularity.coefficient,ENNReal.ofReal_coe_nnreal] using hh
  have hRaw (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      MemLp (fun x=>F (t,x)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood a b t)) ∧
      raw t<⊤ ∧ raw t=ENNReal.ofReal (C t):=by
    have hFinite:raw t<⊤:=by rw [hEq t ht];exact ENNReal.ofReal_lt_top
    have hC:=ContinuousOn.iUnion_of_isOpen
      (fun i=>(hFields t ht i).mono Metric.ball_subset_closedBall) (fun _=>Metric.isOpen_ball)
    exact ⟨⟨hC.aestronglyMeasurable (isOpen_iUnion (fun _=>Metric.isOpen_ball)).measurableSet,hFinite⟩,
      hFinite,hEq t ht⟩
  have hOffset (i:Fin 2):Continuous (fun p:Icc (0:ℝ) T×Metric.closedBall (0:Plane) a=>
      F (p.1,b i p.1+p.2)):=by
    have hbc:=continuousOn_iff_continuous_domRestrict.mp (hb i)
    have hp:Continuous (fun p:Icc (0:ℝ) T×Metric.closedBall (0:Plane) a=>
        ((p.1:ℝ),b i p.1+p.2)):=
      (continuous_subtype_val.comp continuous_fst).prodMk
        ((hbc.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
    apply (hF i).comp_continuous hp
    intro p
    refine ⟨p.1.property,Metric.closedBall_subset_closedBall haR ?_⟩
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using p.2.property
  have hReal (t:ℝ) (ht:t∈Icc (0:ℝ) T):(raw t).toReal=C t:=by
    rw [(hRaw t ht).2.2,ENNReal.toReal_ofReal (SourceExteriorNormRegularity.coefficient_nonneg _ _ _ _)]
  exact ⟨hRaw,(SourceExteriorNormRegularity.continuousOn_coefficient hOffset).congr hReal⟩

theorem source_data {T q L δ r s ell ell₀:ℝ} (hT:0<T) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (hr:0<r) (hmargin:3*r+s<ell)
    {n N:ℕ} (hnN:n≤N) (hRmax:3*r≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀l,Flow.ExactTransportOn T (μ k l) (μ₀ k l) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀l,MemLp (μ₀ k l) 1 volume)
    (hTop:∀k≤N,∀l,MemLp (μ₀ k l) ⊤ volume)
    (hpos:∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k l y)
    (hmass:∀k≤N,∀l,(∫y:Plane,μ₀ k l y)=1)
    (hCS:∀k≤N,∀l,HasCompactSupport (μ₀ k l))
    (hμ:∀k≤N,∀l,AEStronglyMeasurable (Function.uncurry (μ k l))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k l t y=0)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ell≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (e:Fin 2→P) (hell₀:0<ell₀)
    (hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖) :
    let b:=fun i:Fin 2=>centroid (μ n (e i))
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
    (∀i,ContinuousOn (b i) (Icc (0:ℝ) T)) ∧
    (∀t∈Icc (0:ℝ) T,
      MemLp (fderiv ℝ (F t)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) ∧
      eLpNorm (fderiv ℝ (F t)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t))<⊤ ∧
      MemLp (fderiv ℝ (fderiv ℝ (F t))) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) ∧
      eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t))<⊤) ∧
    ContinuousOn (NeutralPairSourceNorms.spatialNorm r b F) (Icc (0:ℝ) T) ∧
    ContinuousOn (NeutralPairSourceNorms.hessianNorm r b F) (Icc (0:ℝ) T) ∧
    Integrable (NeutralPairSourceNorms.spatialNorm r b F) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable (NeutralPairSourceNorms.hessianNorm r b F) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable (fun t=>(NeutralPairSourceNorms.hessianNorm r b F t)^2)
      ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    IntervalIntegrable (NeutralPairSourceNorms.spatialNorm r b F) volume 0 T ∧
    IntervalIntegrable (NeutralPairSourceNorms.hessianNorm r b F) volume 0 T ∧
    IntervalIntegrable (fun t=>(NeutralPairSourceNorms.hessianNorm r b F t)^2) volume 0 T:=by
  dsimp only
  let b:=fun i:Fin 2=>centroid (μ n (e i))
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
  have hOuter:0<3*r:=mul_pos (by norm_num) hr
  have hInner:0<2*r:=mul_pos (by norm_num) hr
  have hRadius:2*r≤3*r:=by
    calc
      _≤2*r+r:=le_add_of_nonneg_right hr.le
      _=3*r:=by ring
  have hData:=CanonicalPairExteriorRegularityC1.source_data hT hL hδ hδmax hOuter hmargin hnN hRmax
    ε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
  have hb (i:Fin 2):ContinuousOn (b i) (Icc (0:ℝ) T):=by
    have hh:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
      (htr n hnN (e i)) (memLp_one_iff_integrable.mp (h1 n hnN (e i)))
      (hCS n hnN (e i)) (hμ n hnN (e i))
    simpa only [uIcc_of_le hT.le] using hh.2.1.continuousOn
  have hClosed (i:Fin 2):=
    hData.2.2.2.2 (e i) (e i).property
  have hA:=norm_properties hInner hRadius hb (fun i=>(hClosed i).2.1)
  have hH:=norm_properties hInner hRadius hb (fun i=>(hClosed i).2.2.1)
  have hRaw (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      MemLp (fderiv ℝ (F t)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) ∧
      eLpNorm (fderiv ℝ (F t)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t))<⊤ ∧
      MemLp (fderiv ℝ (fderiv ℝ (F t))) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)) ∧
      eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t))<⊤:=
    ⟨(hA.1 t ht).1,(hA.1 t ht).2.1,(hH.1 t ht).1,(hH.1 t ht).2.1⟩
  have hAC:ContinuousOn (SourceExteriorNormIdentification.spatialNorm (2*r) b F) (Icc (0:ℝ) T):=hA.2
  have hHC:ContinuousOn (NeutralPairSourceNorms.hessianNorm r b F) (Icc (0:ℝ) T):=hH.2
  have hv (i:Fin 2):ContinuousOn (fun t=>F t (b i t)) (Icc (0:ℝ) T):=
    (hClosed i).1.comp (continuousOn_id.prodMk (hb i))
      (fun t ht=>⟨ht,Metric.mem_closedBall_self hOuter.le⟩)
  have hQ:ContinuousOn (NeutralPairSourceNorms.crossRatio b F) (Icc (0:ℝ) T):=
    ((hv 0).sub (hv 1)).norm.div ((hb 0).sub (hb 1)).norm
      (fun t ht=>ne_of_gt (hell₀.trans_le (hPair t ht)))
  have hFullA:ContinuousOn (NeutralPairSourceNorms.spatialNorm r b F) (Icc (0:ℝ) T):=
    fun t ht=>Filter.Tendsto.max (hAC t ht) (hQ t ht)
  exact ⟨hb,hRaw,hFullA,hHC,hFullA.integrableOn_compact isCompact_Icc,
    hHC.integrableOn_compact isCompact_Icc,(hHC.pow 2).integrableOn_compact isCompact_Icc,
    hFullA.intervalIntegrable_of_Icc hT.le,hHC.intervalIntegrable_of_Icc hT.le,
    (hHC.pow 2).intervalIntegrable_of_Icc hT.le⟩

end EulerLean.Patch.CanonicalPairExteriorSpatialNormsC1
