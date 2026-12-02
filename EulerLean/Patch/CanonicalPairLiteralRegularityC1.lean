import EulerLean.Patch.CanonicalPairNormalizedExteriorC1
import EulerLean.Patch.CanonicalPairExteriorRegularityC1
import EulerLean.Patch.SourceNormalizedCentroidC1
import EulerLean.Patch.SourceNormalizationRegularityC1
import EulerLean.Patch.TransportedClusterCanonicalRegularity

/-!
# Genuine receiver regularity of the literal normalized neutral-pair field

PDF23--25,31--32. Original canonical histories and honest physical
qualitative geometry derive true normalized centroids, exact literal
pair exterior, closed receiver spatial data and actual interior V/G C1.
No norm, regularity certificate, surrogate center, P time jet, endpoint
material jet, temporal infinity or concentration is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairLiteralRegularityC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem source_data {T q L δ r s ell:ℝ} (hT:0<T) (hL:Real.log 8≤L)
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
    (e:Fin 2≃P) (hSigns:∀i,ε (e i)=NeutralPairCentroidDynamics.strengths i)
    (tin S:ℝ) (htin:0≤tin) (hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤T) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
    let b:=ClusterCorrectedTransport.centers ν
    let Sn:={p:ℝ×Plane|p.1∈Ioo (0:ℝ) S}∩
      (point tin τ d) ⁻¹' CanonicalPairCompanionMaterialC1.domain T (3*r) (μ n) P
    (∀i,AbsolutelyContinuousOnInterval (b i) 0 S ∧ ContinuousOn (b i) (Icc (0:ℝ) S)) ∧
    ContinuousOn (Function.uncurry Vn) (Icc (0:ℝ) S×ˢuniv) ∧
    (∀i,
      let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) S ∧ p.2∈Metric.closedBall (b i p.1) (3*(r/d))}
      ContinuousOn (Function.uncurry Vn) D ∧
      ContinuousOn (spatialJacobian (Function.uncurry Vn)) D ∧
      ContinuousOn (spatialHessian (Function.uncurry Vn)) D ∧
      ∀a∈Icc (0:ℝ) S,
        ContDiffOn ℝ (⊤:ℕ∞) (Vn a) (Metric.ball (b i a) (3*(r/d))) ∧
        ∀x∈Metric.ball (b i a) (3*(r/d)),
          LinearMap.trace ℝ Plane (fderiv ℝ (Vn a) x).toLinearMap=0 ∧
          PlanarConvection.curlMap (fderiv ℝ (Vn a) x)=0) ∧
    IsOpen Sn ∧ ContDiffOn ℝ 1 (Function.uncurry Vn) Sn ∧
    ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) Sn ∧
    ∀a∈Ioo (0:ℝ) S,∀i x,x∈Metric.ball (b i a) (3*(r/d))→(a,x)∈Sn:=by
  dsimp only
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
  let b:=ClusterCorrectedTransport.centers ν
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let Fn:=velocity tin τ d F
  let U:=CanonicalPairCompanionMaterialC1.domain T (3*r) (μ n) P
  let Sn:={p:ℝ×Plane|p.1∈Ioo (0:ℝ) S}∩(point tin τ d) ⁻¹' U
  have hd:0<d:=Scales.d_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime (a:ℝ) (ha:a∈Icc (0:ℝ) S):time tin τ a∈Icc (0:ℝ) T:=by
    exact ⟨add_nonneg htin (mul_nonneg hτ.le ha.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left ha.2 hτ.le)).trans hEnd⟩
  have hTimeO (a:ℝ) (ha:a∈Ioo (0:ℝ) S):time tin τ a∈Ioo (0:ℝ) T:=by
    exact ⟨lt_of_le_of_lt htin (lt_add_of_pos_right tin (mul_pos hτ ha.1)),
      (add_lt_add_of_le_of_lt (le_refl tin) (mul_lt_mul_of_pos_left ha.2 hτ)).trans_le hEnd⟩
  have hMom (i:Fin 2):=SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN (e i)) (h1 n hnN (e i)) (hTop n hnN (e i))
      (hCS n hnN (e i)) (hμ n hnN (e i))
  have hCenter (a:ℝ) (ha:a∈Icc (0:ℝ) S) (i:Fin 2):d • b i a=centroid (μ n (e i)) (time tin τ a):=by
    have hCi:b i a=d⁻¹ • centroid (μ n (e i)) (time tin τ a):=((hMom i).2.2.1 a ha).2.2
    rw [hCi,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hFields (a:ℝ) (ha:a∈Icc (0:ℝ) S):Vn a=Fn a:=by
    funext y
    exact (CanonicalPairNormalizedExteriorC1.transported_exterior (τ:=τ) hd hΓ rfl tin ε P e hSigns hflow
      (μ n) (μ₀ n) (fun l _=>htr n hnN l) (fun l _=>h1 n hnN l) (fun l _=>hTop n hnN l)
      a (hTime a ha) y).2.2
  have hJG (a:ℝ) (ha:a∈Icc (0:ℝ) S) (x:Plane):spatialJacobian (Function.uncurry Vn) (a,x)=
      spatialJacobian (Function.uncurry Fn) (a,x):=by change fderiv ℝ (Vn a) x=fderiv ℝ (Fn a) x;rw [hFields a ha]
  have hHG (a:ℝ) (ha:a∈Icc (0:ℝ) S) (x:Plane):spatialHessian (Function.uncurry Vn) (a,x)=
      spatialHessian (Function.uncurry Fn) (a,x):=by change fderiv ℝ (fderiv ℝ (Vn a)) x=fderiv ℝ (fderiv ℝ (Fn a)) x;rw [hFields a ha]
  have hQual:=CanonicalPairExteriorRegularityC1.source_data hT hL hδ hδmax
    (by linarith only [hr]:0<3*r) hmargin hnN hRmax ε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
  have hMap:Continuous (point tin τ d):=by unfold point time;fun_prop
  have hOpen:IsOpen Sn:=(isOpen_Ioo.preimage continuous_fst).inter (hQual.2.1.preimage hMap)
  have hPull:=SourceNormalizationRegularityC1.contDiffOn_velocity_gradient hd tin τ hQual.2.2.1 hQual.2.2.2.1
  have hV1:ContDiffOn ℝ 1 (Function.uncurry Vn) Sn:=by
    intro p hp
    apply (((hPull.1.mono inter_subset_right).contDiffAt (hOpen.mem_nhds hp)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hOpen.mem_nhds hp] with z hz
    exact congrFun (hFields z.1 (Ioo_subset_Icc_self hz.1)) z.2
  have hG1:ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) Sn:=by
    intro p hp
    apply (((hPull.2.mono inter_subset_right).contDiffAt (hOpen.mem_nhds hp)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hOpen.mem_nhds hp] with z hz
    exact hJG z.1 (Ioo_subset_Icc_self hz.1) z.2
  have hRad:d*(3*(r/d))=3*r:=by rw [mul_left_comm,mul_div_cancel₀ _ hd.ne']
  have hClosedMap (i:Fin 2) (a:ℝ) (ha:a∈Icc (0:ℝ) S) (x:Plane)
      (hx:x∈Metric.closedBall (b i a) (3*(r/d))):
      d • x∈Metric.closedBall (centroid (μ n (e i)) (time tin τ a)) (3*r):=by
    rw [←hCenter a ha i,Metric.mem_closedBall,dist_smul₀,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) hd.le).trans_eq hRad
  have hBallMap (i:Fin 2) (a:ℝ) (ha:a∈Icc (0:ℝ) S) (x:Plane)
      (hx:x∈Metric.ball (b i a) (3*(r/d))):
      d • x∈Metric.ball (centroid (μ n (e i)) (time tin τ a)) (3*r):=by
    rw [←hCenter a ha i,Metric.mem_ball,dist_smul₀,Real.norm_of_nonneg hd.le]
    exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hx) hd).trans_eq hRad
  have hTotal:=(TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)).1
  have hOne:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _=>Ω)=Ω:=by
    funext a x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hOne] at hTotal
  have hPairC:=(TransportedClusterCanonicalRegularity.source_field_inputs hT.le
    (fun i:P=>Γ*ε i) (μ:=fun i:P=>μ n i) (μ₀:=fun i:P=>μ₀ n i) hflow
    (fun i=>htr n hnN i) (fun i=>h1 n hnN i) (fun i=>hTop n hnN i)).1
  have hPairEq:ClusterVarianceDynamics.clusterVorticity (fun i:P=>Γ*ε i) (fun i:P=>μ n i)=
      fun a y=>∑l∈P,(Γ*ε l)*μ n l a y:=by
    funext a y
    exact Finset.sum_coe_sort P (fun l=>(Γ*ε l)*μ n l a y)
  rw [hPairEq] at hPairC
  have hFC:ContinuousOn (Function.uncurry F) (Icc (0:ℝ) T×ˢuniv):=hTotal.sub hPairC
  have hFNC:ContinuousOn (Function.uncurry Fn) (Icc (0:ℝ) S×ˢuniv):=
    (hFC.comp hMap.continuousOn (fun p hp=>⟨hTime p.1 hp.1,mem_univ _⟩)).const_smul (τ/d)
  refine ⟨fun i=>⟨(hMom i).1,(hMom i).1.continuousOn.mono Icc_subset_uIcc⟩,
    hFNC.congr (fun p hp=>congrFun (hFields p.1 hp.1) p.2),?_,hOpen,hV1,hG1,?_⟩
  · intro i
    have hh:=hQual.2.2.2.2 (e i) (e i).property
    have hP:=SourceNormalizationRegularityC1.continuous_spatial_data hd tin τ hh.1 hh.2.1 hh.2.2.1
    have hDM:{p:ℝ×Plane|p.1∈Icc (0:ℝ) S ∧ p.2∈Metric.closedBall (b i p.1) (3*(r/d))}⊆
        (point tin τ d) ⁻¹' {p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧
          p.2∈Metric.closedBall (centroid (μ n (e i)) p.1) (3*r)}:=by
      intro p hp
      exact ⟨hTime p.1 hp.1,hClosedMap i p.1 hp.1 p.2 hp.2⟩
    refine ⟨(hP.1.mono hDM).congr (fun p hp=>congrFun (hFields p.1 hp.1) p.2),
      (hP.2.1.mono hDM).congr (fun p hp=>hJG p.1 hp.1 p.2),
      (hP.2.2.mono hDM).congr (fun p hp=>hHG p.1 hp.1 p.2),?_⟩
    intro a ha
    have hSp:=SourceNormalizationRegularityC1.spatially_smooth tin τ d a (hh.2.2.2 _ (hTime a ha)).1
    refine ⟨(hSp.mono (fun x hx=>hBallMap i a ha x hx)).congr (fun x _=>congrFun (hFields a ha) x),?_⟩
    intro x hx
    have hDC:=(hh.2.2.2 _ (hTime a ha)).2 (d • x) (hBallMap i a ha x hx)
    have hJ:fderiv ℝ (Vn a) x=τ • fderiv ℝ (F (time tin τ a)) (d • x):=
      (hJG a ha x).trans (spatialJacobian_velocity hd tin τ F (a,x))
    have hD0:PlanarDivCurl.divergenceMap (fderiv ℝ (F (time tin τ a)) (d • x))=0:=by
      rw [PlanarDivCurl.divergenceMap_apply]
      exact hDC.1
    constructor
    · rw [←PlanarDivCurl.divergenceMap_apply,hJ,map_smul,hD0,smul_zero]
    · rw [hJ,map_smul,hDC.2,smul_zero]
  · intro a ha i x hx
    exact ⟨ha,mem_iUnion.mpr ⟨e i,hTimeO a ha,hBallMap i a (Ioo_subset_Icc_self ha) x hx⟩⟩

end EulerLean.Patch.CanonicalPairLiteralRegularityC1
