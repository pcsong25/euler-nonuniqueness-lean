import EulerLean.Patch.CanonicalPairExteriorSpatialNormsC1
import EulerLean.Patch.NeutralPairNormalizationNormsC1
import EulerLean.Patch.SourceNormalizationRegularityC1
import EulerLean.Patch.SourceExteriorMaterialNormC1
import EulerLean.Patch.SourceNormReindex
import EulerLean.Patch.TransportedClusterCanonicalRegularity

/-!
# Actual normalized pair coefficients from original regularity

PDF23--25. Actual original transport/partition and honest original-slab
qualitative geometry derive coefficient regularity before outgoing caps.
The positive WHOLE-original-slab pair gap is an explicit baseline, never
an extrapolation of outgoing D. A/H are closed C0; actual B is interior
C0 and closed ASM by null endpoints. No B endpoint jet/finiteness, B L1,
coefficient cap, budget, concentration or time infinity is inferred.
The fixed actual epsilon composed with e is retained without a sign change.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairNormalizedNormRegularityC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal Topology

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
    (e:Fin 2≃P) (hell₀:0<ell₀)
    (hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖)
    (tin S:ℝ) (htin:0≤tin) (_hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤T) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let b:=fun i:Fin 2=>centroid (μ n (e i))
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
    let bn:=centers tin τ d b
    let Fn:=velocity tin τ d F
    let w:=fun i:Fin 2=>ε (e i)
    let A:=NeutralPairSourceNorms.spatialNorm (r/d) bn Fn
    let B:=SourceExteriorNormIdentification.materialNorm (2*(r/d)) w bn Fn
    let H:=NeutralPairSourceNorms.hessianNorm (r/d) bn Fn
    ContinuousOn A (Icc (0:ℝ) S) ∧ ContinuousOn H (Icc (0:ℝ) S) ∧
    ContinuousOn B (Ioo (0:ℝ) S) ∧
    AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable (fun s=>H s^2) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀s:ℝ,0≤A s ∧ 0≤B s ∧ 0≤H s) ∧
    (∀s∈Icc (0:ℝ) S,
      eLpNorm (fderiv ℝ (Fn s)) ⊤ ((volume:Measure Plane).restrict
        (SourceExteriorNormIdentification.neighborhood (2*(r/d)) bn s))<⊤ ∧
      eLpNorm (fderiv ℝ (fderiv ℝ (Fn s))) ⊤ ((volume:Measure Plane).restrict
        (SourceExteriorNormIdentification.neighborhood (2*(r/d)) bn s))<⊤) ∧
    ∀s∈Ioo (0:ℝ) S,SourceNormReindex.materialRaw (2*(r/d)) w bn Fn s<⊤:=by
  dsimp only
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let b:=fun i:Fin 2=>centroid (μ n (e i))
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let bn:=centers tin τ d b
  let Fn:=velocity tin τ d F
  let w:=fun i:Fin 2=>ε (e i)
  let A:=NeutralPairSourceNorms.spatialNorm (r/d) bn Fn
  let B:=SourceExteriorNormIdentification.materialNorm (2*(r/d)) w bn Fn
  let H:=NeutralPairSourceNorms.hessianNorm (r/d) bn Fn
  let U:=CanonicalPairCompanionMaterialC1.domain T (3*r) (μ n) P
  have hd:0<d:=Scales.d_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hrn:0<r/d:=div_pos hr hd
  have hTimeC:Continuous (time tin τ):=by unfold time;fun_prop
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S):time tin τ s∈Icc (0:ℝ) T:=by
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hTimeO (s:ℝ) (hs:s∈Ioo (0:ℝ) S):time tin τ s∈Ioo (0:ℝ) T:=by
    exact ⟨lt_of_le_of_lt htin (lt_add_of_pos_right tin (mul_pos hτ hs.1)),
      ((add_lt_add_of_le_of_lt (le_refl tin) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd)⟩
  have hRad:d*(r/d)=r:=mul_div_cancel₀ r hd.ne'
  have hRad2:d*(2*(r/d))=2*r:=by rw [mul_left_comm,mul_div_cancel₀ _ hd.ne']
  have hQual:=CanonicalPairExteriorRegularityC1.source_data hT hL hδ hδmax
    (by linarith only [hr]:0<3*r) hmargin hnN hRmax ε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
  have hSpatial:=CanonicalPairExteriorSpatialNormsC1.source_data hT hL hδ hδmax hr hmargin hnN hRmax
    ε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep e hell₀ hPair
  have hb (i:Fin 2):ContinuousOn (bn i) (Icc (0:ℝ) S):=
    ((hSpatial.1 i).comp hTimeC.continuousOn hTime).const_smul d⁻¹
  have hSepPair (s:ℝ) (hs:s∈Icc (0:ℝ) S):ell₀/d≤‖bn 0 s-bn 1 s‖:=by
    change ell₀/d≤‖d⁻¹ • b 0 (time tin τ s)-d⁻¹ • b 1 (time tin τ s)‖
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left (hPair _ (hTime s hs)) (inv_pos.mpr hd).le
  let W:=fun a:ℝ=>⋃j:P,Metric.ball (centroid (μ n j) a) (3*r)
  have hSlice (a:ℝ) (ha:a∈Icc (0:ℝ) T):ContDiffOn ℝ (⊤:ℕ∞) (F a) (W a):=
    ContDiffOn.iUnion_of_isOpen
      (fun j:P=>((hQual.2.2.2.2 j j.property).2.2.2 a ha).1)
      (fun _=>Metric.isOpen_ball)
  have hClock (a:ℝ) (ha:a∈Icc (0:ℝ) S):=
    NeutralPairNormalizationNormsC1.spatial_norms (Γ:=Γ) (τ:=τ) hd hΓ rfl hrn tin a b F
      (isOpen_iUnion (fun j:P=>Metric.isOpen_ball (x:=centroid (μ n j) (time tin τ a)) (ε:=3*r)))
      (hSlice _ (hTime a ha)) (fun i x hx=>by
        apply mem_iUnion.mpr
        refine ⟨e i,Metric.mem_ball.mpr ?_⟩
        have hh:dist x (b i (time tin τ a))≤2*r:=by
          simpa only [hRad] using Metric.mem_closedBall.mp hx
        exact hh.trans_lt (by linarith only [hr]))
  simp only [hRad] at hClock
  have hAC:ContinuousOn A (Icc (0:ℝ) S):=
    (((hSpatial.2.2.1).comp hTimeC.continuousOn hTime).const_mul τ).congr
      (fun a ha=>(hClock a ha).2.2.2.2.1)
  have hHC:ContinuousOn H (Icc (0:ℝ) S):=
    (((hSpatial.2.2.2.1).comp hTimeC.continuousOn hTime).const_mul (τ*d)).congr
      (fun a ha=>(hClock a ha).2.2.2.2.2)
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
  have hMap:Continuous (point tin τ d):=by unfold point time;fun_prop
  have hFNC:ContinuousOn (Function.uncurry Fn) (Icc (0:ℝ) S×ˢuniv):=
    (hFC.comp hMap.continuousOn (fun p hp=>⟨hTime p.1 hp.1,mem_univ _⟩)).const_smul (τ/d)
  have hPull:=SourceNormalizationRegularityC1.contDiffOn_velocity_gradient hd tin τ
    hQual.2.2.1 hQual.2.2.2.1
  have hOpen:IsOpen ((point tin τ d) ⁻¹' U):=hQual.2.1.preimage hMap
  have hTube (a:ℝ) (ha:a∈Ioo (0:ℝ) S) (j:Fin 2) (x:Plane)
      (hx:x∈Metric.closedBall (bn j a) (2*(r/d))):
      (a,x)∈(point tin τ d) ⁻¹' U:=by
    change (time tin τ a,d • x)∈U
    have hCenter:d • bn j a=b j (time tin τ a):=by
      dsimp only [bn,centers]
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    have hDist:dist (d • x) (b j (time tin τ a))≤2*r:=by
      rw [←hCenter,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
      have hh:‖x-bn j a‖≤2*(r/d):=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
      exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq hRad2
    exact mem_iUnion.mpr ⟨e j,hTimeO a ha,Metric.mem_ball.mpr
      (hDist.trans_lt (by linarith only [hr]))⟩
  have hBprops:=SourceExteriorMaterialNormC1.properties (mul_pos (by norm_num:(0:ℝ)<2) hrn)
    (div_pos hell₀ hd) w hb (NeutralPairSourceNorms.pair_separation hSepPair) hFNC
    (fun a ha _=>⟨ha,mem_univ _⟩) hOpen hPull.2 hTube
  refine ⟨hAC,hHC,hBprops.1,hAC.aestronglyMeasurable measurableSet_Icc,hBprops.2.1,
    hHC.aestronglyMeasurable measurableSet_Icc,hAC.integrableOn_compact isCompact_Icc,
    hHC.integrableOn_compact isCompact_Icc,(hHC.pow 2).integrableOn_compact isCompact_Icc,?_,?_,?_⟩
  · intro a
    have hh:=SourceExteriorNormIdentification.norms_nonneg (2*(r/d)) w bn Fn a
    exact ⟨hh.1.trans (le_max_left _ _),hh.2.1,hh.2.2⟩
  · intro a ha
    exact ⟨(hClock a ha).2.2.1,(hClock a ha).2.2.2.1⟩
  · intro a ha
    exact (hBprops.2.2 a ha).1

end EulerLean.Patch.CanonicalPairNormalizedNormRegularityC1
