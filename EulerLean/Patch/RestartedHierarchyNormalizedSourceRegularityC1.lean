import EulerLean.Patch.ReferenceHierarchyVelocityC1
import EulerLean.Patch.RestartedCanonicalTagData
import EulerLean.Patch.PhysicalHierarchyClosedSpatialContinuity
import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.SourceNormalizationRegularityC1
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Foundation.SpatialJetContinuity

/-!
# Actual source regularity on a genuine arbitrary-entry stage

Source PDF pp.23--24,30--32,35--36. Original inverse-MP transport derives
the current initial memberships and explicit compact indicator reps.
BOTH maps are genuinely restarted; actual total/tag transport, shifted
joint ASM and the current finite partition follow internally. ONLY
geometry and continuity of the original coarse reference on the actual
physical stage are used. No pre-entry geometry or reference derivative
is supplied. Actual closed spatial jets and original centroid-observer
transport give closed spatial data and interior V/G C1. The original
unshifted affine normalization identifies the actual hardcoded exterior
BEFORE continuity or C1 transfer. No temporal infinity, endpoint time jet,
budget, improved concentration or elapsed-age reset is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.RestartedHierarchyNormalizedSourceRegularityC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 MaterialStreamHessian
open scoped ENNReal Topology

theorem properties {T tin S q L δ r : ℝ} (hL : Real.log 8≤L)
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hr : 0<r) (htin : 0≤tin) (hS : 0≤S)
    {n N : ℕ} (hnN : n≤N) (hStageEnd : tin+Scales.tau q L n*S≤T)
    (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n) (ε : Fin 4→ℝ)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ→Plane) (hZ : ContinuousOn Z (Icc tin (tin+Scales.tau q L n*S)))
    (hcarrier : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ k≤N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hCenters : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n)) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let H:=τ*S
    let μs:=fun k j z=>μ k j (tin+z)
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
    let D:=fun s=>{y : Plane | d • y∈Metric.ball (Z (time tin τ s)+(Scales.R L n : Plane))
      (2*δ*Scales.R L n)}
    let Cn:={p : ℝ×Plane | p.1∈Icc (0 : ℝ) S ∧ p.2∈D p.1}
    let Un:=⋃ i : Fin 4, (point 0 τ d) ⁻¹'
      PhysicalMovingBallGradientC1.domain H (4*d*r) (centroid (μs n i))
    ContinuousOn (Function.uncurry Vn) (Icc (0 : ℝ) S ×ˢ univ) ∧
      (∀ s∈Icc (0 : ℝ) S, IsOpen (D s) ∧ ContDiffOn ℝ (⊤ : ℕ∞) (Vn s) (D s)) ∧
      ContinuousOn (spatialJacobian (Function.uncurry Vn)) Cn ∧
      ContinuousOn (spatialHessian (Function.uncurry Vn)) Cn ∧
      (∀ p∈Cn, LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry Vn) p).toLinearMap=0 ∧
        PlanarConvection.curlMap (spatialJacobian (Function.uncurry Vn) p)=0) ∧
      (∀ s∈Icc (0 : ℝ) S, ∀ i x, x∈Metric.ball (centers ν i s) (4*r) → x∈D s) ∧
      IsOpen Un ∧ ContDiffOn ℝ 1 (Function.uncurry Vn) Un ∧
      ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) Un ∧
      ∀ s∈Ioo (0 : ℝ) S, ∀ i x, x∈Metric.ball (centers ν i s) (3*r) → (s,x)∈Un := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let H:=τ*S
  let μs:=fun k j z=>μ k j (tin+z)
  let Ωs:=fun z=>Ω (tin+z)
  let K (k : ℕ):=Metric.closedBall (Z tin+(Scales.R L k : Plane)) (δ*Scales.R L k)
  let μs₀:=fun k j=>SourceInitialRearrangement.compactRepresentative (K k) (μ k j tin)
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  let Vp:=fun z=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μs k j z)
  let W:=velocity 0 τ d Vp
  let Zs:=fun z=>Z (tin+z)
  let D:=fun s=>{y : Plane | d • y∈Metric.ball (Z (time tin τ s)+(Scales.R L n : Plane))
    (2*δ*Scales.R L n)}
  let Cp:={p : ℝ×Plane | p.1∈Icc (0 : ℝ) H ∧ p.2∈Metric.ball
    (Zs p.1+(Scales.R L n : Plane)) (2*δ*Scales.R L n)}
  let Cn:={p : ℝ×Plane | p.1∈Icc (0 : ℝ) S ∧ p.2∈D p.1}
  let Ui:=fun i=>PhysicalMovingBallGradientC1.domain H (4*d*r) (centroid (μs n i))
  let Un:=⋃ i : Fin 4, (point 0 τ d) ⁻¹' Ui i
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hH : 0≤H:=mul_nonneg hτ.le hS
  have htStage : tin∈Icc tin (tin+H):=⟨le_refl _,le_add_of_nonneg_right hH⟩
  have htOriginal : tin∈Icc (0 : ℝ) T:=⟨htin,by linarith only [hStageEnd,hH]⟩
  have hStage (z : ℝ) (hz : z∈Icc (0 : ℝ) H) : tin+z∈Icc tin (tin+H):=by
    constructor <;> linarith only [hz.1,hz.2]
  have hProps (k : ℕ) (hk : k≤N) (j : Fin 4):=
    RestartedCanonicalTagData.properties htin hH hStageEnd hflow hΩtr hΩ1 hΩTop
      (htr k hk j) (h1 k hk j) (hTop k hk j) (hμ k hk j)
      (isCompact_closedBall (Z tin+(Scales.R L k : Plane)) (δ*Scales.R L k)) (hcarrier tin htStage k hk j)
  obtain ⟨hFlowS,hΩtrS,hΩ1S,hΩTopS,_,_,_,_,_,_⟩:=hProps n hnN 0
  have hData (k : ℕ) (hk : k≤N) (j : Fin 4):=
    (hProps k hk j).2.2.2.2
  have hCurrent:=TransportedHierarchyIdentification.density_ae_eq_at q L N ε hflow hΩtr
    μ μ₀ htr hInit tin htOriginal
  have hFamily : ∀ᵐ y ∂(volume : Measure Plane), ∀ k∈Finset.range (N+1), ∀ j : Fin 4,
      μ k j tin y=μs₀ k j y:=
    (eventually_all_finset (Finset.range (N+1))).mpr (fun k hk=>eventually_all.mpr
      (fun j=>(hData k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j).2.1.symm))
  have hInitS : Ω tin=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μs₀:=by
    filter_upwards [hCurrent,hFamily] with y hy hf
    apply hy.trans
    dsimp only [HierarchyVelocitySplitting.density]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j _hj
    rw [hf k hk j]
  have hZS : ContinuousOn Zs (Icc (0 : ℝ) H):=
    hZ.comp (continuous_const.add continuous_id).continuousOn hStage
  have hCarS (z : ℝ) (hz : z∈Icc (0 : ℝ) H):=hcarrier (tin+z) (hStage z hz)
  have hCenS (z : ℝ) (hz : z∈Icc (0 : ℝ) H):=hCenters (tin+z) (hStage z hz)
  have hTime (s : ℝ) (hs : s∈Icc (0 : ℝ) S) : time 0 τ s∈Icc (0 : ℝ) H:=by
    simp only [time,zero_add]
    exact ⟨mul_nonneg hτ.le hs.1,mul_le_mul_of_nonneg_left hs.2 hτ.le⟩
  have hTimeOpen (s : ℝ) (hs : s∈Ioo (0 : ℝ) S) : time 0 τ s∈Ioo (0 : ℝ) H:=by
    simp only [time,zero_add]
    exact ⟨mul_pos hτ hs.1,mul_lt_mul_of_pos_left hs.2 hτ⟩
  have hTimeStage (s : ℝ) (hs : s∈Icc (0 : ℝ) S) : time tin τ s∈Icc tin (tin+H):=by
    simpa only [time,zero_add] using hStage (time 0 τ s) (hTime s hs)
  have hOriginalTime (s : ℝ) (hs : s∈Icc (0 : ℝ) S) : time tin τ s∈Icc (0 : ℝ) T:=by
    have ht:=hTime s hs
    simp only [time,zero_add] at ht ⊢
    exact ⟨add_nonneg htin ht.1,by linarith only [ht.2,hStageEnd]⟩
  have hNuEq : SourceNormalizationExteriorC1.components 0 τ d (μs n)=ν:=by
    funext j s x
    simp only [ν,μs,SourceNormalizationExteriorC1.components,time,zero_add]
  have hUnEq : velocity 0 τ d (fun z=>canonicalVelocity (Ω (tin+z)))=un:=by
    funext s x
    simp only [un,velocity,time,zero_add]
  have hSlice (s : ℝ) (hs : s∈Icc (0 : ℝ) S) : Vn s=W s:=by
    have hh:=HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε
      hFlowS hΩtrS μs μs₀ (fun k hk j=>(hData k hk j).1) hInitS
      (fun k hk j=>(hData k hk j).2.2.1) (fun k hk j=>(hData k hk j).2.2.2.1) 0 s (hTime s hs)
    funext x
    have hhx:=(hh x).2.2.2.2
    rw [hNuEq,hUnEq] at hhx
    exact hhx
  have hJG (s : ℝ) (hs : s∈Icc (0 : ℝ) S) (x : Plane) :
      spatialJacobian (Function.uncurry Vn) (s,x)=spatialJacobian (Function.uncurry W) (s,x):=by
    change fderiv ℝ (Vn s) x=fderiv ℝ (W s) x
    rw [hSlice s hs]
  have hHG (s : ℝ) (hs : s∈Icc (0 : ℝ) S) (x : Plane) :
      spatialHessian (Function.uncurry Vn) (s,x)=spatialHessian (Function.uncurry W) (s,x):=by
    change fderiv ℝ (fderiv ℝ (Vn s)) x=fderiv ℝ (fderiv ℝ (W s)) x
    rw [hSlice s hs]
  have hClosed:=PhysicalHierarchyClosedSpatialContinuity.continuous_spatial_jets hH hL hδ hδmax
    q N n ε hZS hFlowS μs μs₀ (fun k hk j=>(hData k hk j).1)
    (fun k hk j=>(hData k hk j).2.2.1) (fun k hk j=>(hData k hk j).2.2.2.1) hCarS
  have hJets:=SpatialJetContinuity.continuousOn_field_gradient_hessian (f:=Function.uncurry Vp) hClosed.2
  have hNormClosed:=SourceNormalizationRegularityC1.continuous_spatial_data hd 0 τ hJets.1 hJets.2.1 hJets.2.2
  have hMapC (p : ℝ×Plane) (hp : p∈Cn) : point 0 τ d p∈Cp:=by
    refine ⟨hTime p.1 hp.1,?_⟩
    simpa only [D,Zs,time,point,zero_add,mem_ofPred_eq] using hp.2
  have hPointC : Continuous (point 0 τ d):=by unfold point time;fun_prop
  have hVC:=PhysicalHierarchyVelocityC1.continuousOn_velocity hH q L N n ε hFlowS μs μs₀
    (fun k hk j=>(hData k hk j).1) (fun k hk j=>(hData k hk j).2.2.1)
    (fun k hk j=>(hData k hk j).2.2.2.1)
  have hWGlobal : ContinuousOn (Function.uncurry W) (Icc (0 : ℝ) S ×ˢ univ):=
    (hVC.comp hPointC.continuousOn (fun p hp=>⟨hTime p.1 hp.1,mem_univ _⟩)).const_smul (τ/d)
  have hPhysical (i : Fin 4) : IsOpen (Ui i) ∧ ContDiffOn ℝ 1 (Function.uncurry Vp) (Ui i) ∧
      ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vp)) (Ui i):=by
    by_cases hHp : 0<H
    · have hh:=ReferenceHierarchyVelocityC1.velocity_gradient_c1 hHp hL hδ hδmax (by positivity : 0<4*d*r)
        q N n hnN i ε (by nlinarith only [hMargin]) hZS hFlowS hΩtrS hΩ1S hΩTopS μs μs₀
        (fun k hk j=>(hData k hk j).1) (fun k hk j=>(hData k hk j).2.2.1)
        (fun k hk j=>(hData k hk j).2.2.2.1) (fun k hk j=>(hData k hk j).2.2.2.2.1)
        (fun k hk j=>(hData k hk j).2.2.2.2.2) (fun z hz=>hCenS z hz i) hCarS
      exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2.1⟩
    · have hH0 : H=0:=le_antisymm (le_of_not_gt hHp) hH
      have hEmpty : Ui i=∅:=by simp [Ui,PhysicalMovingBallGradientC1.domain,hH0]
      rw [hEmpty]
      exact ⟨isOpen_empty,contDiffOn_empty,contDiffOn_empty⟩
  have hOpen : IsOpen Un:=isOpen_iUnion (fun i=>(hPhysical i).1.preimage hPointC)
  have hPreTime (p : ℝ×Plane) (hp : p∈Un) : p.1∈Ioo (0 : ℝ) S:=by
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    have ht : τ*p.1∈Ioo (0 : ℝ) H:=by
      simpa only [Ui,PhysicalMovingBallGradientC1.domain,point,time,zero_add] using hi.1
    exact ⟨(mul_pos_iff_of_pos_left hτ).mp ht.1,lt_of_mul_lt_mul_left ht.2 hτ.le⟩
  have hNorm1 (i : Fin 4):=SourceNormalizationRegularityC1.contDiffOn_velocity_gradient hd 0 τ
    (hPhysical i).2.1 (hPhysical i).2.2
  have hW1 : ContDiffOn ℝ 1 (Function.uncurry W) Un:=by
    intro p hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    exact ((hNorm1 i).1.contDiffAt (((hPhysical i).1.preimage hPointC).mem_nhds hi)).contDiffWithinAt
  have hWG1 : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry W)) Un:=by
    intro p hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp hp
    exact ((hNorm1 i).2.contDiffAt (((hPhysical i).1.preimage hPointC).mem_nhds hi)).contDiffWithinAt
  have hV1 : ContDiffOn ℝ 1 (Function.uncurry Vn) Un:=by
    intro p hp
    apply ((hW1.contDiffAt (hOpen.mem_nhds hp)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hOpen.mem_nhds hp] with z hz
    exact congrFun (hSlice z.1 (Ioo_subset_Icc_self (hPreTime z hz))) z.2
  have hG1 : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) Un:=by
    intro p hp
    apply ((hWG1.contDiffAt (hOpen.mem_nhds hp)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hOpen.mem_nhds hp] with z hz
    exact hJG z.1 (Ioo_subset_Icc_self (hPreTime z hz)) z.2
  have hReceive (s : ℝ) (hs : s∈Icc (0 : ℝ) S) (i : Fin 4) (x : Plane)
      (hx : x∈Metric.ball (centers ν i s) (4*r)) : x∈D s:=by
    have ht:=hOriginalTime s hs
    have hm:=HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow
      μ μ₀ htr hTop tin s ht (Z (time tin τ s)) δ
      (hcarrier _ (hTimeStage s hs) n hnN)
    have hcent : centers ν i s=d⁻¹ • centers (μ n) i (time tin τ s):=(hm i).2.2
    exact NormalizedSourceReceiverGeometry.normalized_receiver_mem n (Z (time tin τ s))
      (centers (μ n) i (time tin τ s)) x hMargin
      (hCenters _ (hTimeStage s hs) i)
      (by rw [←hcent];exact Metric.ball_subset_closedBall hx)
  refine ⟨hWGlobal.congr (fun p hp=>congrFun (hSlice p.1 hp.1) p.2),?_,?_,?_,?_,hReceive,
    hOpen,hV1,hG1,?_⟩
  · intro s hs
    have hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Vp (time 0 τ s))
        (Metric.ball (Z (time tin τ s)+(Scales.R L n : Plane)) (2*δ*Scales.R L n)):=by
      simpa only [Vp,Zs,time,zero_add] using hClosed.1 _ (hTime s hs)
    exact ⟨Metric.isOpen_ball.preimage (by fun_prop),
      (SourceNormalizationRegularityC1.spatially_smooth 0 τ d s hSmooth).congr
        (fun x _=>congrFun (hSlice s hs) x)⟩
  · exact (hNormClosed.2.1.mono hMapC).congr (fun p hp=>hJG p.1 hp.1 p.2)
  · exact (hNormClosed.2.2.mono hMapC).congr (fun p hp=>hHG p.1 hp.1 p.2)
  · intro p hp
    have ht:=hTime p.1 hp.1
    have hNow (k : ℕ) (hk : k≤N) (j : Fin 4) : Integrable (μs k j (time 0 τ p.1)) volume:=
      memLp_one_iff_integrable.mp (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlowS
        (hData k hk j).1 (hData k hk j).2.2.1 _ ht).1
    have hx : d • p.2∈Metric.ball (Zs (time 0 τ p.1)+(Scales.R L n : Plane)) (2*δ*Scales.R L n):=by
      simpa only [D,Zs,time,zero_add,mem_ofPred_eq] using hp.2
    have hDC:=(HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) hL hδ hδmax ε
      (fun k j=>μs k j (time 0 τ p.1)) (Zs (time 0 τ p.1)) hNow (hCarS _ ht)).2 (d • p.2) hx
    have hJ : spatialJacobian (Function.uncurry Vn) p=τ • fderiv ℝ (Vp (time 0 τ p.1)) (d • p.2):=
      (hJG p.1 hp.1 p.2).trans (spatialJacobian_velocity hd 0 τ Vp p)
    constructor
    · rw [←PlanarDivCurl.divergenceMap_apply,hJ,map_smul,hDC.1,smul_zero]
    · rw [hJ,map_smul,hDC.2,smul_zero]
  · intro s hs i x hx
    apply mem_iUnion.mpr
    refine ⟨i,hTimeOpen s hs,?_⟩
    have ht:=hOriginalTime s (Ioo_subset_Icc_self hs)
    have hm:=HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow
      μ μ₀ htr hTop tin s ht (Z (time tin τ s)) δ
      (hcarrier _ (hTimeStage s (Ioo_subset_Icc_self hs)) n hnN)
    have hcent : d • centers ν i s=centroid (μs n i) (time 0 τ s):=by
      rw [(hm i).2.2]
      change d • (d⁻¹ • centers (μ n) i (time tin τ s))=centroid (μs n i) (time 0 τ s)
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
      simp only [μs,time,zero_add]
      rfl
    change dist (d • x) (centroid (μs n i) (time 0 τ s))<4*d*r
    rw [←hcent,dist_smul₀,Real.norm_of_nonneg hd.le]
    have hh:=mul_lt_mul_of_pos_left (Metric.mem_ball.mp hx) hd
    nlinarith only [hh,mul_pos hd hr]

end EulerLean.Patch.RestartedHierarchyNormalizedSourceRegularityC1
