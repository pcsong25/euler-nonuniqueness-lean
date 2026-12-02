import EulerLean.Patch.RestartedHierarchyNormalizedSourceRegularityC1
import EulerLean.Patch.ReferenceHierarchyMaterialBoundC1
import EulerLean.Patch.HierarchyNormalizedSourceHessianAt
import EulerLean.Patch.HierarchyNormalizedSourceConvexGradient
import EulerLean.Patch.SourceExteriorMaterialNormC1
import EulerLean.Patch.SourceExteriorSpatialNormC0
import EulerLean.Patch.SourceNormalizedNormCostC1
import EulerLean.Patch.SourceNormalizedCentroidC1

/-!
# Actual full norm cost using only the current source stage

Source PDF pp.23--24,30--32,35--36. The SAME original canonical flow and
initial finite data are genuinely restarted at the actual entry time.
Geometry and a continuous coarse reference are needed ONLY on that stage.
The observed configuration is removed in its entirety. The frozen point
index and receiving-ball index remain independent in the material norm.

Actual current memberships/probability and original material rows precede
the actual material Jacobian bound. Actual closed spatial continuity and
interior material continuity give raw finite norms and genuine L1 before
prefix comparison. Original tau and age are retained, and no endpoint
material jet or spacetime infinity is supplied. The pointwise norm sum
is at most K*h^2, hence a stage of length S costs at most K*S*h^2.
No pre-entry geometry, desired norm/budget, new disk or crossing is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyStageSourceNormCostC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 MaterialStreamHessian
open scoped ENNReal Topology

theorem cost_bound {T tin S q L δ r c : ℝ} (hT : 0<T) (hq : 3≤q)
    (hL : Real.log 8≤L) (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0<δ) (hδmax : δ≤1/64) (hr : 0<r) (hc : 0<c) (hc1 : c≤1)
    (htin : 0≤tin) (hS : 0≤S) {n N : ℕ} (hnN : n≤N)
    (hEnd : tin+Scales.tau q L n*S≤T)
    (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n)
    (ε : Fin 4→ℝ) (hε : ∀ j, |ε j|=1)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane), 0≤μ₀ k j x)
    (hmass : ∀ k≤N, ∀ j, (∫ x:Plane,μ₀ k j x)=1)
    (hCS : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (Z : ℝ→Plane) (hZ : ContinuousOn Z (Icc tin (tin+Scales.tau q L n*S)))
    (hcarrier : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume:Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n))
    (hPoint : ∀ t∈Icc tin (tin+Scales.tau q L n*S), ∀ i j, j≠i →
      c*Scales.d q L n≤‖centers (μ n) i t-centers (μ n) j t‖)
    (hSame : ∀ t∈Ioo tin (tin+Scales.tau q L n*S), ∀ k∈(Finset.range (N+1)).erase n, ∀ l:Fin 4,
      ∀ᵐ x ∂(volume:Measure Plane), μ k l t x≠0 →
        ∀ j∈Finset.univ.erase l, ∀ᵐ y ∂(volume:Measure Plane),
          μ k j t y≠0 → c*Scales.d q L k≤‖x-y‖) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let Vn:=ClusterVarianceDynamics.exteriorField ε ν (velocity tin τ d (fun t=>canonicalVelocity (Ω t)))
    let A:=SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn
    let B:=SourceExteriorNormIdentification.materialNorm (2*r) ε (centers ν) Vn
    let H:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
    ContinuousOn A (Icc (0:ℝ) S) ∧ ContinuousOn H (Icc (0:ℝ) S) ∧
      ContinuousOn B (Ioo (0:ℝ) S) ∧
      Integrable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable B ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      Integrable (fun s=>H s^2) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
      (∀ s∈Icc (0:ℝ) S, A s≤64*τ*Scales.h L^Scales.beta q ∧ H s≤256*(Scales.h L)^3) ∧
      (∀ s∈Ioo (0:ℝ) S, B s≤τ^2*((131072/c)*Scales.h L^(2*Scales.beta q-1))) ∧
      ∀ σ∈Icc (0:ℝ) S,
        IntervalIntegrable (SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn) volume 0 σ ∧
        (∫ s in 0..σ,SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn s)≤
          (65856+131072/c)*σ*(Scales.h L)^2 := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Hstage:=τ*S
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν (velocity tin τ d (fun t=>canonicalVelocity (Ω t)))
  let A:=SourceExteriorNormIdentification.spatialNorm (2*r) (centers ν) Vn
  let B:=SourceExteriorNormIdentification.materialNorm (2*r) ε (centers ν) Vn
  let H:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn
  let M:=τ^2*((131072/c)*Scales.h L^(2*Scales.beta q-1))
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hHstage : 0≤Hstage:=mul_nonneg hτ.le hS
  have hM : 0≤M:=mul_nonneg (sq_nonneg τ)
    (mul_nonneg (div_nonneg (by norm_num) hc.le) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
  have ht0 : tin∈Icc (0:ℝ) T:=⟨htin,by linarith only [hEnd,hHstage]⟩
  have hStage (z:ℝ) (hz:z∈Icc (0:ℝ) Hstage) : tin+z∈Icc tin (tin+Hstage):=by
    constructor <;> linarith only [hz.1,hz.2]
  have hTimeStage (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time tin τ s∈Icc tin (tin+Hstage):=by
    dsimp only [time];constructor <;> nlinarith only [hs.1,hs.2,hτ]
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time tin τ s∈Icc (0:ℝ) T:=
    ⟨htin.trans (hTimeStage s hs).1,(hTimeStage s hs).2.trans hEnd⟩
  have hCent (j:Fin 4):=SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hCS n hnN j) (hμ n hnN j)
  have hb (j:Fin 4) : ContinuousOn (centers ν j) (Icc (0:ℝ) S):=
    (hCent j).1.continuousOn.mono Icc_subset_uIcc
  have hCenterEq (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) :
      centers ν j s=d⁻¹ • centers (μ n) j (time tin τ s):=(hCent j).2.2.1 s hs |>.2.2
  have hSep (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i j:Fin 4) (hji:j≠i) : c≤‖centers ν i s-centers ν j s‖:=by
    rw [hCenterEq s hs i,hCenterEq s hs j,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    have hh:=mul_le_mul_of_nonneg_left (hPoint _ (hTimeStage s hs) i j hji) (inv_pos.mpr hd).le
    have he : d⁻¹*(c*d)=c:=by rw [mul_left_comm,inv_mul_cancel₀ hd.ne',mul_one]
    rwa [he] at hh
  obtain ⟨hVC,hSlice,hGC,hHC,_hDiv,hReceive,hOpen,_hV1,hG1,hInterior⟩:=
    RestartedHierarchyNormalizedSourceRegularityC1.properties hL hδ.le hδmax hr htin hS hnN hEnd hMargin ε
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hμ Z hZ hcarrier hCenters
  have hReceiveClosed (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν j s) (2*r)):=
    hReceive s hs j x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr])))
  have hInteriorClosed (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (j:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν j s) (2*r)):=
    hInterior s hs j x (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr])))
  have hSpatial:=SourceExteriorSpatialNormC0.properties (by positivity : 0<2*r) hb
    (fun s hs=>(hSlice s hs).1) (fun s hs=>(hSlice s hs).2) hGC hHC hReceiveClosed
  have hSpatialI:=SourceExteriorSpatialNormC0.integrable (by positivity : 0<2*r) hb
    (fun s hs=>(hSlice s hs).1) (fun s hs=>(hSlice s hs).2) hGC hHC hReceiveClosed
  have hBprops:=SourceExteriorMaterialNormC1.properties (by positivity : 0<2*r) hc ε hb hSep hVC
    (fun s hs _=>⟨hs,mem_univ _⟩) hOpen hG1 hInteriorClosed
  have hSpatialCaps (s:ℝ) (hs:s∈Icc (0:ℝ) S) : A s≤64*τ*Scales.h L^Scales.beta q ∧ H s≤256*(Scales.h L)^3:=by
    have hGrad:=HierarchyNormalizedSourceConvexGradient.gradient_bound hq hL hScale hδ hδmax hnN ε hε
      hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s (hTime s hs) (Z (time tin τ s))
      (hcarrier _ (hTimeStage s hs)) (hCenters _ (hTimeStage s hs))
    have hHess:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hnN hMargin ε hε
      hflow hΩtr μ μ₀ htr hInit h1 hTop hpos hmass tin s (hTime s hs) (Z (time tin τ s))
      (hcarrier _ (hTimeStage s hs)) (hCenters _ (hTimeStage s hs))
    have hRaw:=eLpNormEssSup_le_of_ae_bound
      (f:=fun x=>spatialJacobian (Function.uncurry Vn) (s,x))
      ((ae_restrict_mem (μ := (volume:Measure Plane)) (isOpen_iUnion (fun j:Fin 4=>Metric.isOpen_ball (x:=centers ν j s) (ε:=2*r))).measurableSet).mono
        (fun x hx=>by
          obtain ⟨j,hj⟩:=mem_iUnion.mp hx
          exact (hGrad.2.2.2.2.1 x (hReceiveClosed s hs j x (Metric.ball_subset_closedBall hj))).2))
    rw [←eLpNorm_exponent_top] at hRaw
    exact ⟨ENNReal.toReal_le_of_le_ofReal hGrad.1 hRaw,hHess.2.2.2⟩
  let μs:=fun k j z=>μ k j (tin+z)
  let Vp:=fun z=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μs k j z)
  let W:=velocity 0 τ d Vp
  let bs:=centers (μs n)
  let bn:=SourceNormalizationJetsC1.centers 0 τ d bs
  let K (k:ℕ):=Metric.closedBall (Z tin+(Scales.R L k:Plane)) (δ*Scales.R L k)
  let μs₀:=fun k j=>SourceInitialRearrangement.compactRepresentative (K k) (μ k j tin)
  have htStage : tin∈Icc tin (tin+Hstage):=⟨le_refl _,le_add_of_nonneg_right hHstage⟩
  have hProps (k:ℕ) (hk:k≤N) (j:Fin 4):=
    RestartedCanonicalTagData.properties htin hHstage hEnd hflow hΩtr hΩ1 hΩTop
      (htr k hk j) (h1 k hk j) (hTop k hk j) (hμ k hk j)
      (isCompact_closedBall (Z tin+(Scales.R L k:Plane)) (δ*Scales.R L k)) (hcarrier tin htStage k hk j)
  obtain ⟨hFlowS,hΩtrS,hΩ1S,hΩTopS,_,_,_,_,_,_⟩:=hProps n hnN 0
  have hData (k:ℕ) (hk:k≤N) (j:Fin 4):=(hProps k hk j).2.2.2.2
  have hProb (k:ℕ) (hk:k≤N) (j:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at tin ht0)
      (htr k hk j tin ht0) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
  have hPosS (k:ℕ) (hk:k≤N) (j:Fin 4) : ∀ᵐ x ∂(volume:Measure Plane),0≤μs₀ k j x:=by
    filter_upwards [(hData k hk j).2.1,(hProb k hk j).2.1] with x he hp
    change μs₀ k j x=μ k j tin x at he
    rw [he];exact hp
  have hMassS (k:ℕ) (hk:k≤N) (j:Fin 4) : (∫ x:Plane,μs₀ k j x)=1:=
    (integral_congr_ae (hData k hk j).2.1).trans ((hProb k hk j).2.2.trans (hmass k hk j))
  have hCurrent:=TransportedHierarchyIdentification.density_ae_eq_at q L N ε hflow hΩtr μ μ₀ htr hInit tin ht0
  have hFamily : ∀ᵐ x ∂(volume:Measure Plane), ∀ k∈Finset.range (N+1), ∀ j:Fin 4,
      μ k j tin x=μs₀ k j x:=
    (eventually_all_finset (Finset.range (N+1))).mpr (fun k hk=>eventually_all.mpr
      (fun j=>(hData k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) j).2.1.symm))
  have hInitS : Ω tin=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μs₀:=by
    filter_upwards [hCurrent,hFamily] with x hx hf
    apply hx.trans
    dsimp only [HierarchyVelocitySplitting.density]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j _hj
    rw [hf k hk j]
  have hZS : ContinuousOn (fun z=>Z (tin+z)) (Icc (0:ℝ) Hstage):=
    hZ.comp (continuous_const.add continuous_id).continuousOn hStage
  have hCarS (z:ℝ) (hz:z∈Icc (0:ℝ) Hstage):=hcarrier (tin+z) (hStage z hz)
  have hCenS (z:ℝ) (hz:z∈Icc (0:ℝ) Hstage):=hCenters (tin+z) (hStage z hz)
  have hCenterN (s:ℝ) (hs:s∈Icc (0:ℝ) S) (j:Fin 4) : centers ν j s=bn j s:=by
    rw [hCenterEq s hs j]
    change d⁻¹ • centers (μ n) j (time tin τ s)=d⁻¹ • centers (μ n) j (tin+time 0 τ s)
    simp only [time,zero_add]
  have hSliceEq (s:ℝ) (hs:s∈Icc (0:ℝ) S) : Vn s=W s:=by
    funext x
    have hh:=(HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε hflow hΩtr
      μ μ₀ htr hInit h1 hTop tin s (hTime s hs) x).2.2.2.2
    simpa only [Vn,W,Vp,μs,velocity,time,zero_add] using hh
  have hMaterialPoint (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i j:Fin 4) (x:Plane)
      (hx:x∈Metric.closedBall (centers ν j s) (2*r)) :
      ‖materialJacobian (Function.uncurry Vn)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i) (s,x)‖≤M:=by
    have hHp : 0<Hstage:=mul_pos hτ (hs.1.trans hs.2)
    have hrPhys : 0<4*d*r:=by positivity
    have hrMax : 4*d*r≤δ*Scales.R L n:=by nlinarith only [hMargin]
    have hQual (j:Fin 4):=ReferenceHierarchyVelocityC1.velocity_gradient_c1 hHp hL hδ.le hδmax hrPhys
      q N n hnN j ε hrMax hZS hFlowS hΩtrS hΩ1S hΩTopS μs μs₀
      (fun k hk j=>(hData k hk j).1) (fun k hk j=>(hData k hk j).2.2.1)
      (fun k hk j=>(hData k hk j).2.2.2.1) (fun k hk j=>(hData k hk j).2.2.2.2.1)
      (fun k hk j=>(hData k hk j).2.2.2.2.2) (fun z hz=>hCenS z hz j) hCarS
    have hMat:=ReferenceHierarchyMaterialBoundC1.material_bound hHp hq hL hScale hδ.le hδmax hc hc1 hrPhys
      hnN hrMax ε hε hZS hFlowS hΩtrS hΩ1S hΩTopS μs μs₀
      (fun k hk j=>(hData k hk j).1) hInitS (fun k hk j=>(hData k hk j).2.2.1)
      (fun k hk j=>(hData k hk j).2.2.2.1) hPosS hMassS
      (fun k hk j=>(hData k hk j).2.2.2.2.1) (fun k hk j=>(hData k hk j).2.2.2.2.2)
      hCarS hCenS (fun z hz=>hPoint (tin+z) (hStage z (Ioo_subset_Icc_self hz)))
      (fun z hz=>hSame (tin+z) (by constructor <;> linarith only [hz.1,hz.2]))
    have hInside : (time 0 τ s,d • x)∈PhysicalMovingBallGradientC1.domain Hstage (4*d*r) (centroid (μs n j)):=by
      refine ⟨?_,?_⟩
      · simp only [time,zero_add];exact ⟨mul_pos hτ hs.1,mul_lt_mul_of_pos_left hs.2 hτ⟩
      · have he : d • centers ν j s=centroid (μs n j) (time 0 τ s):=by
          rw [hCenterN s (Ioo_subset_Icc_self hs) j]
          simp only [bn,SourceNormalizationJetsC1.centers,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
          rfl
        change dist (d • x) (centroid (μs n j) (time 0 τ s))<4*d*r
        rw [←he,dist_smul₀,Real.norm_of_nonneg hd.le]
        have hh:=mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) hd.le
        nlinarith only [hh,mul_pos hd hr]
    have hScaling:=materialJacobian_source_of_contDiffOn hd (Scales.Gamma_pos q L n) rfl 0 ε bs Vp (s,x) i
      (hQual j).2.1 (hQual j).2.2.2.1 hInside
    have hGerm : spatialJacobian (Function.uncurry Vn)=ᶠ[𝓝 (s,x)] spatialJacobian (Function.uncurry W):=by
      filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds (show (s,x)∈Ioo (0:ℝ) S ×ˢ univ from ⟨hs,mem_univ _⟩)] with p hp
      change fderiv ℝ (Vn p.1) p.2=fderiv ℝ (W p.1) p.2
      rw [hSliceEq p.1 (Ioo_subset_Icc_self hp.1)]
    have hPointEq : PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i=
        PrescribedExteriorTransport.sourcePointVelocity ε bn W s i:=by
      simp only [PrescribedExteriorTransport.sourcePointVelocity]
      simp_rw [hCenterN s (Ioo_subset_Icc_self hs)]
      rw [hSliceEq s (Ioo_subset_Icc_self hs)]
    have hEq : materialJacobian (Function.uncurry Vn)
        (PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i) (s,x)=
        materialJacobian (Function.uncurry W) (PrescribedExteriorTransport.sourcePointVelocity ε bn W s i) (s,x):=by
      unfold materialJacobian
      rw [hGerm.fderiv_eq,hPointEq]
    have hScaling' : materialJacobian (Function.uncurry W)
        (PrescribedExteriorTransport.sourcePointVelocity ε bn W s i) (s,x)=
        τ^2 • materialJacobian (Function.uncurry Vp)
          (PrescribedExteriorTransport.sourcePointVelocity (fun j=>Scales.Gamma q L n*ε j) bs Vp (time 0 τ s) i)
          (point 0 τ d (s,x)):=hScaling
    rw [hEq,hScaling',norm_smul,Real.norm_of_nonneg (sq_nonneg τ)]
    exact mul_le_mul_of_nonneg_left ((hMat (time 0 τ s) hInside.1 i j (d • x) hInside.2).2) (sq_nonneg τ)
  have hBI:=SourceExteriorMaterialNormC1.integrable (by positivity : 0<2*r) hc ε hb hSep hVC
    (fun s hs _=>⟨hs,mem_univ _⟩) hOpen hG1 hInteriorClosed (integrable_const M)
    ((ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hMaterialPoint s hs))
  have hBcap (s:ℝ) (hs:s∈Ioo (0:ℝ) S) : B s≤M:=by
    have hNorm : B s=SourceExteriorSourceNorms.materialNorm (2*r) ε (centers ν) Vn s:=
      (hBprops.2.2 s hs).2.2.1
    rw [hNorm]
    apply SourceExteriorSourceNorms.coefficient_le hM
    intro ij z hz
    apply hMaterialPoint s hs ij.1 ij.2 (centers ν ij.2 s+z)
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have hh0:=Scales.h_pos L
  have hh1 : Scales.h L≤1:=(Scales.exp_neg_L_le_one_eighth hL).trans (by norm_num)
  have hAG : τ*Scales.h L^Scales.beta q≤(Scales.h L)^2:=by
    rw [Scales.ExteriorClockCosts.gradient_instantaneous_clock_eq,←Real.rpow_natCast (Scales.h L) 2]
    simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left (Scales.ExteriorHierarchySums.radius_power_le_one
        (Scales.L_pos_of_log_eight_le hL).le (Scales.alpha_pos hq).le n)
        (Real.rpow_pos_of_pos hh0 (2:ℝ)).le
  have hCostCap (s:ℝ) (hs:s∈Ioo (0:ℝ) S) :
      SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn s≤(65856+131072/c)*(Scales.h L)^2:=by
    have hsC:=Ioo_subset_Icc_self hs
    have ha2 : A s≤64*(Scales.h L)^2:=
      (hSpatialCaps s hsC).1.trans (by nlinarith only [hAG])
    have hb2 : B s≤(131072/c)*(Scales.h L)^2:=by
      have hClock:=(Scales.ExteriorClockCosts.clock_bounds hq (Scales.L_pos_of_log_eight_le hL).le n).1
      have hFactor : 0≤(131072/c)*τ:=mul_nonneg (div_nonneg (by norm_num) hc.le) hτ.le
      have hh:=mul_le_mul_of_nonneg_left hClock hFactor
      have hh':M≤(131072/c)*(τ*Scales.h L^Scales.beta q):=by dsimp only [M];nlinarith only [hh]
      exact (hBcap s hs).trans (hh'.trans (mul_le_mul_of_nonneg_left hAG (by positivity)))
    have h3 : (Scales.h L)^3≤(Scales.h L)^2:=by nlinarith only [mul_le_mul_of_nonneg_left hh1 (sq_nonneg (Scales.h L))]
    have hH0 : 0≤H s:=ENNReal.toReal_nonneg
    have hH2 : H s≤256*(Scales.h L)^2:=
      (hSpatialCaps s hsC).2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have hSquare : H s^2≤65536*(Scales.h L)^2:=by
      have hSq:=pow_le_pow_left₀ hH0 hH2 2
      have hh2 : (Scales.h L)^2≤1:=pow_le_one₀ hh0.le hh1
      have hh4:=mul_le_mul_of_nonneg_left hh2 (sq_nonneg (Scales.h L))
      nlinarith only [hSq,hh4]
    change A s+B s+H s+H s^2≤_
    nlinarith only [ha2,hb2,hH2,hSquare]
  have hCostI : Integrable (SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn)
      ((volume:Measure ℝ).restrict (Icc 0 S)):=
    ((hSpatialI.1.add hBI).add hSpatialI.2.1).add hSpatialI.2.2
  have hCapAE : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Icc 0 S)),
      SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn s≤(65856+131072/c)*(Scales.h L)^2:=by
    have hh : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
        SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn s≤(65856+131072/c)*(Scales.h L)^2:=
      (ae_restrict_mem measurableSet_Ioo).mono (fun s hs=>hCostCap s hs)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  refine ⟨hSpatial.1,hSpatial.2.1,hBprops.1,hSpatialI.1,hBI,hSpatialI.2.1,hSpatialI.2.2,hSpatialCaps,hBcap,?_⟩
  intro σ hσ
  have hSub : Icc (0:ℝ) σ⊆Icc 0 S:=Icc_subset_Icc le_rfl hσ.2
  have hI : IntervalIntegrable (SourceNormalizedNormCostC1.cost (2*r) ε (centers ν) Vn) volume 0 σ:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hσ.1).mpr
      (hCostI.mono_measure (Measure.restrict_mono hSub le_rfl))
  have hInt:=intervalIntegral.integral_mono_ae_restrict hσ.1 hI intervalIntegrable_const
    (hCapAE.filter_mono (ae_mono (Measure.restrict_mono hSub le_rfl)))
  exact ⟨hI,by simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hInt⟩

end EulerLean.Patch.HierarchyStageSourceNormCostC1
