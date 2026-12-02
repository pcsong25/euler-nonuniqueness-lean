import EulerLean.Patch.HierarchyNonselfNormalizedNormC1
import EulerLean.Patch.NonselfClosedRegularity
import EulerLean.Patch.SourceNormalizationRegularityC1
import EulerLean.Patch.SourceNormalizedTransportC1
import EulerLean.Patch.TransportedCanonicalReferenceRestrictionC1
import EulerLean.Patch.PhysicalHierarchyVelocityC1
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.WienerSourceContractC1
import EulerLean.Foundation.SpatialJetContinuity

/-!
# An actual single-tag C1 Wiener source History

Source PDF pp.23,26--27,30--32. The original canonical total and all tag
transports live on [0,H]. Honest geometry is required ONLY on the queried
prefix [0,T]. True Osgood reference uniqueness identifies the original
referenceH with referenceT there before the closed nonself regularity
producer is applied. No reference or original map is reselected.

The exterior removes ONLY the observed tag; all three same-index companions
and every other hierarchy index remain. Genuine finite kernel integrability
and the actual transported total partition precede the self/nonself split.
The original source normalization has probability divisor ONE, signed
circulation epsilon, and the SAME d^2/Gamma clock. Actual RLF/tag transport,
literal initial eta disk and joint measurability are derived internally.

Closed V/Jacobian C0 and spatial infinity/div-curl come from actual tag
transport and honest gaps; actual V/G C1 is required/proved only on the
open interior tube. True normalized first moments/centroid jets and the
actual raw combined norm bound precede the literal History conjunction.
The stage allowance sigmaObs is fixed before indices/data, R=sigmaObs/4,
and M=7*Ctotal(cGap)*Ban(cGap). Other sigma(t,j) may vary without continuity.
Original cores remain sigma(t,j)*d_j/32; essential support is genuinely in
OPEN R/4, rather than inferred from representative pointwise support.

No stream, current norm, incoming History, graph, center/field/jet identity,
endpoint material derivative, temporal infinity, comparison or stop/nonexit
certificate is assumed. This is the original-time-zero disk application;
no later-entry disk reset or arbitrary-stage concentration is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyWienerSourceHistoryC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem history {H T q L δ cGap : ℝ} (hT : 0 < T) (hTH : T≤H) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cGap)
    (hMargin : Scales.h L/2 ≤ δ) (σObs : ℝ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn H Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (σ : ℝ → ℕ → ℝ)
    (hσ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, cGap ≤ σ t j)
    (hσhi : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, σ t j ≤ 1)
    (hObserved : ∀ t ∈ Icc (0 : ℝ) T, σ t k = σObs)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn H (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hCS : ∀ j ≤ N, ∀ l, HasCompactSupport (μ₀ j l))
    (hμ : ∀ j ≤ N, ∀ l, AEStronglyMeasurable (Function.uncurry (μ j l))
      (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ k i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference H Ω t+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      σ t j*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference H Ω t+(Scales.R L j : Plane))
        (δ*Scales.R L j) → μ j l t y=0)
    (hLocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (σ t j*Scales.d q L j/32) → μ j l t y=0)
    (b₀ : Plane)
    (hDisk : μ₀ k i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k) b₀) :
    let d := Scales.d q L k
    let τ := Scales.tau q L k
    let S := T/τ
    let Ctotal := (512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban := 16/cGap
    let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ k i (time 0 τ s))
    let ν₀ := InitialClusterEnergy.translatedDensity (Scales.eta q L k) (d⁻¹ • b₀)
    let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
    let Vn := velocity 0 τ d (fun t => HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t))
    let U := (point 0 τ d) ⁻¹' PhysicalMovingBallGradientC1.domain T (σObs*d/2) (centroid (μ k i))
    WienerSourceContractC1.History (T:=S) (η:=Scales.eta q L k) (ε:=ε i)
      (R:=σObs/4) (M:=7*Ctotal*Ban) un
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L k) X)
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L k) Y)
      ν ν₀ Vn U (d⁻¹ • b₀) := by
  let d := Scales.d q L k
  let τ := Scales.tau q L k
  let S := T/τ
  let V := fun t => HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t)
  let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ k i (time 0 τ s))
  let ν₀ := InitialClusterEnergy.translatedDensity (Scales.eta q L k) (d⁻¹ • b₀)
  let un := velocity 0 τ d (fun t => canonicalVelocity (Ω t))
  let Vn := velocity 0 τ d V
  let D := PhysicalMovingBallGradientC1.domain T (σObs*d/2) (centroid (μ k i))
  let Un := (point 0 τ d) ⁻¹' D
  have hd : 0<d := Scales.d_pos q L k
  have hτ : 0<τ := Scales.tau_pos q L k
  have hS : 0<S := div_pos hT hτ
  have hFlowT := hflow.restrict hT.le hTH
  have hΩtrT := hΩtr.restrict hTH
  have htrT (j : ℕ) (hj : j≤N) (l : Fin 4) : Flow.ExactTransportOn T (μ j l) (μ₀ j l) X :=
    (htr j hj l).restrict hTH
  have hμT (j : ℕ) (hj : j≤N) (l : Fin 4) : AEStronglyMeasurable (Function.uncurry (μ j l))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ j hj l) hTH
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hTH
    hflow hΩtr hΩ1 hΩTop
  have hlocalT (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : centroid (μ k i) t∈Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane)) (δ*Scales.R L k) := by
    rw [hRef t ht]
    exact hlocal t ht
  have hcarrierT (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (j : ℕ) (hj : j≤N) (l : Fin 4) :
      ∀ᵐ y ∂(volume : Measure Plane), y∉Metric.closedBall
        (TransportedCanonicalReference.reference T Ω t+(Scales.R L j : Plane))
        (δ*Scales.R L j) → μ j l t y=0 := by
    rw [hRef t ht]
    exact hcarrier t ht j hj l
  have hZ : ContinuousOn (TransportedCanonicalReference.reference T Ω) (Icc (0 : ℝ) T) :=
    (TransportedCanonicalReference.bounds (q:=3)
      (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
      hT (by norm_num) hFlowT hΩtrT hΩ1 hΩTop (by simp)).1.continuous.continuousOn
  have hEnd : 0+τ*S≤T := by dsimp only [S];rw [zero_add,mul_div_cancel₀ T hτ.ne']
  obtain ⟨_hAC,_hCenterC1,hMom,hUn,hGn,_hNormI,hNormRaw⟩ :=
    HierarchyNonselfNormalizedNormC1.norm_budget hT hq hL hScale hδ hδmax hc hMargin hkN ε hε i
      (TransportedCanonicalReference.reference T Ω) hZ hFlowT hΩtrT hΩ1 hΩTop μ μ₀
      σObs σ hσ hσhi hObserved htrT hInit h1 hTop hpos hmass hCS hμT
      hlocalT hsep hcarrierT hLocal (tin:=0) (S:=S) le_rfl hS.le hEnd
  have hZero : (0 : ℝ)∈Icc (0 : ℝ) T := ⟨le_rfl,hT.le⟩
  have hσPos : 0<σObs := hc.trans_le (by simpa only [hObserved 0 hZero] using hσ 0 hZero k hkN)
  have hσHi : σObs≤1 := by simpa only [hObserved 0 hZero] using hσhi 0 hZero k hkN
  have hcd : 0<σObs*d := mul_pos hσPos hd
  have hmargin : σObs*d/2+σObs*d/32<σObs*d := by linarith only [hcd]
  have hRadius : σObs*d/2≤δ*Scales.R L k := by
    have hh : Scales.h L*σObs/2≤δ := by
      apply le_trans _ hMargin
      simpa only [mul_one] using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hσHi (Scales.h_pos L).le) (by norm_num : (0 : ℝ)≤2)
    have he := NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le (by positivity : 0≤2*σObs)
      (show Scales.h L*(2*σObs)/4≤δ from by nlinarith only [hh]) k
    convert! he using 1;ring
  have hComp (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (l : Fin 4) (_hl : l∈Finset.univ.erase i) :
      ∀ᵐ y ∂(volume : Measure Plane), y∉Metric.closedBall (centroid (μ k l) t) (σObs*d/32) → μ k l t y=0 := by
    simpa only [hObserved t ht] using hLocal t ht k hkN l
  have hSep (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : ∀ l∈Finset.univ.erase i,
      σObs*d≤‖centroid (μ k i) t-centroid (μ k l) t‖ := by
    simpa only [hObserved t ht] using hsep t ht k hkN i
  have hClosed := NonselfClosedRegularity.regularity hT hL hδ hδmax hmargin q N k hkN i ε hRadius
    hFlowT hΩtrT hΩ1 hΩTop μ μ₀ htrT h1 hTop hCS hμT hlocalT hSep hcarrierT hComp
  have hClosedData := SpatialJetContinuity.continuousOn_field_gradient_hessian
    (f:=Function.uncurry V) (hClosed.2.2.1)
  have hNormalizedClosed := SourceNormalizationRegularityC1.continuous_spatial_data hd 0 τ
    hClosedData.1 hClosedData.2.1 hClosedData.2.2
  have hpC : ContDiff ℝ 1 (point 0 τ d) := by unfold point time;fun_prop
  have hVn : ContDiffOn ℝ 1 (Function.uncurry Vn) Un :=
    (hClosed.1.comp hpC.contDiffOn (fun _ hp => hp)).const_smul (τ/d)
  have hTime (s : ℝ) (hs : s∈Icc (0 : ℝ) S) : time 0 τ s∈Icc (0 : ℝ) T := by
    refine ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),?_⟩
    dsimp only [time]
    calc
      0+τ*s≤0+τ*S := add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)
      _≤T := hEnd
  have hTimeOpen (s : ℝ) (hs : s∈Ioo (0 : ℝ) S) : time 0 τ s∈Ioo (0 : ℝ) T := by
    have hu := mul_lt_mul_of_pos_left hs.2 hτ
    have hTS : τ*S=T := by dsimp only [S];exact mul_div_cancel₀ _ hτ.ne'
    constructor <;> dsimp only [time] <;> linarith only [mul_pos hτ hs.1,hu,hTS]
  have hDistance (s : ℝ) (hs : s∈Icc (0 : ℝ) S) (y : Plane) :
      ‖d • y-centroid (μ k i) (time 0 τ s)‖=d*‖y-centroid ν s‖ := by
    have hm : d • centroid ν s=centroid (μ k i) (time 0 τ s) := by
      rw [(hMom s hs).2.2,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [←hm,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
  have hReceiver (s : ℝ) (hs : s∈Icc (0 : ℝ) S) (y : Plane)
      (hy : y∈Metric.closedBall (centroid ν s) (σObs/4)) :
      d • y∈Metric.ball (centroid (μ k i) (time 0 τ s)) (σObs*d/2) := by
    rw [Metric.mem_ball,dist_eq_norm,hDistance s hs]
    have hh := Metric.mem_closedBall.mp hy
    rw [dist_eq_norm] at hh
    nlinarith only [mul_le_mul_of_nonneg_left hh hd.le,hcd]
  have hMapClosed (p : ℝ × Plane)
      (hp : p∈{p : ℝ × Plane | p.1∈Icc (0 : ℝ) S ∧ p.2∈Metric.closedBall (centroid ν p.1) (σObs/4)}) :
      point 0 τ d p∈{p : ℝ × Plane | p.1∈Icc (0 : ℝ) T ∧
        p.2∈Metric.ball (centroid (μ k i) p.1) (σObs*d/2)} :=
    ⟨hTime p.1 hp.1,hReceiver p.1 hp.1 p.2 hp.2⟩
  have hDC (p : ℝ × Plane) (ht : p.1∈Icc (0 : ℝ) T)
      (hx : p.2∈Metric.closedBall (centroid (μ k i) p.1) (σObs*d/2)) :
      PlanarDivCurl.divergenceMap (spatialJacobian (Function.uncurry V) p)=0 ∧
        PlanarConvection.curlMap (spatialJacobian (Function.uncurry V) p)=0 :=
    (hClosed.2.2.2.2 p.1 ht p.2 hx).2
  have hDCn (p : ℝ × Plane) (ht : (point 0 τ d p).1∈Icc (0 : ℝ) T)
      (hx : (point 0 τ d p).2∈Metric.closedBall
        (centroid (μ k i) (point 0 τ d p).1) (σObs*d/2)) :
      LinearMap.trace ℝ Plane (fderiv ℝ (Vn p.1) p.2).toLinearMap=0 ∧
        PlanarConvection.curlMap (fderiv ℝ (Vn p.1) p.2)=0 := by
    have hh := hDC (point 0 τ d p) ht hx
    change LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry Vn) p).toLinearMap=0 ∧ _
    constructor
    · rw [←PlanarDivCurl.divergenceMap_apply,spatialJacobian_velocity hd 0 τ V,map_smul,hh.1,smul_zero]
    · rw [show fderiv ℝ (Vn p.1) p.2=spatialJacobian (Function.uncurry Vn) p from rfl,
        spatialJacobian_velocity hd 0 τ V,map_smul,hh.2,smul_zero]
  have ha : Scales.a q L k/d=Scales.eta q L k := by
    change (d*Scales.eta q L k)/d=Scales.eta q L k
    exact mul_div_cancel_left₀ _ hd.ne'
  have hTransport := SourceNormalizedTransportC1.source_data (ι:=Unit) hT.le hd
    (Scales.Gamma_pos q L k) (Scales.a_pos q L k) rfl hFlowT hΩtrT hΩ1 hΩTop
    (fun _ => μ k i) (fun _ => μ₀ k i) (fun _ => htrT k hkN i) (fun _ => hμT k hkN i)
    (fun _ => b₀) (fun _ => hDisk)
  rw [ha] at hTransport
  have hNflow : Flow.IsInvertibleRegularLagrangianFlowOn S un
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L k) X)
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L k) Y) := hTransport.1
  have hNtr : Flow.ExactTransportOn S ν ν₀
      (CanonicalSpatialFlowScaling.flowMap d (Scales.Gamma q L k) X) := hTransport.2.1 ()
  have hCurrent (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (j : ℕ) (hj : j≤N) (l : Fin 4) :
      MemLp (μ j l t) 1 volume ∧ MemLp (μ j l t) ⊤ volume :=
    ⟨(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlowT (htrT j hj l) (h1 j hj l) t ht).1,
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hFlowT (htrT j hj l) (hTop j hj l) t ht).1⟩
  have hTagC (l : Fin 4) : ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (μ k l p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
    have hh := TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
      (fun _ => (1 : ℝ)) (μ:=fun _ => μ k l) (μ₀:=fun _ => μ₀ k l)
      hFlowT (fun _ => htrT k hkN l) (fun _ => h1 k hkN l) (fun _ => hTop k hkN l)
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ => μ k l)=μ k l := by
      funext t x
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hh.1
  have hPhysC : ContinuousOn (Function.uncurry V) (Icc (0 : ℝ) T ×ˢ univ) :=
    (PhysicalHierarchyVelocityC1.continuousOn_velocity hT.le q L N k ε hFlowT μ μ₀ htrT h1 hTop).add
      (continuousOn_finsetSum _ (fun l (_ : l∈Finset.univ.erase i) =>
        (hTagC l).const_smul (Scales.Gamma q L k*ε l)))
  have hNPhysC : ContinuousOn (Function.uncurry Vn) (Icc (0 : ℝ) S ×ˢ univ) :=
    (hPhysC.comp hpC.continuous.continuousOn (fun p hp => ⟨hTime p.1 hp.1,mem_univ _⟩)).const_smul (τ/d)
  have hSupport (s : ℝ) (hs : s∈Icc (0 : ℝ) S) :
      SourceEssentialSupport.essentialSupport (ν s)⊆Metric.ball (centroid ν s) ((σObs/4)/4) := by
    have hTopN := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hNflow hNtr
      ((hTransport.2.2.2.2.1 ()).1 ⊤) s hs).1
    have hLocalNow : ∀ᵐ y ∂(volume : Measure Plane),
        y∉Metric.closedBall (centroid (μ k i) (time 0 τ s)) (σObs*d/32) → μ k i (time 0 τ s) y=0 := by
      simpa only [hObserved _ (hTime s hs)] using hLocal _ (hTime s hs) k hkN i
    have hCarrier := SourceProbabilityMoments.carrier hd hLocalNow
    have hScaled : ∀ᵐ y ∂(volume : Measure Plane),
        y∉Metric.closedBall (centroid ν s) (σObs/32) → ν s y=0 := by
      have hRad : (σObs*d/32)/d=σObs/32 := by field_simp
      rw [(hMom s hs).2.2]
      simpa only [hRad] using hCarrier
    exact (SourceEssentialSupport.support_subset_closed hTopN.aestronglyMeasurable
      Metric.isClosed_closedBall hScaled).trans
      (Metric.closedBall_subset_ball (by linarith only [hσPos]))
  have hSplit (s : ℝ) (hs : s∈Icc (0 : ℝ) S) (y : Plane) :
      un s y=canonicalVelocity (PrescribedExteriorTagTransport.density (ε i) ν s) y+Vn s y := by
    have ht := hTime s hs
    have hCan := TransportedHierarchyIdentification.canonical_at q L N ε hFlowT hΩtrT hΩ1 hΩTop
      μ μ₀ htrT hInit h1 hTop _ ht (d • y)
    have hCur := hCurrent _ ht k hkN i
    have h3 : MemLp (μ k i (time 0 τ s)) 3 volume := by
      simpa only [ENNReal.ofReal_ofNat] using
        Flow.RegularFlowStrongTransport.memLp_of_one_top hCur.1 hCur.2 (by norm_num : (1 : ℝ)≤3)
    have hSelf := CanonicalSpatialRescaling.canonicalVelocity_probability_density hd hCur.1 h3 y
    have hSigned : canonicalVelocity (PrescribedExteriorTagTransport.density (ε i) ν s) y=
        ε i • canonicalVelocity (ν s) y := by
      simp only [canonicalVelocity,PrescribedExteriorTagTransport.density,mul_smul,integral_smul]
    have hScale : (τ/d) • ((Scales.Gamma q L k*ε i) • canonicalVelocity (μ k i (time 0 τ s)) (d • y))=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε i) ν s) y := by
      rw [hSigned,hSelf.2,smul_smul,smul_smul]
      congr 1
      change ((d^2/Scales.Gamma q L k)/d)*(Scales.Gamma q L k*ε i)=ε i*d
      field_simp [hd.ne',(Scales.Gamma_pos q L k).ne']
    change (τ/d) • canonicalVelocity (Ω (time 0 τ s)) (d • y)=_
    rw [hCan.2.2.2.2,HierarchyVelocitySplitting.component_split q L hkN i,smul_add,hScale]
    rfl
  change WienerSourceContractC1.History un _ _ ν ν₀ Vn Un (d⁻¹ • b₀)
  refine ⟨hNflow,hNtr,(hTransport.2.2.1 ()).aemeasurable,hSupport,hUn,hNPhysC,hVn,hGn,?_,?_,?_,?_,?_,?_,?_,hNormRaw,?_,?_⟩
  · intro s hs
    have hSlice : ContDiffOn ℝ (⊤ : ℕ∞) (V (time 0 τ s))
        (Metric.ball (centroid (μ k i) (time 0 τ s)) (σObs*d/2)) := hClosed.2.1 _ (hTime s hs)
    apply (SourceNormalizationRegularityC1.spatially_smooth 0 τ d s hSlice).mono
    intro y hy
    change d • y∈Metric.ball (centroid (μ k i) (time 0 τ s)) (σObs*d/2)
    exact hReceiver s hs y (Metric.ball_subset_closedBall hy)
  · change ContinuousOn (spatialJacobian (Function.uncurry Vn)) _
    exact hNormalizedClosed.2.1.mono hMapClosed
  · intro s hs y hy
    exact (hDCn (s,y) (hTime s hs) (Metric.ball_subset_closedBall
      (hReceiver s hs y (Metric.ball_subset_closedBall hy)))).1
  · intro s hs y hy
    exact (hDCn (s,y) (hTime s hs) (Metric.ball_subset_closedBall
      (hReceiver s hs y (Metric.ball_subset_closedBall hy)))).2
  · intro p hp
    exact (hDCn p (Ioo_subset_Icc_self hp.1) (Metric.ball_subset_closedBall hp.2)).1
  · intro p hp
    exact (hDCn p (Ioo_subset_Icc_self hp.1) (Metric.ball_subset_closedBall hp.2)).2
  · intro s hs y hy
    exact ⟨hTimeOpen s hs,hReceiver s (Ioo_subset_Icc_self hs) y hy⟩
  · exact fun s hs y _ => hSplit s hs y
  · exact WienerSourceInitialData.initial_ae_eq hS.le hNflow hNtr

end EulerLean.Patch.HierarchyWienerSourceHistoryC1
