import EulerLean.Patch.ReferenceVariableCoreExteriorAllOrders
import EulerLean.Patch.SourceNormalizedCentroidC1
import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Foundation.CompactBallEssentialNorm

/-!
# Genuine normalized full-nonself source norm budget

Source PDF pp.23,26,32, (3.11), (3.15), and (4.5). The actual field removes
ONLY the observed tag and retains all three same-index companions. SAME
original canonical/tag transport and initial probability data derive both
weighted first moments and the actual normalized density centroid/jet.
A fixed currying isometry identifies the true first material derivative.
Genuine positive affine normalization then scales spatial/material norms
by tau and tau^2, with the ORIGINAL centroid direction in each clock.

Actual gradient C1 on the open half-core tube gives restricted MemLp and
raw finiteness BEFORE the combined interior raw supremum is bounded by
7*Ctotal(cGap)*Ban(cGap). No real-norm conversion is used. Constants depend
only on fixed positive cGap; other sigma(t,j) may vary without continuity,
while the observed stage allowance remains fixed on the provided slab.
Arbitrary entry tin and S=0 are allowed inside the original history.

This supplies the norm/gradient/centroid part of a genuine single-tag C1
History. It does not by itself construct the remaining order-zero/closed
regularity, normalized RLF/initial disk or self-plus-nonself split. No
endpoint material jet, time infinity, reset disk/age or stopped geometry
construction is asserted. The reference Z is only closed-continuous.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNonselfNormalizedNormC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem first_material_norm (V : ℝ × Plane → Plane) (p : ℝ × Plane)
    (hG : DifferentiableAt ℝ (spatialJacobian V) p) (v : Plane) :
    ‖fderiv ℝ (fun q : ℝ × Plane => iteratedFDeriv ℝ 1 (fun x => V (q.1,x)) q.2) p (1,v)‖ =
      ‖materialJacobian V v p‖ := by
  let I := (continuousMultilinearCurryFin0 ℝ Plane (Plane →L[ℝ] Plane)).symm
  have hD := I.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp p hG.hasFDerivAt
  have hZero : DifferentiableAt ℝ
      (fun q : ℝ × Plane => iteratedFDeriv ℝ 0 (fderiv ℝ (fun x => V (q.1,x))) q.2) p :=
    hD.differentiableAt
  rw [MaterialJetUncurrying.norm_materialJacobian_eq V 0 p hZero v]
  change ‖fderiv ℝ (I.toContinuousLinearEquiv.toContinuousLinearMap ∘ spatialJacobian V) p (1,v)‖ = _
  rw [hD.fderiv,ContinuousLinearMap.comp_apply]
  exact I.norm_map _

theorem norm_budget {T q L δ cGap : ℝ} (hT : 0 < T) (hq : 3 ≤ q)
    (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hc : 0 < cGap)
    (hMargin : Scales.h L/2 ≤ δ) {k N : ℕ} (hkN : k ≤ N)
    (ε : Fin 4 → ℝ) (hε : ∀ j, |ε j|=1) (i : Fin 4)
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (σObs : ℝ) (σ : ℝ → ℕ → ℝ)
    (hσ : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, cGap ≤ σ t j)
    (hσhi : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, σ t j ≤ 1)
    (hObserved : ∀ t ∈ Icc (0 : ℝ) T, σ t k = σObs)
    (htr : ∀ j ≤ N, ∀ l, Flow.ExactTransportOn T (μ j l) (μ₀ j l) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) 1 volume)
    (hTop : ∀ j ≤ N, ∀ l, MemLp (μ₀ j l) ⊤ volume)
    (hpos : ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j l y)
    (hmass : ∀ j ≤ N, ∀ l, (∫ y : Plane, μ₀ j l y)=1)
    (hCS : ∀ j ≤ N, ∀ l, HasCompactSupport (μ₀ j l))
    (hμ : ∀ j ≤ N, ∀ l, AEStronglyMeasurable (Function.uncurry (μ j l))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ k i) t ∈ Metric.closedBall
      (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ v ∈ Finset.univ.erase l,
      σ t j*Scales.d q L j ≤ ‖centroid (μ j l) t-centroid (μ j v) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L j : Plane))
        (δ*Scales.R L j) → μ j l t y=0)
    (hLocal : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ≤ N, ∀ l : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (centroid (μ j l) t) (σ t j*Scales.d q L j/32) → μ j l t y=0)
    {tin S : ℝ} (htin : 0 ≤ tin) (hS : 0 ≤ S)
    (hEnd : tin+Scales.tau q L k*S ≤ T) :
    let d := Scales.d q L k
    let τ := Scales.tau q L k
    let Ctotal := (512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban := 16/cGap
    let V := fun t => HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t)
    let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ k i (time tin τ s))
    let Vn := velocity tin τ d V
    let U := (point tin τ d) ⁻¹' PhysicalMovingBallGradientC1.domain T (σObs*d/2) (centroid (μ k i))
    AbsolutelyContinuousOnInterval (centroid ν) 0 S ∧
      ContDiffOn ℝ 1 (centroid ν) (Ioo 0 S) ∧
      (∀ s ∈ Icc (0 : ℝ) S,
        Integrable (fun x : Plane => μ k i (time tin τ s) x • x) volume ∧
        Integrable (fun y : Plane => ν s y • y) volume ∧
        centroid ν s=d⁻¹ • centroid (μ k i) (time tin τ s)) ∧
      IsOpen U ∧ ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) U ∧
      (∀ s ∈ Ioo (0 : ℝ) S,
        MemLp (fderiv ℝ (Vn s)) ⊤ ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4))) ∧
        MemLp (fun y => materialJacobian (Function.uncurry Vn) (deriv (centroid ν) s) (s,y)) ⊤
          ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))) ∧
      (⨆ s : Ioo (0 : ℝ) S,
        eLpNorm (fderiv ℝ (Vn s)) ⊤ ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))+
        eLpNorm (fun y => materialJacobian (Function.uncurry Vn) (deriv (centroid ν) s) (s,y)) ⊤
          ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))) ≤
        ENNReal.ofReal (7*Ctotal*Ban) := by
  let d := Scales.d q L k
  let τ := Scales.tau q L k
  let C := (512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
  let B := 16/cGap
  let V := fun t => HierarchyVelocitySplitting.nonself q L N k i ε (fun j l => μ j l t)
  let ν := fun s => CanonicalSpatialRescaling.density d 1 (μ k i (time tin τ s))
  let Vn := velocity tin τ d V
  let D := PhysicalMovingBallGradientC1.domain T (σObs*d/2) (centroid (μ k i))
  let U := (point tin τ d) ⁻¹' D
  have hd : 0<d := Scales.d_pos q L k
  have hτ : 0<τ := Scales.tau_pos q L k
  have hC : 0≤C := by dsimp only [C]; positivity
  have hB : 0≤B := by dsimp only [B]; positivity
  have h0 : (0 : ℝ)∈Icc (0 : ℝ) T := ⟨le_rfl,hT.le⟩
  have hσObs : cGap≤σObs := by simpa only [hObserved 0 h0] using hσ 0 h0 k hkN
  have hσObsHi : σObs≤1 := by simpa only [hObserved 0 h0] using hσhi 0 h0 k hkN
  have hσPos : 0<σObs := hc.trans_le hσObs
  have hcd : 0<σObs*d := mul_pos hσPos hd
  have hmargin : σObs*d/2+σObs*d/32<σObs*d := by linarith only [hcd]
  have hLocalMargin : Scales.h L*σObs/2≤δ := by
    apply le_trans _ hMargin
    simpa only [mul_one] using div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hσObsHi (Scales.h_pos L).le) (by norm_num : (0 : ℝ)≤2)
  have hRadius : σObs*d/2≤δ*Scales.R L k := by
    have hh := NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le (by positivity : 0≤2*σObs)
      (show Scales.h L*(2*σObs)/4≤δ from by nlinarith only [hLocalMargin]) k
    convert! hh using 1; ring
  have hOne (j : ℕ) (hj : j≤N) (l : Fin 4) := memLp_one_iff_integrable.mp (h1 j hj l)
  have hComp (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (l : Fin 4) (_hl : l∈Finset.univ.erase i) :
      ∀ᵐ y ∂(volume : Measure Plane),
        y∉Metric.closedBall (centroid (μ k l) t) (σObs*d/32) → μ k l t y=0 := by
    simpa only [hObserved t ht] using hLocal t ht k hkN l
  have hSep (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : ∀ j∈Finset.univ.erase i,
      σObs*d≤‖centroid (μ k i) t-centroid (μ k j) t‖ := by
    simpa only [hObserved t ht] using hsep t ht k hkN i
  have hPhysical := ReferenceNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N k hkN i ε hRadius hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hOne hCS hμ
    hlocal hSep hcarrier hComp
  have hG : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry V)) D := hPhysical.2.1
  have hpC : ContDiff ℝ 1 (point tin τ d) := by unfold point time; fun_prop
  have hUn : IsOpen U := hPhysical.1.preimage hpC.continuous
  have hGn : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) U := by
    apply ((hG.comp hpC.contDiffOn (fun _ hp => hp)).const_smul τ).congr
    intro p _
    exact spatialJacobian_velocity hd tin τ V p
  have hAll := ReferenceVariableCoreExteriorAllOrders.all_orders hT hq hL hScale hδ hδmax hc hMargin
    hkN ε hε i Z hZ hflow hΩtr hΩ1 hΩTop μ μ₀ σObs σ hσ hσhi hObserved
    htr hInit h1 hTop hpos hmass hCS hμ hlocal hsep hcarrier hLocal 1 le_rfl
  have hCenter := SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd hflow hΩtr hΩ1 hΩTop
    (htr k hkN i) (h1 k hkN i) (hTop k hkN i) (hCS k hkN i) (hμ k hkN i)
  have hActual := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr k hkN i) (hOne k hkN i) (hCS k hkN i) (hμ k hkN i)
  have hTime (s : ℝ) (hs : s∈Ioo (0 : ℝ) S) : time tin τ s∈Ioo (0 : ℝ) T := by
    have hl := mul_pos hτ hs.1
    have hu := mul_lt_mul_of_pos_left hs.2 hτ
    constructor <;> dsimp only [time] <;> linarith only [hl,hu,htin,hEnd]
  have hSlices (s : ℝ) (hs : s∈Ioo (0 : ℝ) S) :
      MemLp (fderiv ℝ (Vn s)) ⊤ ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4))) ∧
      MemLp (fun y => materialJacobian (Function.uncurry Vn) (deriv (centroid ν) s) (s,y)) ⊤
        ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4))) ∧
      eLpNorm (fderiv ℝ (Vn s)) ⊤ ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))+
        eLpNorm (fun y => materialJacobian (Function.uncurry Vn) (deriv (centroid ν) s) (s,y)) ⊤
          ((volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))≤ENNReal.ofReal (7*C*B) := by
    have ht := hTime s hs
    have hcenter := (hCenter.2.2.1 s (Ioo_subset_Icc_self hs)).2.2
    have hCenterMul : d • centroid ν s=centroid (μ k i) (time tin τ s) := by
      rw [hcenter,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    have hCarrier (y : Plane) (hy : y∈Metric.closedBall (centroid ν s) (σObs/4)) :
        d • y∈Metric.closedBall (centroid (μ k i) (time tin τ s)) (σObs*d/4) := by
      rw [Metric.mem_closedBall,dist_eq_norm,←hCenterMul,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le]
      have hh := Metric.mem_closedBall.mp hy
      rw [dist_eq_norm] at hh
      nlinarith only [mul_le_mul_of_nonneg_left hh hd.le]
    have hBall (y : Plane) (hy : y∈Metric.closedBall (centroid ν s) (σObs/4)) :
        point tin τ d (s,y)∈D := by
      refine ⟨ht,Metric.mem_ball.mpr ?_⟩
      change dist (d • y) (centroid (μ k i) (time tin τ s))<σObs*d/2
      have hh := Metric.mem_closedBall.mp (hCarrier y hy)
      linarith only [hh,hcd]
    have hChain : deriv (centroid ν) s=(τ/d) • deriv (centroid (μ k i)) (time tin τ s) := by
      have hDn : deriv (centroid ν) s=(τ/d) •
          centroidRate (μ k i) (fun t => canonicalVelocity (Ω t)) (time tin τ s) :=
        (hCenter.2.2.2 s hs).deriv
      have hDp : deriv (centroid (μ k i)) (time tin τ s)=
          centroidRate (μ k i) (fun t => canonicalVelocity (Ω t)) (time tin τ s) :=
        (hActual.2.2.2.1 (time tin τ s) ht).deriv
      exact hDn.trans (congrArg (fun z : Plane => (τ/d) • z) hDp).symm
    have hpSlice : ContinuousOn (fun y : Plane => (s,y))
        (Metric.closedBall (centroid ν s) (σObs/4)) := continuousOn_const.prodMk continuousOn_id
    have hInto : MapsTo (fun y : Plane => (s,y)) (Metric.closedBall (centroid ν s) (σObs/4)) U :=
      fun y hy => hBall y hy
    have hJC : ContinuousOn (fderiv ℝ (Vn s)) (Metric.closedBall (centroid ν s) (σObs/4)) := by
      change ContinuousOn (fun y => spatialJacobian (Function.uncurry Vn) (s,y)) _
      exact hGn.continuousOn.comp hpSlice hInto
    have hMC : ContinuousOn
        (fun y => materialJacobian (Function.uncurry Vn) (deriv (centroid ν) s) (s,y))
        (Metric.closedBall (centroid ν s) (σObs/4)) :=
      ((hGn.continuousOn_fderiv_of_isOpen hUn le_rfl).comp hpSlice hInto).clm_apply continuousOn_const
    have hJI := CompactBallEssentialNorm.memLp_top_ball (div_pos hσPos (by norm_num)) hJC
    have hMI := CompactBallEssentialNorm.memLp_top_ball (div_pos hσPos (by norm_num)) hMC
    have hBounds (y : Plane) (hy : y∈Metric.closedBall (centroid ν s) (σObs/4)) :
        ‖fderiv ℝ (Vn s) y‖≤C*B ∧
          ‖materialJacobian (Function.uncurry Vn) (deriv (centroid ν) s) (s,y)‖≤6*C*B := by
      have hPG := ((hG.contDiffAt (hPhysical.1.mem_nhds (hBall y hy))).differentiableAt
        (by norm_num)).hasFDerivAt
      have hA := hAll.2.1 _ (Ioo_subset_Icc_self ht) _ (hCarrier y hy)
      simp only [norm_iteratedFDeriv_one,pow_one,Nat.factorial_one,Nat.sub_self,pow_zero,
        Nat.cast_one,mul_one] at hA
      change ‖spatialJacobian (Function.uncurry V) (point tin τ d (s,y))‖≤C*B/τ at hA
      have hMat := hAll.2.2 _ ht _ (hCarrier y hy)
      change ‖fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ 1
        (fun z => (Function.uncurry V) (p.1,z)) p.2) (point tin τ d (s,y))
        (1,deriv (centroid (μ k i)) (time tin τ s))‖≤_ at hMat
      rw [first_material_norm (Function.uncurry V) _ hPG.differentiableAt _] at hMat
      norm_num only [pow_one,show (1+2 : ℕ)=3 from rfl,Nat.factorial_succ,Nat.factorial_zero,
        Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.sub_self,pow_zero,mul_one] at hMat
      change ‖materialJacobian (Function.uncurry V) (deriv (centroid (μ k i)) (time tin τ s))
        (point tin τ d (s,y))‖≤C*B*6/τ^2 at hMat
      constructor
      · change ‖spatialJacobian (Function.uncurry Vn) (s,y)‖≤_
        rw [spatialJacobian_velocity hd tin τ V,norm_smul,Real.norm_of_nonneg hτ.le]
        exact (mul_le_mul_of_nonneg_left hA hτ.le).trans_eq (by field_simp [hτ.ne'])
      · rw [hChain,materialJacobian_velocity hd tin τ V (s,y) _ hPG,norm_smul,
          Real.norm_of_nonneg (sq_nonneg τ)]
        exact (mul_le_mul_of_nonneg_left hMat (sq_nonneg τ)).trans_eq (by field_simp [hτ.ne'])
    have hRawA := eLpNormEssSup_le_of_ae_bound
      (μ := (volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
        (fun y hy => (hBounds y (Metric.ball_subset_closedBall hy)).1))
    have hRawB := eLpNormEssSup_le_of_ae_bound
      (μ := (volume : Measure Plane).restrict (Metric.ball (centroid ν s) (σObs/4)))
      ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
        (fun y hy => (hBounds y (Metric.ball_subset_closedBall hy)).2))
    rw [←eLpNorm_exponent_top] at hRawA hRawB
    refine ⟨hJI,hMI,(add_le_add hRawA hRawB).trans_eq ?_⟩
    rw [←ENNReal.ofReal_add (mul_nonneg hC hB) (by positivity)]
    congr 1
    ring
  exact ⟨hCenter.1,hCenter.2.1,hCenter.2.2.1,hUn,hGn,
    fun s hs => ⟨(hSlices s hs).1,(hSlices s hs).2.1⟩,
    iSup_le fun s => (hSlices s s.property).2.2⟩

end EulerLean.Patch.HierarchyNonselfNormalizedNormC1
