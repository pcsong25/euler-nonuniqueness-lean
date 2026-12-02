import EulerLean.Patch.WeightedPhysicalGradientTails
import EulerLean.Patch.ChosenScaleDeepPrefix

/-! Printed pp. 43–45, 58. Evaluate the weighted physical upper tails
at the true unsigned receiver means of the selected material histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialMeanWeightedGradients
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open PhysicalNeutralGradientTails WeightedPhysicalGradientTails
open HierarchyQuietSelectedNeutralUpperC1 HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

/-- Fixed-epsilon quotient of the actual physical upper gradient at its
own four-density receiver mean, with the original entrance clock. -/
def meanGradient (q L tin : ℝ) (N n k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (s : ℝ) : ℝ :=
  let t := tin+tau q L n*s
  let U := HierarchyNormalizedRemoteSplit.upper q L N k strength μ t
  tau q L n*‖fderiv ℝ U (SourceMeanCenter.center (μ n) t)‖/epsilon q L n

private theorem mean_eq (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    SourceMeanCenter.center μ t = SourceRigidResidual.mean (fun i => CorrectedEnergyStatic.center (μ i t)) := by
  simp only [SourceMeanCenter.center,SourceMeanCenter.mean,ClusterCorrectedTransport.centers,
    SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

private theorem observer {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {F Y : ℝ → Plane → Plane}
    (hF : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) F Y)
    (hΩ : Flow.ExactTransportOn 1 Ω Ω₀ F) (h1 : MemLp Ω₀ 1 volume) (htop : MemLp Ω₀ ⊤ volume)
    (μ : Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 4 → Plane → ℝ)
    (hTr : ∀ i, Flow.ExactTransportOn 1 (μ i) (μ₀ i) F)
    (hTags : ∀ i, MemLp (μ₀ i) 1 volume ∧ MemLp (μ₀ i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ i y) ∧ (∫ y : Plane, μ₀ i y) = 1 ∧
      HasCompactSupport (μ₀ i) ∧ AEStronglyMeasurable (Function.uncurry (μ i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane))) :
    Continuous (TransportedCanonicalReference.reference 1 Ω) ∧
    ContinuousOn (SourceMeanCenter.center μ) (Icc (0:ℝ) 1) ∧
    ∀ t ∈ Icc (0:ℝ) 1, ∀ b : Plane, ∀ r ≥ 0,
      (∀ i, ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall b r → μ i t y = 0) →
      SourceMeanCenter.center μ t ∈ Metric.closedBall b r := by
  have hRef := TransportedCanonicalReference.bounds (q:=3) zero_lt_one (by norm_num) hF hΩ h1 htop le_rfl
  have hRows := CanonicalFourTagPairDynamicsC1.source_data zero_lt_one hF hΩ h1 htop 1 μ μ₀ hTr
    (fun i => (hTags i).1) (fun i => (hTags i).2.1) (fun i => (hTags i).2.2.2.2.1)
    (fun i => (hTags i).2.2.2.2.2)
  have hMean := SourceMeanCenter.absolutelyContinuous_center (μ:=μ) (fun i => (hRows.1 i).1)
  refine ⟨hRef.1.continuous,hMean.continuousOn.mono Icc_subset_uIcc,?_⟩
  intro t ht b r hr hCar
  apply HierarchyRecenteredExteriorBallC1.mean_mem_closedBall (b:=ClusterCorrectedTransport.centers μ)
  intro i
  have hCurrent := IntervalClusterEnergy.transported_patch_properties zero_lt_one hF (hTr i)
    (hTags i).1 (hTags i).2.1 (hTags i).2.2.1 (hTags i).2.2.2.1 ht
  exact (SourceProbabilityCentroidBall.centroid_mem_closedBall hCurrent.1 hCurrent.2.1
    hCurrent.2.2.1 hCurrent.2.2.2 hr (hCar i)).2.2

private theorem clock_maps {S tin τ T : ℝ} (htin : 0 ≤ tin) (hτ : 0 ≤ τ) (hEnd : tin+τ*S ≤ T) :
    MapsTo (fun s => tin+τ*s) (Icc (0:ℝ) S) (Icc 0 T) := fun _ hs =>
  ⟨add_nonneg htin (mul_nonneg hτ hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)).trans hEnd⟩

/-- Quiet data control every subinterval of unit physical time. On the
triggered family, the true initial envelope and true carriers give one
positive physical horizon for all receiver indices of the chosen angle.
Both conclusions use one effective-weight constant. -/
theorem at_means {rate : ℝ} (hRate : 0 < rate) :
    ∃ W > 0, ∀ {q δ : ℝ}, 3 ≤ q → 0 < δ → δ ≤ 1/64 →
    (∀ {L B rn CQ : ℝ} {N : ℕ} {hq₀ : 1 < q}, Real.log 8 ≤ L →
      ∀ {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
        (p : Parameters q L B N), QuietData q L B δ rn CQ N eQ p →
      let μ := QuietHierarchyInitialCarrier.tag eQ p
      (∀ n ≤ N, ∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t N n μ) →
      ∀ n ≤ N, ∀ tin ≥ 0, ∀ S ≥ 0, tin+tau q L n*S ≤ 1 → ∀ a : ℝ → ℝ,
      IntegrableOn a (Icc 0 S) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), rate/2 ≤ a s) →
      Weighted a (meanGradient q L tin N n n μ) S
        (W*(32*impulseConstant*(positionRatio q L n)^2+192*costConstant*(tau q L (n+1)/tau q L n))*
          (1+tin/tau q L n)^2)) ∧
    (∀ B : ℝ, ∀ v : VortexState, ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, ∀ L ≥ L₀,
      ∀ {N : ℕ} {hq₀ : 1 < q} (p : Parameters q L B N)
        {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p v e → ∀ K ≥ (16:ℝ), ∀ ψ : ℝ,
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
      let CB := 14*K+64
      let CI := 256*Real.exp 64*CB
      ChosenScaleDeepPrefix.Prefix q L K δ N μ (e ψ).vorticity →
      ∃ T > 0, T ≤ 1 ∧ ∀ n ≤ N, ∀ tin ≥ 0, ∀ S ≥ 0, tin+tau q L n*S ≤ T → ∀ a : ℝ → ℝ,
      IntegrableOn a (Icc 0 S) → (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), rate/2 ≤ a s) →
      let G := radialRatio L (n+1)^(2*nu q)
      let H := radialRatio L n^(nu q-3)*G
      Weighted a (meanGradient q L tin N n (n+1) μ) S
        (W*(32*CI*(positionRatio q L n)^2*H+192*CB*G)*(1+tin/tau q L n)^2)) := by
  obtain ⟨W,hW,hBound⟩ := WeightedPhysicalGradientTails.bounds hRate
  refine ⟨W,hW,?_⟩
  intro q δ hq hδ hδmax
  constructor
  · intro L B rn CQ N hq₀ hL eQ p hQ
    dsimp only
    let μ := QuietHierarchyInitialCarrier.tag eQ p
    let μ₀ := QuietHierarchyInitialCarrier.initialTag q L B p
    let Z := TransportedCanonicalReference.reference 1 (eQ p).vorticity
    intro hEstimate n hn tin htin S hS hEnd a ha hRateA
    obtain ⟨hF,hΩ,h1,htop,_,hTr,hTags,_⟩ := QuietHierarchyFiniteTagDataC1.properties
      hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
    let f := fun s : ℝ => tin+tau q L n*s
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have ht := clock_maps htin (tau_pos q L n).le hEnd
    have hMat (j : ℕ) (hj : j ≤ N) := CanonicalQuietStopMonitorsC1.properties
      zero_lt_one (d_pos q L j) hF hΩ h1 htop (μ j) (μ₀ j) (hTr j)
      (fun i => (hTags j hj i).1) (fun i => (hTags j hj i).2.1) (fun i => (hTags j hj i).2.2.1)
      (fun i => (hTags j hj i).2.2.2.1) (fun i => (hTags j hj i).2.2.2.2.1)
      (fun i => (hTags j hj i).2.2.2.2.2) (R L j:Plane)
    have hCar (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
        ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (Z (f s)+(R L j:Plane)) (δ*R L j) → μ j i (f s) y = 0 :=
      ((hMat j hj).2.2.2.2.2.1 (f s) (ht hs) _ (mul_nonneg hδ.le (R_pos L j).le)).mp
        (hQ.2.2.2.2.2.2.2.2.2.2 _ (ht hs) ⟨j,Nat.lt_succ_of_le hj⟩).2.2.1.le i
    obtain ⟨hZ,hMean,hBall⟩ := observer hF hΩ h1 htop (μ n) (μ₀ n) (hTr n) (hTags n hn)
    have hObs (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) := hBall (f s) (ht hs) _ _ (mul_nonneg hδ.le (R_pos L n).le) (hCar s hs n hn)
    have hDouble : δ*R L n ≤ 2*δ*R L n := by nlinarith only [mul_nonneg hδ.le (R_pos L n).le]
    apply (hBound hq hL hδ.le hδmax hS htin hEnd hF μ μ₀ (fun j _ i => hTr j i)
      (fun j hj i => (hTags j hj i).1) (fun s => Z (f s)) (fun s => SourceMeanCenter.center (μ n) (f s))
      (hZ.comp hf).continuousOn (hMean.comp hf.continuousOn ht)
      (fun s hs => Metric.closedBall_subset_closedBall hDouble (hObs s hs)) hCar a ha hRateA).1
    intro s hs
    refine ⟨hEstimate n hn _ (ht hs),?_⟩
    rw [mean_eq]
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) (d_pos q L n).le)
  · intro B v Lbase
    have hLate : ∀ᶠ L : ℝ in atTop, Lbase ≤ L ∧ Real.log 8 ≤ L ∧
        (∀ n : ℕ, B*ReferenceBox.width q L n < 1/16) ∧
        ∀ n : ℕ, Scales.a q L n+max 2 ‖centralState v.1 v.2‖*d q L n ≤ δ*R L n/2 := by
      filter_upwards [eventually_ge_atTop Lbase,eventually_ge_atTop (Real.log 8),
        ReferenceBox.eventually_all_small (B:=|B|) hq (abs_nonneg B) (by norm_num : (0:ℝ)<1/16),
        TriggeredInitialCarrierParameters.eventually_initial_margin hq hδ v] with L hBase hL hWidth hMargin
      refine ⟨hBase,hL,fun n => ?_,hMargin.2⟩
      have hw : 0 ≤ ReferenceBox.width q L n :=
        add_nonneg (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right (le_abs_self B) hw).trans_lt (hWidth.2 n)
    obtain ⟨L₀,hAfter⟩ := eventually_atTop.mp hLate
    refine ⟨L₀,(hAfter L₀ le_rfl).1,?_⟩
    intro L hL₀ N hq₀ p e he K hK ψ
    dsimp only
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v e ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v ψ
    let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity
    obtain ⟨_,hL,hWidth,hMargin⟩ := hAfter L hL₀
    obtain ⟨M,_,_,hTM,_,_,hMacro⟩ := TriggeredHierarchyCommonMacroPrefixC1.common_prefix p v
      hq (L_pos_of_log_eight_le hL).le hδ hWidth hMargin he
    intro hPrefix
    obtain ⟨S₀,_,hS₀,_,D,hD,hDS,hDeep⟩ := hPrefix
    let TM := QuietHierarchyInitialCarrier.prefixTime q L δ M N
    let T := min D TM
    have hT1 : T ≤ 1 := (min_le_left _ _).trans (hDS.trans hS₀)
    refine ⟨T,lt_min hD hTM,hT1,?_⟩
    intro n hn tin htin S hS hEnd a ha hRateA
    let f := fun s : ℝ => tin+tau q L n*s
    have hf : Continuous f := by dsimp only [f]; fun_prop
    have ht := clock_maps htin (tau_pos q L n).le hEnd
    have ht1 := clock_maps htin (tau_pos q L n).le (hEnd.trans hT1)
    obtain ⟨hF,hΩ,h1,htop,_,hTr,hTags,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v he ψ
    have hCar (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
        ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (Z (f s)+(R L j:Plane)) (δ*R L j) → μ j i (f s) y = 0 := by
      have htM : f s ∈ Icc (0:ℝ) TM := ⟨(ht hs).1,(ht hs).2.trans (min_le_right _ _)⟩
      have hc : ∀ᵐ y ∂(volume : Measure Plane),
          y ∉ Metric.closedBall (Z (f s)+(R L j:Plane)) (3*δ*R L j/4) → μ j i (f s) y = 0 := by
        simpa only [μ,Z,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hj] using
          (hMacro ψ (f s) htM ⟨j,Nat.lt_succ_of_le hj⟩ i).1
      have hr : 3*δ*R L j/4 ≤ δ*R L j := by nlinarith only [mul_nonneg hδ.le (R_pos L j).le]
      exact hc.mono fun y hy hout => hy fun hin => hout (Metric.closedBall_subset_closedBall hr hin)
    obtain ⟨hZ,hMean,hBall⟩ := observer hF hΩ h1 htop (μ n) (μ₀ n) (hTr n) (hTags n hn)
    have hDouble : δ*R L n ≤ 2*δ*R L n := by nlinarith only [mul_nonneg hδ.le (R_pos L n).le]
    have hObs (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) := Metric.closedBall_subset_closedBall hDouble
      (hBall (f s) (ht1 hs) _ _ (mul_nonneg hδ.le (R_pos L n).le) (hCar s hs n hn))
    have hCB : 0 ≤ 14*K+64 := by linarith
    apply (hBound hq hL hδ.le hδmax hS htin (hEnd.trans hT1) hF μ μ₀ (fun j _ i => hTr j i)
      (fun j hj i => (hTags j hj i).1) (fun s => Z (f s)) (fun s => SourceMeanCenter.center (μ n) (f s))
      (hZ.comp hf).continuousOn (hMean.comp hf.continuousOn ht1) hObs hCar a ha hRateA).2 _ _ (by positivity) hCB
    intro s hs
    exact hDeep (f s) ⟨(ht hs).1,(ht hs).2.trans (min_le_left _ _)⟩ n _ (hObs s hs)

end EulerLean.Patch.MaterialMeanWeightedGradients
