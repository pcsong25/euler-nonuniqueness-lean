import EulerLean.Patch.MaterialAdjacentLineFromTags
import EulerLean.Patch.LiteralUpperGradientMaterialMeans
import EulerLean.Patch.WeightedUpperGradientEnvelope
import EulerLean.Patch.MaterialMeanWeightedGradients

/-! The signed upper gradient in receiver time, at the two material
means. The frozen signed reference has the original donor rotation and
nominal separation. The polynomial and line costs are measured against
the same effective rate on the same stopped physical histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialUpperGradientIntegral
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CurrentWeightedDifferenceIntegral
open SourceNormalizationJetsC1 CorrectedEnergyStatic ReceiverCoefficient
open ActivatedDeepGradientTails MatchedOutgoingNeutralEnvelopes MatchedOutgoingPhysicalGradient UpperGradientMaterialMeans
open PhysicalNeutralGradientTails HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- Physical derivative of the upper part of the velocity at its own
receiver mean, evaluated in the original time variable. -/
def derivative (q L : ℝ) (N k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) : Plane →L[ℝ] Plane :=
  fderiv ℝ (HierarchyNormalizedRemoteSplit.upper q L N k strength μ t)
    (SourceRigidResidual.mean (fun i => center (μ k i t)))

/-- Remainder of the whole signed comparison relative to the fixed
physical-zero line, divided by the receiver's nominal epsilon. -/
def fixedError (q L te : ℝ) (N k : ℕ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (θ s : ℝ) : ℝ :=
  let τ := tau q L k
  let t := time te τ s
  ‖τ • (derivative q L N k μ t-derivative q L N k μQ t) -
    epsilon q L k • ReceiverCoefficient.B (actualMoment u (timeRatio q L k) θ s)‖/epsilon q L k

private theorem mean_eq (μ : Fin 4 → ℝ → Plane → ℝ) (t : ℝ) :
    SourceMeanCenter.center μ t=SourceRigidResidual.mean (fun i => center (μ i t)) := by
  simp only [SourceMeanCenter.center,SourceMeanCenter.mean,ClusterCorrectedTransport.centers,
    SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
  exact inv_mul_eq_div _ _

theorem derivative_continuous {q L δ te S : ℝ} {N k : ℕ} (hk : k ≤ N)
    (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hte : 0 ≤ te) (hEnd : te+tau q L k*S ≤ 1)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {F Y : ℝ → Plane → Plane}
    (hf : Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t => canonicalVelocity (Ω t)) F Y)
    (hΩ : Flow.ExactTransportOn 1 Ω Ω₀ F) (h1 : MemLp Ω₀ 1 volume) (hTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (hTr : ∀ j, ∀ i, Flow.ExactTransportOn 1 (μ j i) (μ₀ j i) F)
    (hProps : ∀ j ≤ N, ∀ i, MemLp (μ₀ j i) 1 volume ∧ MemLp (μ₀ j i) ⊤ volume ∧
      (∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ₀ j i y) ∧ (∫ y : Plane, μ₀ j i y)=1 ∧
      HasCompactSupport (μ₀ j i) ∧ AEStronglyMeasurable (Function.uncurry (μ j i))
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod (volume : Measure Plane)))
    (hMacro : ∀ s ∈ Icc (0:ℝ) S, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 Ω (time te (tau q L k) s)+(R L j:Plane))
        (δ*R L j) → μ j i (time te (tau q L k) s) y=0) :
    ContinuousOn (fun s => derivative q L N k μ (time te (tau q L k) s)) (Icc (0:ℝ) S) := by
  let f := fun s => time te (tau q L k) s
  let Z := TransportedCanonicalReference.reference 1 Ω
  have hfc : Continuous f := by dsimp only [f,time]; fun_prop
  have ht : MapsTo f (Icc (0:ℝ) S) (Icc 0 1) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg (tau_pos q L k).le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 (tau_pos q L k).le)).trans hEnd⟩
  have hZ := (TransportedCanonicalReference.bounds (q:=3) zero_lt_one (by norm_num) hf hΩ h1 hTop le_rfl).1.continuous
  have hRows := CanonicalFourTagPairDynamicsC1.source_data zero_lt_one hf hΩ h1 hTop 1 (μ k) (μ₀ k) (hTr k)
    (fun i => (hProps k hk i).1) (fun i => (hProps k hk i).2.1) (fun i => (hProps k hk i).2.2.2.2.1)
    (fun i => (hProps k hk i).2.2.2.2.2)
  have hMean := (SourceMeanCenter.absolutelyContinuous_center (μ:=μ k) (fun i => (hRows.1 i).1)).continuousOn.mono Icc_subset_uIcc
  have hObs (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      SourceMeanCenter.center (μ k) (f s) ∈ Metric.closedBall (Z (f s)+(R L k:Plane)) (2*δ*R L k) := by
    apply Metric.closedBall_subset_closedBall (show δ*R L k ≤ 2*δ*R L k by nlinarith only [mul_nonneg hδ (R_pos L k).le])
    apply HierarchyRecenteredExteriorBallC1.mean_mem_closedBall (b:=ClusterCorrectedTransport.centers (μ k))
    intro i
    have hNow := IntervalClusterEnergy.transported_patch_properties zero_lt_one hf (hTr k i)
      (hProps k hk i).1 (hProps k hk i).2.1 (hProps k hk i).2.2.1 (hProps k hk i).2.2.2.1 (ht hs)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall hNow.1 hNow.2.1 hNow.2.2.1 hNow.2.2.2
      (mul_nonneg hδ (R_pos L k).le) (hMacro s hs k hk i)).2.2
  have hD := (PhysicalUpperGradientPath.continuous_upper (q:=q) (n:=k) (k:=k) le_rfl hL hδ hδmax hf strength μ μ₀
    (fun j _ i => hTr j i) (fun j hj i => (hProps j hj i).1) f hfc.continuousOn ht
    (fun s => Z (f s)) (fun s => SourceMeanCenter.center (μ k) (f s))
    (hZ.comp hfc).continuousOn (hMean.comp hfc.continuousOn ht) hObs hMacro).2
  simpa only [derivative,mean_eq] using hD

private theorem on_covered_time {q L E K Cp Cg Cgeometry CI CB C₀ te : ℝ} {N k : ℕ}
    {μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState} {θ s : ℝ} (hL : 0 < L)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (hExp : Expansion q L E K Cp Cg Cgeometry CI CB C₀ te N k μ μQ u θ (s/timeRatio q L k)) :
    fixedError q L te N k μ μQ u θ s ≤
      |gradientCoefficient K Cp Cg Cgeometry CI CB C₀| *(1+te/tau q L k+s)^6*errorSize q L E s k+
        MaterialLineQuadrupole.freezingError q L te k μ u θ s := by
  let τ := tau q L k
  let τD := tau q L (k+1)
  let r := timeRatio q L k
  let eps := epsilon q L k
  let t := time te τ s
  let G := τ • (derivative q L N k μ t-derivative q L N k μQ t)
  let moving := MaterialLineQuadrupole.moving q L te k μ u θ s
  let fixed := eps • ReceiverCoefficient.B (actualMoment u r θ s)
  let C := gradientCoefficient K Cp Cg Cgeometry CI CB C₀
  let P := (1+te/τ+s)^6
  have hε : 0 < eps := epsilon_pos hL q k
  have hr : 0 < r := timeRatio_pos q L k
  have hrs : timeRatio q L k*(s/timeRatio q L k)=s := mul_div_cancel₀ _ hr.ne'
  have hTime : time te τD (s/timeRatio q L k)=t := by
    dsimp only [t,time,τ,τD,timeRatio]
    field_simp [(tau_pos q L k).ne',(tau_pos q L (k+1)).ne']
  dsimp only [Expansion] at hExp
  rw [hrs,hTime] at hExp
  obtain ⟨_,_,_,_,rem,hEq,hRem⟩ := hExp
  change G=moving+rem at hEq
  change ‖rem‖ ≤ C*eps*P*errorSize q L E s k at hRem
  have hεPay : ‖G-moving‖/eps ≤ C*P*errorSize q L E s k := by
    rw [hEq,add_sub_cancel_left]
    exact (div_le_iff₀ hε).mpr (hRem.trans_eq (by ring))
  have hr0 := timeRatio_pos q L k
  have hσ := sigma_pos q L k
  have hγ := Gamma_pos q L k
  have hγD := Gamma_pos q L (k+1)
  have hd := D_pos hL q k
  have hG0 := Real.rpow_nonneg (radialRatio_pos L (k+1)).le (2*nu q)
  have hH := Real.rpow_nonneg (radialRatio_pos L k).le (nu q-3)
  have hh := Real.rpow_nonneg (h_pos L).le (beta q)
  have hτ := tau_pos q L k
  have hc : 0 ≤ errorSize q L E s k := by dsimp only [errorSize]; positivity
  change ‖G-fixed‖/eps ≤ |C| *P*errorSize q L E s k+‖moving-fixed‖/eps
  apply (div_le_div_of_nonneg_right (norm_sub_le_norm_sub_add_norm_sub G moving fixed) hε.le).trans
  rw [add_div]
  exact add_le_add (hεPay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by dsimp only [P]; positivity)) hc)) le_rfl

/-- On every subinterval of a covered outgoing section, integrate the
difference of the actual upper gradients about the nominal signed tensor.
Both coefficients are chosen before the finite hierarchy and its clocks. -/
theorem on_stage {lam : ℝ} (hlam : 0 < lam) :
    ∃ Wg > 0, ∃ Wm > 0, ∀ {q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg CQ K E a₀ C₀ : ℝ}
    {N k : ℕ} {hq₀ : 1 < q}, k+1 ≤ N → 0 < T → T ≤ 1 → 3 ≤ q → Real.log 8 ≤ L → Real.log 2 ≤ 3*alpha q*L →
    0 < δ → δ ≤ 1/64 → 136*h L^beta q < δ → 0 < ap → h L/4 ≤ δ → 0 ≤ ta → 0 ≤ sout → 0 < S →
    time ta (tau q L (k+1)) sout+tau q L (k+1)*S ≤ T → 16 ≤ K → 0 ≤ Cp → 0 ≤ Cg →
    (eta q L (k+1))^2 ≤ E → E ≤ 1 → ∀ (p : Parameters q L B N) (u : ℝ → VortexState), a₀ < 0 → 0 ≤ C₀ →
    TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
    ∀ {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)},
    QuietData q L B δ rn CQ N eQ p →
    ∀ {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
    TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e → ∀ ψ θ : ℝ,
    let n := k+1
    let te := time ta (tau q L n) sout
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    let Ω := (e ψ).vorticity
    PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rp Cp Cg K N k Ω μ u ta sout S E (Circle.exp θ) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y=0) →
    ∀ Tg > 0, Tg ≤ T → ∀ radius : ℕ → ℝ, (∀ j ∈ Icc k n, ap ≤ radius j ∧ radius j ≤ 1) →
    (∀ t ∈ Icc (0:ℝ) Tg, ∀ j ∈ Icc k n, ∀ i l : Fin 4, i ≠ l →
      radius j*d q L j ≤ ‖center (μ j i t)-center (μ j l t)‖) →
    (∀ t ∈ Icc (0:ℝ) Tg, ∀ j ∈ Icc k n, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (μ j i t)) (radius j*d q L j/32) → μ j i t x=0) →
    ActivatedCoverage q L δ Ctail K te (te+tau q L n*S) N k Ω μ →
    (∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t N k μQ) →
    ∀ U ≥ 0, U ≤ timeRatio q L k*S → te+tau q L k*U ≤ Tg → ∀ b : ℝ → ℝ, IntegrableOn b (Icc 0 U) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ b s) →
    let C := gradientCoefficient K Cp Cg Cgeometry (impulseCoefficient Ctail K) (costCoefficient Ctail K) C₀
    let Cline := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    let s₀ := te/tau q L k
    WeightedPhysicalGradientTails.Weighted b (fixedError q L te N k μ μQ u θ) U
      (Wg* |C| *(1+s₀)^6*WeightedUpperGradientEnvelope.cost q L E k+
        Wm*Cline*(C₀+4)*(1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹)) := by
  obtain ⟨Wg,hWg,hGcost⟩ := WeightedUpperGradientEnvelope.bound hlam
  obtain ⟨Wm,hWm,hMcost⟩ := MaterialAdjacentLineFromTags.weighted_on_history hlam
  refine ⟨Wg,hWg,Wm,hWm,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg CQ K E a₀ C₀ N k hq₀ hk hT hT1 hq hL hScale
    hδ hδmax hSmall hap hMargin hta hsout hS hEnd hK hCp hCg hE hE1 p u ha hC₀ hSource eQ hQ e he ψ θ
  dsimp only
  intro hStage hMacro Tg hTg hTgT radius hRadius hSep hCore hCover hQuiet U hU hUs hEndG b hb hRate
  let τ := tau q L k
  let τD := tau q L (k+1)
  let te := time ta τD sout
  let r := timeRatio q L k
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μ₀Q := QuietHierarchyInitialCarrier.initialTag q L B p
  let Ω := (e ψ).vorticity
  let ΩQ := (eQ p).vorticity
  let ZQ := TransportedCanonicalReference.reference 1 ΩQ
  let f := fun s => time te τ s
  let eps := epsilon q L k
  let s₀ := te/τ
  let C := gradientCoefficient K Cp Cg Cgeometry (impulseCoefficient Ctail K) (costCoefficient Ctail K) C₀
  let g := fixedError q L te N k μ μQ u θ
  let gG := fun s => |C| *(1+s₀+s)^6*errorSize q L E s k
  let gM := MaterialLineQuadrupole.freezingError q L te k μ u θ
  let w := weight b
  have hτ : 0 < τ := tau_pos q L k
  have hr : 0 < r := timeRatio_pos q L k
  have hkN := (Nat.le_succ k).trans hk
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
  have hs₀ : 0 ≤ s₀ := div_nonneg hte hτ.le
  have hE0 := (sq_nonneg _).trans hE
  have hL0 := L_pos_of_log_eight_le hL
  have hEndR : te+τ*U ≤ T := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hUs hτ.le)).trans ?_
    have hClock : τ*(r*S)=τD*S := by rw [←mul_assoc]; congr 1; exact mul_div_cancel₀ _ hτ.ne'
    rw [hClock]
    exact hEnd
  have ht : MapsTo f (Icc (0:ℝ) U) (Icc 0 T) := fun s hs =>
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEndR⟩
  have ht1 : MapsTo f (Icc (0:ℝ) U) (Icc 0 1) := fun s hs => ⟨(ht hs).1,(ht hs).2.trans hT1⟩
  obtain ⟨hFT,hΩT,hTOne,hTTop,_,hTrT,hPropsT,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT hT1 hFT hΩT hTOne hTTop
  have hDT := derivative_continuous hkN hL hδ.le hδmax hte (hEndR.trans hT1) hFT hΩT hTOne hTTop μ _
    hTrT hPropsT (fun s hs j hj i => by rw [←hRef (f s) (ht hs)]; exact hMacro _ (ht hs) j hj i)
  obtain ⟨hFQ,hΩQ,hQOne,hQTop,_,hTrQ,hPropsQ,_⟩ := QuietHierarchyFiniteTagDataC1.properties
    hQ.2.1 hQ.2.2.2.2.2.2.2.2.1 p
  have hMacroQ (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (ZQ (f s)+(R L j:Plane)) (δ*R L j) → μQ j i (f s) y=0 := by
    have hMat := CanonicalQuietStopMonitorsC1.properties zero_lt_one (d_pos q L j) hFQ hΩQ hQOne hQTop
      (μQ j) (μ₀Q j) (hTrQ j) (fun i => (hPropsQ j hj i).1) (fun i => (hPropsQ j hj i).2.1)
      (fun i => (hPropsQ j hj i).2.2.1) (fun i => (hPropsQ j hj i).2.2.2.1)
      (fun i => (hPropsQ j hj i).2.2.2.2.1) (fun i => (hPropsQ j hj i).2.2.2.2.2) (R L j:Plane)
    exact (hMat.2.2.2.2.2.1 (f s) (ht1 hs) _ (mul_nonneg hδ.le (R_pos L j).le)).mp
      (hQ.2.2.2.2.2.2.2.2.2.2 _ (ht1 hs) ⟨j,Nat.lt_succ_of_le hj⟩).2.2.1.le i
  have hDQ := derivative_continuous hkN hL hδ.le hδmax hte (hEndR.trans hT1)
    hFQ hΩQ hQOne hQTop μQ μ₀Q hTrQ hPropsQ hMacroQ
  have hMoment := MaterialLineQuadrupole.moment_continuous (S:=U) ha hr hSource θ
  have hFixed : ContinuousOn (fun s => ReceiverCoefficient.B (actualMoment u r θ s)) (Icc (0:ℝ) U) := by
    simp_rw [B_eq_antiLinear]
    exact KernelGradientCancellation.continuous_antiLinear.comp_continuousOn
      (((hMoment.clm_apply continuousOn_const).add ((hMoment.clm_apply continuousOn_const).const_mul Complex.I)).star.const_mul (-3*Complex.I))
  have hg : ContinuousOn g (Icc (0:ℝ) U) :=
    (((hDT.sub hDQ).const_smul τ).sub (hFixed.const_smul eps)).norm.div_const eps
  obtain ⟨hgG,_,hwG,hGb⟩ := hGcost (C:=C) k hq hL0 hE0 hs₀ hU b hb hRate
  have hTg1 := hTgT.trans hT1
  have hRefG := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hTg hTg1 hFT hΩT hTOne hTTop
  have hMacroG (t : ℝ) (htg : t ∈ Icc (0:ℝ) Tg) (j : ℕ) (hj : j ≤ N) (i : Fin 4) :
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall
        (TransportedCanonicalReference.reference Tg Ω t+(R L j:Plane)) (δ*R L j) → μ j i t y=0 := by
    have htt : t ∈ Icc (0:ℝ) T := ⟨htg.1,htg.2.trans hTgT⟩
    rw [hRefG t htg,←hRef t htt]
    exact hMacro t htt j hj i
  obtain ⟨_,hwM,hMb⟩ := hMcost hk hTg hTg1 hq hL hScale hδ hδmax hap hMargin hte hU hEndG
    p u ha hC₀ hSource he ψ hMacroG radius hRadius hSep hCore θ b hb hRate
  obtain ⟨_,_,hW⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  have hwC := (hW (s0:=0) (r:=0) hU le_rfl le_rfl zero_le_one b hb hRate).1
  have hwg : IntegrableOn (fun s => w s*g s) (Icc 0 U) := (hwC.mul hg).integrableOn_compact isCompact_Icc
  have hExp := CoveredUpperGradientMaterialMeans.on_interval hk hT hT1 hq hL hScale hδ hδmax hSmall hta hsout hS hEnd
    hK hCp hCg hE hE1 p u ha hSource he ψ θ μQ hQuiet hStage hMacro hCover
  have hBig (s : ℝ) (hs : s ∈ Icc (0:ℝ) U) : w s*g s ≤ w s*gG s+w s*gM s := by
    have hvs : s/r ∈ Icc (0:ℝ) S := ⟨div_nonneg hs.1 hr.le,(div_le_iff₀ hr).mpr
      ((hs.2.trans hUs).trans_eq (mul_comm _ _))⟩
    have hPoint := on_covered_time hL0 hE0 hs.1 (hExp (s/r) hvs)
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left hPoint (show 0 ≤ w s from (Real.exp_pos _).le)
  have hgwise : IntervalIntegrable (fun s => w s*gG s) volume 0 U := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hwG
  have hmwise : IntervalIntegrable (fun s => w s*gM s) volume 0 U := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hwM
  have hInt := intervalIntegral.integral_mono_on hU ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hwg)
    (hgwise.add hmwise) hBig
  rw [intervalIntegral.integral_add hgwise hmwise] at hInt
  exact ⟨hg,hg.integrableOn_compact isCompact_Icc,hwg,hInt.trans (add_le_add hGb hMb)⟩

end EulerLean.Patch.MaterialUpperGradientIntegral
