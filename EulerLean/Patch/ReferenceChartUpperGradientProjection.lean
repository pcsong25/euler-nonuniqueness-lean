import EulerLean.Patch.MaterialUpperGradientIntegral
import EulerLean.Patch.PhysicalUpperExpandingProjectionC1

/-! The signed expanding projection at the rigid reference chart. The
reference phase is phi0-s and the donor's physical-zero rotation is theta.
All physical histories below keep their original clocks and means. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceChartUpperGradientProjection
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField Scales
open CurrentWeightedDifferenceIntegral SourceNormalizationJetsC1 CorrectedEnergyStatic ReceiverCoefficient
open PhysicalUpperExpandingProjectionC1 RemoteGradient
open ActivatedDeepGradientTails MatchedOutgoingNeutralEnvelopes MatchedOutgoingPhysicalGradient UpperGradientMaterialMeans
open PhysicalNeutralGradientTails HierarchyQuietSelectedTriggeredInitializationC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- The rigid receiver rotates backwards in receiver time. -/
def reference (φ₀ s : ℝ) : FullChartSmooth.Parameters := ((1,0,0),(φ₀-s,0))

private theorem reference_box (φ₀ s : ℝ) : (reference φ₀ s).1 ∈ smallSaddleBox := by
  norm_num [reference,smallSaddleBox]

/-- Exact signed model; the phase is fixed at physical time zero. -/
theorem rigid_model (u : ℝ → VortexState) (r θ φ₀ s : ℝ) :
    affineU (reference φ₀ s) (B (actualMoment u r θ s)) =
      actualForcing u r (θ+φ₀+Real.pi/4) s := by
  have h := (PhysicalUpperExpandingProjectionC1.reference_model u r θ (φ₀-s) s 1 1
    (z:=(1:Plane)) one_ne_zero).1
  have hB : thirdContraction (1:Plane) (actualMoment u r θ s)=B (actualMoment u r θ s) := rfl
  simp only [norm_one,one_pow,one_div,inv_one,one_smul,Complex.arg_one,mul_zero,sub_zero,one_mul] at h
  rw [hB] at h
  rw [show θ+(φ₀-s)+Real.pi/4+s=θ+φ₀+Real.pi/4 by ring] at h
  exact h

private theorem affine_sub (p : FullChartSmooth.Parameters) (G H : Plane →L[ℝ] Plane) :
    affineU p (G-H)=affineU p G-affineU p H :=
  congrArg (fun y : SourceShapeProjection.Shape => y.2.1)
    (SourceShapeProjection.projected_sub p (fun x => G x) (fun x => H x))

private theorem affine_smul (p : FullChartSmooth.Parameters) (a : ℝ) (G : Plane →L[ℝ] Plane) :
    affineU p (a • G)=a*affineU p G := by
  exact congrArg (fun y : SourceShapeProjection.Shape => y.2.1)
    (SourceShapeProjection.projected_smul p a (fun x => G x))

/-- One operator bound is valid at every real receiver angle. -/
theorem exists_bound : ∃ C > 0, ∀ (φ₀ s : ℝ) (G : Plane →L[ℝ] Plane),
    |affineU (reference φ₀ s) G| ≤ C*‖G‖ := by
  obtain ⟨C,hC,hBound⟩ := SourceShapeProjection.exists_bound
  refine ⟨C,hC,?_⟩
  intro φ₀ s G
  let p := reference φ₀ s
  have hξ : ‖p.2.2‖ ≤ 1/16 := by norm_num [p,reference]
  have hD (H : Plane →L[ℝ] Plane) (x : Plane) (_ : x ∈ Metric.closedBall (0:Plane) 2) :
      DifferentiableAt ℝ (fun z => H z) x := H.differentiableAt
  have hN (H : Plane →L[ℝ] Plane) (x : Plane) (_ : x ∈ Metric.closedBall (0:Plane) 2) :
      ‖fderiv ℝ (fun z => H z) x‖ ≤ ‖H‖ := by rw [H.hasFDerivAt.fderiv]
  have hFun : ((fun z : Plane => G z)-(fun _ => 0))=(fun z => G z) := by funext z; simp
  have hh := hBound p p (fun z => G z) (fun _ => 0) ‖G‖ ‖G‖
    (reference_box φ₀ s) (reference_box φ₀ s) hξ hξ (hD G) (hN G)
    (by rw [hFun]; exact hD G)
    (by rw [hFun]; exact hN G)
  have hz := SourceShapeProjection.projected_constant p (0:Plane)
  have hu : |(SourceShapeProjection.projected p (fun z => G z)).2.1| ≤
      ‖SourceShapeProjection.projected p (fun z => G z)‖ :=
    by simpa only [Real.norm_eq_abs] using (norm_fst_le _).trans (norm_snd_le (SourceShapeProjection.projected p (fun z => G z)))
  simp only [hz,sub_zero,sub_self,norm_zero,mul_zero,zero_add] at hh
  simpa only [affineU] using hu.trans hh

/-- Continuity comes from the actual smooth chart differential. -/
theorem continuous_projection {J : Set ℝ} (φ₀ : ℝ) {G : ℝ → Plane →L[ℝ] Plane}
    (hG : ContinuousOn G J) : ContinuousOn (fun s => affineU (reference φ₀ s) (G s)) J := by
  obtain ⟨Cf,hCf,hShape⟩ := SourceShapeProjection.exists_shape_derivative_bound
  have hp : Continuous (reference φ₀) := by unfold reference; fun_prop
  have hDom (s : ℝ) : reference φ₀ s ∈ FullChartSmooth.domain :=
    ⟨smallSaddleBox_subset_inverseSaddleDomain (reference_box φ₀ s),mem_univ _⟩
  have hInv : Continuous (fun s => inverseTuple (reference φ₀ s)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (contDiffAt_inverseTuple _ (hDom s)).continuousAt.comp hp.continuousAt
  have hJ : Continuous (fun s => SourceShapeProjection.jacobian (reference φ₀ s)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hξ : ‖(reference φ₀ s).2.2‖ ≤ 1/16 := by norm_num [reference]
    have hF : ContinuousAt (fderiv ℝ SourceShapeProjection.shapeMap) (inverseTuple (reference φ₀ s)) :=
      ((hShape _ (reference_box φ₀ s) hξ).1.fderiv_right
        (m:=1) (WithTop.coe_le_coe.mpr le_top)).continuousAt
    exact ContinuousAt.comp (f:=fun t : ℝ => inverseTuple (reference φ₀ t)) hF (hInv.continuousAt (x:=s))
  have hConfig : Continuous (fun s => inverseConfiguration (reference φ₀ s)) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    exact (contDiffAt_inverseConfiguration _ (hDom s)).continuousAt.comp hp.continuousAt
  have hEval : ContinuousOn (fun s => fun i => G s (inverseConfiguration (reference φ₀ s) i)) J :=
    continuousOn_pi.mpr (fun i => hG.clm_apply ((continuous_apply i).comp hConfig).continuousOn)
  have hAxes := CenteredChart.axesCLM.continuous.comp_continuousOn hEval
  exact (hJ.continuousOn.clm_apply hAxes).snd.fst

/-- Actual projected physical upper gradient at its own material mean. -/
def contribution (q L te : ℝ) (N k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (φ₀ s : ℝ) : ℝ :=
  affineU (reference φ₀ s) (tau q L k • MaterialUpperGradientIntegral.derivative q L N k μ (time te (tau q L k) s))

/-- Absolute signed contribution error, normalized by the actual epsilon. -/
def error (q L te : ℝ) (N k : ℕ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (θ φ₀ s : ℝ) : ℝ :=
  |contribution q L te N k μ φ₀ s-contribution q L te N k μQ φ₀ s-
    epsilon q L k*actualForcing u (timeRatio q L k) (θ+φ₀+Real.pi/4) s|/epsilon q L k

private theorem error_eq (q L te : ℝ) (N k : ℕ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (θ φ₀ s : ℝ) :
    error q L te N k μ μQ u θ φ₀ s =
      |affineU (reference φ₀ s) (tau q L k •
        (MaterialUpperGradientIntegral.derivative q L N k μ (time te (tau q L k) s)-
          MaterialUpperGradientIntegral.derivative q L N k μQ (time te (tau q L k) s))-
        epsilon q L k • B (actualMoment u (timeRatio q L k) θ s))|/epsilon q L k := by
  rw [affine_sub]
  simp only [affine_smul,rigid_model,affine_sub,contribution,error,mul_sub]

/-- The actual scalar error inherits every weighted operator budget. -/
theorem weighted_transfer {lam q L te U budget C : ℝ} {N k : ℕ}
    (hlam : 0 < lam) (hL : 0 < L) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hBound : ∀ (φ₀ s : ℝ) (G : Plane →L[ℝ] Plane), |affineU (reference φ₀ s) G| ≤ C*‖G‖)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ φ₀ : ℝ)
    (hDT : ContinuousOn (fun s => MaterialUpperGradientIntegral.derivative q L N k μ (time te (tau q L k) s)) (Icc (0:ℝ) U))
    (hDQ : ContinuousOn (fun s => MaterialUpperGradientIntegral.derivative q L N k μQ (time te (tau q L k) s)) (Icc (0:ℝ) U))
    (hM : ContinuousOn (actualMoment u (timeRatio q L k) θ) (Icc (0:ℝ) U))
    (b : ℝ → ℝ) (hb : IntegrableOn b (Icc 0 U))
    (hRate : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ b s)
    (hW : WeightedPhysicalGradientTails.Weighted b (MaterialUpperGradientIntegral.fixedError q L te N k μ μQ u θ) U budget) :
    ContinuousOn (contribution q L te N k μ φ₀) (Icc (0:ℝ) U) ∧
    ContinuousOn (contribution q L te N k μQ φ₀) (Icc (0:ℝ) U) ∧
    IntegrableOn (contribution q L te N k μ φ₀) (Icc 0 U) ∧
    IntegrableOn (contribution q L te N k μQ φ₀) (Icc 0 U) ∧
    WeightedPhysicalGradientTails.Weighted b (error q L te N k μ μQ u θ φ₀) U (C*budget) := by
  have hε := epsilon_pos hL q k
  have hCT := continuous_projection φ₀ (hDT.const_smul (tau q L k))
  have hCQ := continuous_projection φ₀ (hDQ.const_smul (tau q L k))
  have hB : ContinuousOn (fun s => B (actualMoment u (timeRatio q L k) θ s)) (Icc (0:ℝ) U) := by
    simp_rw [B_eq_antiLinear]
    exact KernelGradientCancellation.continuous_antiLinear.comp_continuousOn
      (((hM.clm_apply continuousOn_const).add ((hM.clm_apply continuousOn_const).const_mul Complex.I)).star.const_mul (-3*Complex.I))
  have hRem := ((hDT.sub hDQ).const_smul (tau q L k)).sub (hB.const_smul (epsilon q L k))
  have hErr : ContinuousOn (error q L te N k μ μQ u θ φ₀) (Icc (0:ℝ) U) := by
    have he : error q L te N k μ μQ u θ φ₀ = fun s =>
        |affineU (reference φ₀ s) (tau q L k •
          (MaterialUpperGradientIntegral.derivative q L N k μ (time te (tau q L k) s)-
            MaterialUpperGradientIntegral.derivative q L N k μQ (time te (tau q L k) s))-
          epsilon q L k • B (actualMoment u (timeRatio q L k) θ s))|/epsilon q L k :=
      funext (error_eq q L te N k μ μQ u θ φ₀)
    rw [he]
    exact (continuous_projection φ₀ hRem).abs.div_const _
  obtain ⟨_,_,hWeights⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  have hw := (hWeights (s0:=0) (r:=0) hU le_rfl le_rfl zero_le_one b hb hRate).1
  have hwi : IntegrableOn (fun s => weight b s*error q L te N k μ μQ u θ φ₀ s) (Icc 0 U) :=
    (hw.mul hErr).integrableOn_compact isCompact_Icc
  have hPoint (s : ℝ) (_hs : s ∈ Icc (0:ℝ) U) :
      weight b s*error q L te N k μ μQ u θ φ₀ s ≤
        C*(weight b s*MaterialUpperGradientIntegral.fixedError q L te N k μ μQ u θ s) := by
    rw [error_eq]
    have hh := div_le_div_of_nonneg_right (hBound φ₀ s (tau q L k •
        (MaterialUpperGradientIntegral.derivative q L N k μ (time te (tau q L k) s)-
          MaterialUpperGradientIntegral.derivative q L N k μQ (time te (tau q L k) s))-
        epsilon q L k • B (actualMoment u (timeRatio q L k) θ s))) hε.le
    have he : C*‖tau q L k •
        (MaterialUpperGradientIntegral.derivative q L N k μ (time te (tau q L k) s)-
          MaterialUpperGradientIntegral.derivative q L N k μQ (time te (tau q L k) s))-
        epsilon q L k • B (actualMoment u (timeRatio q L k) θ s)‖/epsilon q L k =
      C*MaterialUpperGradientIntegral.fixedError q L te N k μ μQ u θ s := by
      dsimp only [MaterialUpperGradientIntegral.fixedError]
      ring
    exact (mul_le_mul_of_nonneg_left (hh.trans_eq he) (Real.exp_pos _).le).trans_eq (by dsimp only [weight]; ring)
  have hInt := intervalIntegral.integral_mono_on hU
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hwi)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hW.2.2.1).const_mul C) hPoint
  rw [intervalIntegral.integral_const_mul] at hInt
  exact ⟨hCT,hCQ,hCT.integrableOn_compact isCompact_Icc,hCQ.integrableOn_compact isCompact_Icc,
    hErr,hErr.integrableOn_compact isCompact_Icc,hwi,hInt.trans (mul_le_mul_of_nonneg_left hW.2.2.2 hC)⟩

/-- The complete ordinary stopped physical hypotheses produce actual continuous,
integrable projected gradients and their signed weighted error at every phase. -/
theorem on_stage {lam : ℝ} (hlam : 0 < lam) :
    ∃ Cproj > 0, ∃ Wg > 0, ∃ Wm > 0, ∀ {q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg CQ K E a₀ C₀ : ℝ}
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
    ∀ φ₀ : ℝ,
    ContinuousOn (contribution q L te N k μ φ₀) (Icc (0:ℝ) U) ∧
    ContinuousOn (contribution q L te N k μQ φ₀) (Icc (0:ℝ) U) ∧
    IntegrableOn (contribution q L te N k μ φ₀) (Icc 0 U) ∧
    IntegrableOn (contribution q L te N k μQ φ₀) (Icc 0 U) ∧
    WeightedPhysicalGradientTails.Weighted b (error q L te N k μ μQ u θ φ₀) U
      (Cproj*(Wg* |C| *(1+s₀)^6*WeightedUpperGradientEnvelope.cost q L E k+
        Wm*Cline*(C₀+4)*(1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹))) := by
  obtain ⟨Cproj,hCproj,hProj⟩ := exists_bound
  obtain ⟨Wg,hWg,Wm,hWm,hParent⟩ := MaterialUpperGradientIntegral.on_stage hlam
  refine ⟨Cproj,hCproj,Wg,hWg,Wm,hWm,?_⟩
  intro q L B T δ ta sout S Tplus Cgeometry Ctail rn ap Rp Cp Cg CQ K E a₀ C₀ N k hq₀ hk hT hT1 hq hL hScale
    hδ hδmax hSmall hap hMargin hta hsout hS hEnd hK hCp hCg hE hE1 p u ha hC₀ hSource eQ hQ e he ψ θ
  dsimp only
  intro hStage hMacro Tg hTg hTgT radius hRadius hSep hCore hCover hQuiet U hU hUs hEndG b hb hRate φ₀
  have hW := hParent hk hT hT1 hq hL hScale hδ hδmax hSmall hap hMargin hta hsout hS hEnd
    hK hCp hCg hE hE1 p u ha hC₀ hSource hQ he ψ θ hStage hMacro Tg hTg hTgT radius hRadius hSep hCore
    hCover hQuiet U hU hUs hEndG b hb hRate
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
  have hτ : 0 < τ := tau_pos q L k
  have hr : 0 < r := timeRatio_pos q L k
  have hkN := (Nat.le_succ k).trans hk
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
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
  have hDT := MaterialUpperGradientIntegral.derivative_continuous hkN hL hδ.le hδmax hte (hEndR.trans hT1) hFT hΩT hTOne hTTop μ _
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
  have hDQ := MaterialUpperGradientIntegral.derivative_continuous hkN hL hδ.le hδmax hte (hEndR.trans hT1)
    hFQ hΩQ hQOne hQTop μQ μ₀Q hTrQ hPropsQ hMacroQ
  have hMoment := MaterialLineQuadrupole.moment_continuous (S:=U) ha hr hSource θ
  exact weighted_transfer hlam (L_pos_of_log_eight_le hL) hU hCproj.le hProj μ μQ u θ φ₀ hDT hDQ hMoment b hb hRate hW

end EulerLean.Patch.ReferenceChartUpperGradientProjection
