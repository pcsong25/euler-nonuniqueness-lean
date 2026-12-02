import EulerLean.Patch.MatchedOutgoingPhysicalGradient
import EulerLean.Patch.PhysicalNeutralGradientTails

/-! Actual signed upper-field difference, printed pp.40–45.
The triggered donor and deeper tail are split at the same finite cutoff.
The quiet derivative is evaluated at its OWN observation point. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.PhysicalTriggeredQuietUpperDifference
open Set MeasureTheory Euler Vortex ConfigurationField CorrectedEnergyStatic
open SourceNormalizationJetsC1 KernelGradient RemoteGradient
open MatchedOutgoingPhysicalGradient PhysicalNeutralGradientTails
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

private theorem canonical_cluster_one_three (w : Fin 4 → ℝ) (μ : Fin 4 → Plane → ℝ)
    (h1 : ∀ i, MemLp (μ i) 1 volume) (h3 : ∀ i, MemLp (μ i) 3 volume) (x : Plane) :
    (∀ i, Integrable (fun y : Plane => w i • (μ i y • kernel (x-y))) volume) ∧
    canonicalVelocity (ClusterEnergy.vorticity w μ) x =
      ∑ i, w i • canonicalVelocity (μ i) x := by
  have hRows (i : Fin 4) : Integrable (fun y : Plane => w i • (μ i y • kernel (x-y))) volume :=
    (integrable_vorticity_smul_kernel (h1 i) (h3 i) x).smul (w i)
  refine ⟨hRows,?_⟩
  have heq : (fun y : Plane => ClusterEnergy.vorticity w μ y • kernel (x-y)) =
      fun y => ∑ i, w i • (μ i y • kernel (x-y)) := by
    funext y
    simp only [ClusterEnergy.vorticity, Finset.sum_smul, smul_smul]
  unfold canonicalVelocity
  rw [heq, integral_finsetSum _ (fun i _ => hRows i)]
  simp only [integral_smul]

private theorem upper_adjacent_split {q L : ℝ} {N n : ℕ} (hn : n+1 ≤ N)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ)
    (h1 : ∀ i, MemLp (μ (n+1) i t) 1 volume)
    (h3 : ∀ i, MemLp (μ (n+1) i t) 3 volume) :
    HierarchyNormalizedRemoteSplit.upper q L N n strength μ t =
      canonicalVelocity (ClusterEnergy.vorticity (fun i => Scales.Gamma q L (n+1)*strength i)
        (fun i => μ (n+1) i t)) +
      HierarchyNormalizedRemoteSplit.upper q L N (n+1) strength μ t := by
  funext x
  have hCanon := (canonical_cluster_one_three
    (fun i => Scales.Gamma q L (n+1)*strength i) (fun i => μ (n+1) i t) h1 h3 x).2
  simp only [Pi.add_apply]
  dsimp only [HierarchyNormalizedRemoteSplit.upper]
  rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hn)]
  rw [hCanon]
  rfl

/-- The source L1/3 rows come from the same original tagged finite family. -/
theorem triggered_donor_rows {q L B : ℝ} {N n : ℕ} {hq₀ : 1 < q}
    (p : Parameters q L B N) (u₀ : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p u₀ ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p u₀ e) (ψ : ℝ)
    (hn : n+1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p u₀ e ψ
    ∀ i, MemLp (μ (n+1) i t) 1 volume ∧ MemLp (μ (n+1) i t) 3 volume := by
  dsimp only
  obtain ⟨hFlow,_,_,_,_,hTags,hProps,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p u₀ he ψ
  intro i
  have hNow := IntervalClusterEnergy.transported_patch_properties (by norm_num : (0 : ℝ) < 1)
    hFlow (hTags (n+1) i) (hProps (n+1) hn i).1 (hProps (n+1) hn i).2.1
    (hProps (n+1) hn i).2.2.1 (hProps (n+1) hn i).2.2.2.1 ht
  refine ⟨hNow.1,?_⟩
  simpa using Flow.RegularFlowStrongTransport.memLp_of_one_top
    hNow.1 hNow.2.1 (by norm_num : (1 : ℝ) ≤ 3)

/-- The full physical upper derivative difference retains the SIGNED model
quadrupole and explicit adjacent/deep/quiet addends. This does not move the
exterior expansion pole or infer existence/coverage of the supplied stage. -/
theorem signed_difference_at_closed_stage
    {T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K ta sout S E CI CB : ℝ}
    {N n : ℕ} (hn : n+1 ≤ N) (hL : Real.log 8 ≤ L)
    {Ω : ℝ → Plane → ℝ} {μT μQ : ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {rot : Circle}
    (hStage : PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K
      N n Ω μT u ta sout S E rot)
    (v : ℝ) (hv : v ∈ Icc (0 : ℝ) S) (XT XQ : Plane) :
    let τD := Scales.tau q L (n+1)
    let τR := Scales.tau q L n
    let te := time ta τD sout
    let t := time te τD v
    let dR := Scales.d q L n
    let σ := Scales.sigma q L n
    let γ := Scales.Gamma q L (n+1)/Scales.Gamma q L n
    let r := Scales.timeRatio q L n
    let ε := Scales.epsilon q L n
    let Z := TransportedCanonicalReference.reference T Ω
    let cExt := CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L (n+1)) (μT (n+1)) te
    let z := dR⁻¹ • XT-dR⁻¹ • cExt t
    let D := ‖z‖
    let V := canonicalVelocity (ClusterEnergy.vorticity (fun i => Scales.Gamma q L (n+1)*strength i)
      (fun i => μT (n+1) i t))
    let UT := HierarchyNormalizedRemoteSplit.upper q L N n strength μT t
    let UD := HierarchyNormalizedRemoteSplit.upper q L N (n+1) strength μT t
    let UQ := HierarchyNormalizedRemoteSplit.upper q L N n strength μQ t
    let Q := thirdContraction z (γ^2 • ReceiverCoefficient.actualMoment u r (Complex.arg (rot : Plane)) (r*v))
    let Cmom := (6*K+10)*Cgrow+2*Cpair
    let Cabs := 19200*K^2+2048*Cpair*(5*K+1)
    let s := r*v
    let age := t/τR
    let rem := Cabs*(σ+(γ/σ)*s)/D*((r+s)+r*(Scales.eta q L (n+1))^2)
    let mom := 6*Cmom*(E*(r+s)+320*(τR*Scales.h L^Scales.beta q)*(r*s+s^2))
    let imp := 1024*fullAgeConstant Cgeometry K*Real.exp 64*(Scales.positionRatio q L n)^2*(r*age+age^2)
    let rDeep := Scales.tau q L (n+2)/τR
    let GDeep := Scales.radialRatio L (n+1)^(2*Scales.nu q)
    let HDeep := Scales.radialRatio L n^(Scales.nu q-3)*GDeep
    let ADeep := CI*(Scales.positionRatio q L n)^2*HDeep*(rDeep*age+age^2)
    let PDeep := CB*GDeep*(rDeep+age)
    let AQuiet := impulseConstant*(Scales.positionRatio q L n)^2*(r*age+age^2)
    let PQuiet := costConstant*r
    XT ∈ Metric.closedBall (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n) →
    XQ ∈ Metric.closedBall (SourceRigidResidual.mean (fun i => center (μQ n i t))) (2*dR) →
    (∀ i, MemLp (μT (n+1) i t) 1 volume) →
    (∀ i, MemLp (μT (n+1) i t) 3 volume) →
    DeepEstimate q L CI CB t N n μT XT → QuietEstimate q L t N n μQ →
      HasFDerivAt UT (fderiv ℝ V XT+fderiv ℝ UD XT) XT ∧
      HasFDerivAt UQ (fderiv ℝ UQ XQ) XQ ∧
      fderiv ℝ UT XT = fderiv ℝ V XT+fderiv ℝ UD XT ∧
      ‖τR • (fderiv ℝ UT XT-fderiv ℝ UQ XQ)-Q‖/ε ≤
        16*(rem+mom+imp)+(32*ADeep+192*PDeep)+(32*AQuiet+192*PQuiet) := by
  dsimp only
  intro hXT hXQ h1 h3 hDeep hQuiet
  obtain ⟨_,hV,_,_,_,_,hAdjacent⟩ := hStage.2.2 v hv XT hXT
  obtain ⟨hD,_,hDeepBound,_⟩ := hDeep
  obtain ⟨_,hQ,_,hQuietBound,_⟩ := hQuiet XQ hXQ
  have hSplit := upper_adjacent_split (q:=q) (L:=L) hn μT _ h1 h3
  have hUpper := hV.add hD
  rw [←hSplit] at hUpper
  refine ⟨hUpper,hQ,hUpper.fderiv,?_⟩
  let ε := Scales.epsilon q L n
  have hτ : 0 < Scales.tau q L n := Scales.tau_pos q L n
  have hε : 0 < ε := Scales.epsilon_pos (Scales.L_pos_of_log_eight_le hL) q n
  rw [hUpper.fderiv,smul_sub,smul_add]
  have hNorm (A B C Q : Plane →L[ℝ] Plane) :
      ‖(A+B-C)-Q‖ ≤ ‖A-Q‖+‖B‖+‖C‖ := by
    have hh : (A+B-C)-Q = ((A-Q)+B)-C := by abel
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  apply le_trans (div_le_div_of_nonneg_right (hNorm _ _ _ _) hε.le)
  simp only [add_div,norm_smul,Real.norm_eq_abs,abs_of_pos hτ]
  exact add_le_add (add_le_add hAdjacent hDeepBound) hQuietBound

end EulerLean.Patch.PhysicalTriggeredQuietUpperDifference
