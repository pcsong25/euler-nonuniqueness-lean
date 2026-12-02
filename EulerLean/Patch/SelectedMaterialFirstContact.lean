import EulerLean.Patch.MaterialSignedFirstContact

/-! Native first contact of the actual selected Euler families on
a covered outgoing window containing the logarithmic receiver clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedMaterialFirstContact
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open ActualReceiverCenteredPaths HierarchyQuietSelectedLowerCoordinateC1 MaterialReceiverSectionPhase ReceiverCoefficient
open SignedMoment CurrentWeightedDifferenceIntegral HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedRelativePhaseC1 HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedAngularPatchC1 HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedCoarseComparisonC1
open HierarchySourceCurrentWeightedDefectC1 (axes)
open OriginalReceiverStoppedCharts CorrectedEnergyStatic MatchedOutgoingPhysicalGradient ActivatedDeepGradientTails
open HierarchyQuietSelectedNeutralUpperC1 SelectedFineTriangularWeightedRemainderHelper WeightedWienerSpace ReceiverShootingPhaseInterval
open QuietHierarchyEulerParameterFamily (Parameters)
open ReceiverFineWeightedIntegral ReceiverMaterialSupremum HierarchyQuietSelectedAlignedMeanC1
open PresectionReceiverTail PresectionDonorCoverage MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open MaterialGrowthComparisonInputs ClusterCorrectedTransport
open scoped ENNReal Topology

open StoppedWeightedReceiverCrossing MaterialSignedFirstContact

/-- With the two original stage histories and geometric guards, a
scheduled window contains the first unit impulse or positive expanding
contact. Every phase is queried on the original angular family. -/
def OnFamily (q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched
    Cz Mr ent A Cstar hExit tol : ℝ) (N : ℕ) {hq₀ : 1 < q} (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    ∀ (ψ θ : ℝ) (k : Fin (N+1)), (k:ℕ)<N → ∀ {T ta sout S Tplus Rp ζ : ℝ}, 0 < T → T ≤ 1 →
    0 ≤ ta → 0 ≤ sout → 0 < S → 0 ≤ ζ → ζ+(eta q L ((k:ℕ)+1))^2 ≤ 1 →
    0 < Rp → Rp < 3*rn/4 → Rp ≤ ap/64 →
    Cgrow*(ζ+(eta q L ((k:ℕ)+1))^2+HierarchyRemoteClockCapsC1.clockCap q L ((k:ℕ)+1)*S) ≤ 1/8 →
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then μQ else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let τD := tau q L ((k:ℕ)+1)
    let te := time ta τD sout
    te+τD*S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc (k:ℕ) N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc ((k:ℕ)+1) N,tau q L j*(1+ell q L j)) →
    OutgoingStageData q L T te S rn ap Rp Cpair Cgrow K (ζ+(eta q L ((k:ℕ)+1))^2) N ((k:ℕ)+1) (Ω 1) (μ 1) u (Circle.exp θ) →
    FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k (Ω 1) (μ 1) →
    ActivatedCoverage q L δ Ctail K te (te+τD*S) N k (Ω 1) (μ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), core j t ≤ d q L j*rn) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, (k:ℕ)<j → ∀ i l : Fin 4, l ≠ i → (ap/2)*d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, (k:ℕ)<j → core j t ≤ d q L j*(ap/64)) →
    (∀ t ∈ Icc (0:ℝ) T, core k t ≤ d q L k*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4,variance (μ 1 k i t)) ≤ 8*CQ*(Scales.a q L k)^2) →
    (0 < te → CompactThrough q L Ctail te ((k:ℕ)+1) (μ 1)) →
    (0 < te → ∀ m, (k:ℕ)+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Ctail K te N m (Ω 1) (μ 1)) →
    ∀ radius : ℕ → ℝ, (∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ap ≤ radius j ∧ radius j ≤ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i l : Fin 4, i ≠ l →
      radius j*d q L j ≤ ‖center (μ 1 j i t)-center (μ 1 j l t)‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i, ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (μ 1 j i t)) (radius j*d q L j/32) → μ 1 j i t x=0) →
    ∃ (Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ) (G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ),
      ClosedParameterData q L T k μ Φ ∧ ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T) ∧
      (∃ φQ : ℝ → ℝ,QuietLift q L k μQ φQ) ∧
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ζ ≤ mStar/(32*Cz) →
      (∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative (μ 1) k te θ φQ=x+(m:ℝ)*Real.pi) →
      schedule lambda ent cw hExit*(1+ell q L k) ≤ timeRatio q L k*S →
      Contact q L Λ te θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G

/-- Apply the signed growth of the selected original family, retaining
the same lifted coordinates and full physical outgoing window. -/
theorem from_original_family {q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cstar hExit tol : ℝ} {N : ℕ} {hq₀ : 1 < q} {p : Parameters q L B N} {u : ℝ → VortexState}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hEnt : 0 ≤ ent) (hhExit : 0 < hExit) (hTol : tol ≤ mStar/(32*(1+Cstar)))
    (hG : SelectedMaterialSignedGrowth.StoppedGrowth q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cstar hExit tol N p u eQ eT) :
    OnFamily q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched Cz Mr ent A Cstar hExit tol N p u eQ eT := by
  unfold OnFamily
  dsimp only
  intro ψ θ k hk T ta sout S Tplus Rp ζ hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrow hEnd hSchT hSchE
    hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  obtain ⟨Φ,G,hClosed,hCoarse,hEntry,hLift,hPrefixes⟩ := hG ψ θ k hk hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrow
    hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  refine ⟨Φ,G,hClosed,hCoarse,hLift,?_⟩
  intro φQ hφQ hζsmall hPhase hClock
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  let H := schedule lambda ent cw hExit*(1+ell q L k)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
  have hτ : 0 < τ := tau_pos _ _ _
  have hEndH : time te τ H ≤ T := by
    have h := mul_le_mul_of_nonneg_left hClock hτ.le
    change τ*H ≤ τ*((τD/τ)*S) at h
    rw [←mul_assoc τ (τD/τ) S,mul_div_cancel₀ _ hτ.ne'] at h
    exact (add_le_add (le_refl te) h).trans hEnd
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hε₁ : epsilon q L k ≤ 1 := (one_le_div₀ hε).mp
    ((Real.log_nonneg_iff (one_div_pos.mpr hε)).mp (ell_nonneg hq hL k))
  apply on_material_witnesses hε hε₁ hhExit hEnt hte hClosed hCoarse hEntry hζsmall hTol hPhase hEndH
  intro U hU hXi
  exact (hPrefixes φQ hφQ U hU.1 (hU.2.trans hClock) hXi).2 (Or.inr ⟨hζsmall,hTol⟩)

/-- Half-gap contact companion; physical outgoing ap is unchanged. -/
def OnFamilyHalfGap (q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched
    Cz Mr ent A Cstar hExit tol : ℝ) (N : ℕ) {hq₀ : 1 < q} (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)) : Prop :=
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    ∀ (ψ θ : ℝ) (k : Fin (N+1)), (k:ℕ)<N → ∀ {T ta sout S Tplus Rp ζ : ℝ}, 0 < T → T ≤ 1 →
    0 ≤ ta → 0 ≤ sout → 0 < S → 0 ≤ ζ → ζ+(eta q L ((k:ℕ)+1))^2 ≤ 1 →
    0 < Rp → Rp < 3*rn/4 → Rp ≤ ap/64 →
    Cgrow*(ζ+(eta q L ((k:ℕ)+1))^2+HierarchyRemoteClockCapsC1.clockCap q L ((k:ℕ)+1)*S) ≤ 1/8 →
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then μQ else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t => canonicalVelocity (Ω 1 t))
    let Z := TransportedCanonicalReference.reference 1 (Ω 1)
    let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
    let τD := tau q L ((k:ℕ)+1)
    let te := time ta τD sout
    te+τD*S ≤ T →
    T ≤ Csched*(∑ j ∈ Finset.Icc (k:ℕ) N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc ((k:ℕ)+1) N,tau q L j*(1+ell q L j)) →
    OutgoingStageData q L T te S rn ap Rp Cpair Cgrow K (ζ+(eta q L ((k:ℕ)+1))^2) N ((k:ℕ)+1) (Ω 1) (μ 1) u (Circle.exp θ) →
    FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k (Ω 1) (μ 1) →
    ActivatedCoverage q L δ Ctail K te (te+τD*S) N k (Ω 1) (μ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) t ≤ δ*R L j) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), axes q L j (μ 1) t ∈ SourceQuietChartClosure.sourceBox) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), core j t ≤ d q L j*rn) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, (k:ℕ)<j → ∀ i l : Fin 4, l ≠ i → (ap/2)*d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, (k:ℕ)<j → core j t ≤ d q L j*(ap/64)) →
    (∀ t ∈ Icc (0:ℝ) T, core k t ≤ d q L k*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, (∑ i : Fin 4,variance (μ 1 k i t)) ≤ 8*CQ*(Scales.a q L k)^2) →
    (0 < te → CompactThrough q L Ctail te ((k:ℕ)+1) (μ 1)) →
    (0 < te → ∀ m, (k:ℕ)+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Ctail K te N m (Ω 1) (μ 1)) →
    ∀ radius : ℕ → ℝ, (∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ap/2 ≤ radius j ∧ radius j ≤ 1) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i l : Fin 4, i ≠ l →
      radius j*d q L j ≤ ‖center (μ 1 j i t)-center (μ 1 j l t)‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ∈ Icc (k:ℕ) ((k:ℕ)+1), ∀ i, ∀ᵐ x ∂(volume:Measure Plane),
      x ∉ Metric.closedBall (center (μ 1 j i t)) (radius j*d q L j/32) → μ 1 j i t x=0) →
    ∃ (Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ) (G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ),
      ClosedParameterData q L T k μ Φ ∧ ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T) ∧
      (∃ φQ : ℝ → ℝ,QuietLift q L k μQ φQ) ∧
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ζ ≤ mStar/(32*Cz) →
      (∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative (μ 1) k te θ φQ=x+(m:ℝ)*Real.pi) →
      schedule lambda ent cw hExit*(1+ell q L k) ≤ timeRatio q L k*S →
      Contact q L Λ te θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G

theorem from_original_family_half_gap {q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cstar hExit tol : ℝ} {N : ℕ} {hq₀ : 1 < q} {p : Parameters q L B N} {u : ℝ → VortexState}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hEnt : 0 ≤ ent) (hhExit : 0 < hExit) (hTol : tol ≤ mStar/(32*(1+Cstar)))
    (hG : SelectedMaterialSignedGrowth.StoppedGrowthHalfGap q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cstar hExit tol N p u eQ eT) :
    OnFamilyHalfGap q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched Cz Mr ent A Cstar hExit tol N p u eQ eT := by
  unfold OnFamilyHalfGap
  dsimp only
  intro ψ θ k hk T ta sout S Tplus Rp ζ hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrow hEnd hSchT hSchE
    hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  obtain ⟨Φ,G,hClosed,hCoarse,hEntry,hLift,hPrefixes⟩ := hG ψ θ k hk hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrow
    hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  refine ⟨Φ,G,hClosed,hCoarse,hLift,?_⟩
  intro φQ hφQ hζsmall hPhase hClock
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  let H := schedule lambda ent cw hExit*(1+ell q L k)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg (tau_pos q L _).le hsout)
  have hτ : 0 < τ := tau_pos _ _ _
  have hEndH : time te τ H ≤ T := by
    have h := mul_le_mul_of_nonneg_left hClock hτ.le
    change τ*H ≤ τ*((τD/τ)*S) at h
    rw [←mul_assoc τ (τD/τ) S,mul_div_cancel₀ _ hτ.ne'] at h
    exact (add_le_add (le_refl te) h).trans hEnd
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hε₁ : epsilon q L k ≤ 1 := (one_le_div₀ hε).mp
    ((Real.log_nonneg_iff (one_div_pos.mpr hε)).mp (ell_nonneg hq hL k))
  apply on_material_witnesses hε hε₁ hhExit hEnt hte hClosed hCoarse hEntry hζsmall hTol hPhase hEndH
  intro U hU hXi
  exact (hPrefixes φQ hφQ U hU.1 (hU.2.trans hClock) hXi).2 (Or.inr ⟨hζsmall,hTol⟩)


end EulerLean.Patch.SelectedMaterialFirstContact
