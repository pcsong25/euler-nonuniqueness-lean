import EulerLean.Patch.MaterialGrowthComparisonInputs

/-! The expanding equation (5.22) and its signed bounds on the actual
stopped comparison from (5.24), with a fixed original outgoing donor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedMaterialSignedGrowth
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

/-- The exact scalar difference, physical forcing and sum of the two
material remainders. For a small donor error and paid comparison
tolerance, the normalized expanding supremum improves to A and the
positive signed faces hold for every admissible relative angle. -/
def Prefix (q L Λ te U θ ζ tol Cz Mr ent A Cstar hExit : ℝ) (N k : ℕ)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (u : ℝ → VortexState) (φQ : ℝ → ℝ) (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ)
    (G : Fin k → Fin 4 → Fin 2 → ℝ → Space ℤ) : Prop :=
  let aR := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let φ := Φ (Fin.last k)
  let D := MaterialReceiverExpandingEquation.difference q L te k μ φ
  let κ := relative (μ 1) k te θ φQ
  let f := actualForcing u (timeRatio q L k) κ
  let Rcmp := MaterialReceiverExpandingEquation.comparison q L te k Ω μ φ
  let Rin := ActualReceiverInnerForcing.inner q L te N k μ φ u θ φQ
  let Rfull := fun s=>Rcmp s+Rin s
  let EU := (errors (epsilon q L k) (components q L (1/4) Λ te U k μ Φ G aR)).1
  AbsolutelyContinuousOnInterval D 0 U ∧ ContinuousOn aR (Icc 0 U) ∧ IntegrableOn aR (Icc 0 U) ∧
  (∀ s ∈ Icc (0:ℝ) U, lambda/2 ≤ aR s ∧ aR s ≤ Mr) ∧ IntegrableOn f (Icc 0 U) ∧
  IntegrableOn Rfull (Icc 0 U) ∧
  (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 U)), HasDerivAt D (aR s*D s+epsilon q L k*f s+Rfull s) s) ∧
  IntegrableOn (fun s=>weight aR s*|Rfull s|) (Icc 0 U) ∧
  (∀ t ∈ Icc (0:ℝ) U,(∫ s in 0..t,weight aR s*|Rfull s|)/epsilon q L k ≤ Cz*ζ+tol*(1+EU)) ∧
  (te=0 → D 0=0) ∧ |D 0| ≤ (mStar/16)*epsilon q L k ∧
  (ζ ≤ mStar/(32*Cz) → tol ≤ mStar/(32*(1+Cstar)) →
    EU ≤ A ∧ (∀ s ∈ Icc (0:ℝ) U,weight aR s*|D s| ≤ A*epsilon q L k) ∧
    (∀ s ∈ Icc (0:ℝ) (min ent U),|D s| < hExit) ∧
    ((∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ, κ=x+(m:ℝ)*Real.pi) →
      ∀ s ∈ Icc ent U,cw*epsilon q L k < weight aR s*D s ∧ weight aR s*D s < CW*epsilon q L k))

/-- Each receiver tests its actual original donor stage and all later
native prefixes on one choice of material charts. For the paid donor and
remainder tolerances, the weighted expanding upper stop is discharged
by first contact while the physical impulse guard holds. -/
def StoppedGrowth (q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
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
      PresectionEntryDiscrepancy.size q L (1/4) Λ k μ Φ G te ≤ (min (mStar/16) 1)*epsilon q L k ∧
      (∃ φQ : ℝ → ℝ, QuietLift q L k μQ φQ) ∧
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ∀ U ≥ (0:ℝ), U ≤ timeRatio q L k*S →
      let aR := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
      let D := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ)))
      (∀ s ∈ Ioo (0:ℝ) U, ‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖ ≤ 1) →
      SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound k μ Φ G ∧
      (((∀ s ∈ Icc (0:ℝ) U,weight aR s*|D s| ≤ Cstar*epsilon q L k) ∨
         (ζ ≤ mStar/(32*Cz) ∧ tol ≤ mStar/(32*(1+Cstar)))) →
        Prefix q L Λ te U θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G)

/-- Same stopped packet with only the numerical line radius halved. -/
def StoppedGrowthHalfGap (q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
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
      PresectionEntryDiscrepancy.size q L (1/4) Λ k μ Φ G te ≤ (min (mStar/16) 1)*epsilon q L k ∧
      (∃ φQ : ℝ → ℝ, QuietLift q L k μQ φQ) ∧
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ∀ U ≥ (0:ℝ), U ≤ timeRatio q L k*S →
      let aR := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
      let D := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ)))
      (∀ s ∈ Ioo (0:ℝ) U, ‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖ ≤ 1) →
      SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound k μ Φ G ∧
      (((∀ s ∈ Icc (0:ℝ) U,weight aR s*|D s| ≤ Cstar*epsilon q L k) ∨
         (ζ ≤ mStar/(32*Cz) ∧ tol ≤ mStar/(32*(1+Cstar)))) →
        Prefix q L Λ te U θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G)

/-- The half-gap consumer retains the original stronger-radius API. -/
theorem StoppedGrowthHalfGap.to_stopped_growth
    {q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound Cz Mr ent A Cstar hExit tol : ℝ}
    {N : ℕ} {hq₀ : 1 < q} {p : Parameters q L B N} {u : ℝ → VortexState}
    {eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hap : 0 < ap) (hG : StoppedGrowthHalfGap q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound Cz Mr ent A Cstar hExit tol N p u eQ eT) :
    StoppedGrowth q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound Cz Mr ent A Cstar hExit tol N p u eQ eT := by
  unfold StoppedGrowth
  dsimp only
  intro ψ θ k hk T ta sout S Tplus Rp ζ hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrow hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  exact hG ψ θ k hk hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrow hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius
    (fun j hj => ⟨(half_le_self hap.le).trans (hRad j hj).1,(hRad j hj).2⟩) hSep hCar

/-- Use the original family estimate with a physical outgoing donor and
its full-age impulse history. The auxiliary comparison, the weighted
remainder, and the improvement of the expanding stop use one choice of
material witnesses and its true inherited entry. -/
theorem on_selected_stage_half_gap {q B K a₀ C₀ ap δ rn CQ Cphase Cres Cb Cf Ccentral Cqs Cqp Cshape Cy τStar
    Cpair Cgrow Cgeometry Ctail : ℝ}
    (hq : 3 ≤ q) (hK : 16 ≤ K) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀) (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/16) (hCQ : 1 ≤ CQ)
    (hPhaseC : 0 ≤ Cphase) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs)
    (hShape : 0 ≤ Cshape) (hy : 0 ≤ Cy) (hStar : 0 < τStar)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hPair : 0 ≤ Cpair) (hGrow : 1 ≤ Cgrow)
    (hGeo : 0 ≤ Cgeometry) (hTail : Cgeometry ≤ Ctail)
    (u : ℝ → VortexState) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃ Cz ≥ (1:ℝ), ∃ Mr > 0, ∃ ent > 0, ∃ A ≥ (1:ℝ), ∀ Cstar ≥ 2*A, ∀ hExit > 0,
    ∀ bound ≥ (1:ℝ), ∀ Csched ≥ (0:ℝ), ∀ tol > 0, ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ J Cgraph Λ CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Clinear Csh Cph Caction
      rateBound CU CP : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    NeutralData q L N μQ → UpperData q L δ CU CP N μQ → QuietPatchBudgetData q L δ rn (2*CQ) N (eQ p).vorticity μQ →
    QuietStableData q L (2*CQ) Cb N μQ → QuietOffsetGrowthData q L (eventConstant (2*CQ)) N μQ →
    SelectedMaterialAuxiliaryComparison.StoppedEstimate q L B δ rn ap K Ctail CQ Λ J Cgraph τStar Cphase Cres Cy Cshape
      CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction
      bound rateBound Csched (mStar/16) N p u eQ eT →
    StoppedGrowthHalfGap q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cstar hExit tol N p u eQ eT := by
  let evt := eventConstant (2*CQ)
  have hEvt : 0 ≤ evt := zero_le_one.trans (le_max_left _ _)
  obtain ⟨Cz,hCz,Mr,hMr,ent,hEnt,A,hA,hGrowth⟩ := OriginalMaterialReceiverRemainder.on_stage_half_gap (B:=B) (Cres:=Cres)
    (Cb:=Cb) (Cgeometry:=Cgeometry) (Ctail:=Ctail) hq hK ha₀ hC₀ hap hδ hδmax hrn hrnmax hCQ hPhaseC hf hJac
    hqs hShape hEvt hy hStar hStatic hPair (zero_le_one.trans hGrow) u hSource
  obtain ⟨Cscaled,_,hQueries⟩ := original_queries (B:=B) hq hδ hδmax hrn hrnmax hCQ
  refine ⟨Cz,hCz,Mr,hMr,ent,hEnt,A,hA,?_⟩
  intro Cstar hCstar hExit hExit₀ bound hBound Csched hSched tol hTol
  have hc : 0 ≤ 1+2*bound := by linarith only [hBound]
  have hCs : 0 ≤ Csched+1 := by positivity
  filter_upwards [hGrowth Cstar hCstar hExit hExit₀ (1+2*bound) hc (Csched+1) hCs Csched hSched tol hTol,
    hQueries,ReceiverFineFeedbackPayment.scheduled_age hq hSched,remote_margin hq hδ] with L hG hQuery hAge hSmall
  intro ε η₀ J Cgraph Λ CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Clinear Csh Cph Caction
    rateBound CU CP N hq₀ degrees hNum p eQ eT hQ hTag hMatch
  dsimp only
  intro hNeutral hUpper hBud hStable hOffset hStopped
  unfold StoppedGrowthHalfGap
  dsimp only
  intro ψ θ k hk T ta sout S Tplus Rp ζ hT₀ hT hta hsout hS hζ hζ₁
    hR hRrn hRap hGrowSmall hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep
    radius hRad hSep hCar
  let μQ := QuietHierarchyInitialCarrier.tag eQ p
  let μT := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ := fun h : Fin 2 => if h=0 then μQ else μT
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  have hτ := tau_pos q L k
  have hD := tau_pos q L ((k:ℕ)+1)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hD.le hsout)
  have hteT : te ≤ T := (le_add_of_nonneg_right (mul_nonneg hD.le hS.le)).trans hEnd
  obtain ⟨Φ,G,hPhase,hRows,_,_,hShapeG,_,hJets,hClosed,_,_,_,_,hCoarse,_,hEntry,hPrefixes⟩ :=
    hStopped ψ k hk T te hT₀ hT hte hteT hSchT hSchE hMacro hBox hCore hGap hHigh
      (fun t ht=>hVar t ⟨ht.1.le,ht.2.le.trans hteT⟩) hPrev hDeep
  obtain ⟨hLift,hCarrier,hScaled,hPatch⟩ := hQuery degrees hNum k hk hT₀ hT p u eQ eT hQ hTag hMatch ψ Φ hMacro hBox hHalf hPhase
  have hNum' := hNum
  obtain ⟨hL,hSc,_,_,_,_,_,_,_,_,hOuter,_⟩ := hNum'
  have hRadius (j : ℕ) : 2*d q L j ≤ δ*R L j := by
    linarith only [hOuter j,(a_pos q L j).le,mul_nonneg hδ.le (R_pos L j).le]
  have hMargin : 3*(d q L ((k:ℕ)+1)*rn) ≤ δ*R L ((k:ℕ)+1) := by
    nlinarith only [hRadius ((k:ℕ)+1),mul_nonneg (d_pos q L ((k:ℕ)+1)).le (sub_nonneg.mpr hrnmax),d_pos q L ((k:ℕ)+1)]
  have hEη : (eta q L ((k:ℕ)+1))^2 ≤ ζ+(eta q L ((k:ℕ)+1))^2 := le_add_of_nonneg_left hζ
  have hPhys := physical_on_stage (Nat.succ_le_of_lt hk) hT₀ hT hq hL hSc hδ hδmax hSmall hta hsout hS hEnd hK hGrow hPair
    hEη hGrowSmall hR hRrn hRap hapmax hMargin ha₀ u hSource p hTag ψ (Circle.exp θ) hStage hFull hCarrier
  have hε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hEntryD : |MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ))) 0| ≤ (mStar/16)*epsilon q L k :=
    ((ReceiverFineFeedbackPayment.entry_components q L (1/4) Λ te k μ Φ G).2.1.trans hEntry).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le)
  refine ⟨Φ,G,hClosed,hCoarse,hEntry,hLift,?_⟩
  intro φQ hφQ
  let aR := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let D := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ)))
  let g := fun s=>weight aR s*|D s|
  let X := fun s=>‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖
  have hRaw (U : ℝ) (hU : 0 ≤ U) (hUS : U ≤ timeRatio q L k*S) (hXi : ∀ s ∈ Ioo (0:ℝ) U,X s ≤ 1) :
      SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound k μ Φ G ∧
      ((∀ s ∈ Icc (0:ℝ) U,g s ≤ Cstar*epsilon q L k) →
        Prefix q L Λ te U θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G) := by
    obtain ⟨hEndP,hAdj⟩ := adjacent hT hta hsout (by linarith only [hRrn,hrnmax] : Rp ≤ 2) hGeo hTail hEnd hPhys hUS
    have hEndU := hEndP.trans hEnd
    have hTimes (s : ℝ) (hs : s ∈ Ioo (0:ℝ) U) : time te τ s ∈ Ioo (0:ℝ) T :=
      ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),(add_lt_add_of_le_of_lt (le_refl te) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEndU⟩
    have hAux := hPrefixes U hU hEndU (fun s hs=>hVar _ (Ioo_subset_Icc_self (hTimes s hs))) hXi
      (restrict_coverage le_rfl hEndP hCover) (fun s hs=>hAdj s (Ioo_subset_Icc_self hs))
    refine ⟨hAux,?_⟩
    intro hBoot
    let EU := (errors (epsilon q L k) (components q L (1/4) Λ te U k μ Φ G aR)).1
    obtain ⟨hEU,hCmp⟩ := comparison hε hBound hAux
    have hBoot' : EU ≤ Cstar := (expanding_stop hε hte hU hEndU hClosed hCoarse hAux.2.1).2 hBoot
    have hHorizon := ((le_add_of_nonneg_left (a:=U) (div_nonneg hte hτ.le)).trans
      (hAge k N hk.le te U T hte hU hEndU hSchT hSchE).2)
    obtain ⟨hAC,hCont,hInt,hRate,hForce,hRI,hJet,hWI,hRem,hZero,hFaces⟩ :=
      hG k hk hT₀ hT hSmall hta hsout hS hζ hζ₁ (hRadius k) p hQ hTag hMatch ψ θ hEnd hSchE hPhys hCover
      hNeutral hUpper hBud hStable hOffset hCarrier (fun t ht=>hBox t ht k le_rfl) hHalf hVar radius hRad hSep hCar
      φQ hφQ Φ (hRows (Fin.last (k:ℕ))) hClosed hJets (hPhase (Fin.last (k:ℕ)) 0) hScaled G hShapeG
      U hU hUS hHorizon EU hEU hBoot' (fun s hs=>hPatch _ (hTimes s hs)) hCmp
    refine ⟨hAC,hCont,hInt,hRate,hForce,hRI,hJet,hWI,hRem,hZero,hEntryD,?_⟩
    intro hζsmall htol
    obtain ⟨hUpperBoot,hEarly,hSigned⟩ := hFaces (Or.inr hEntryD) hζsmall htol
    exact ⟨(expanding_stop hε hte hU hEndU hClosed hCoarse hInt).2 hUpperBoot,hUpperBoot,hEarly,hSigned⟩
  intro U hU hUS hXi
  obtain ⟨hAux,hImp⟩ := hRaw U hU hUS hXi
  refine ⟨hAux,?_⟩
  rintro (hBoot | ⟨hζsmall,htol⟩)
  · exact hImp hBoot
  have htU := (adjacent hT hta hsout (by linarith only [hRrn,hrnmax] : Rp ≤ 2) hGeo hTail hEnd hPhys hUS).1.trans hEnd
  have hDc : ContinuousOn D (Icc 0 U) := (continuous_paths hte htU hClosed hCoarse).1.fst.snd.fst
  have haI := (intervalIntegrable_iff_integrableOn_Icc_of_le hU).mpr hAux.2.1
  have hwAC : AbsolutelyContinuousOnInterval (weight aR) 0 U :=
    IntegratedGronwall.absolutelyContinuous_exp (haI.absolutelyContinuousOnInterval_intervalIntegral (c:=0) (by simp)).neg
  have hg : ContinuousOn g (Icc 0 U) := (hwAC.continuousOn.mono Icc_subset_uIcc).mul hDc.abs
  have hBootPos : 0 < Cstar := by linarith only [hCstar,hA]
  have hg₀ : g 0 < Cstar*epsilon q L k := by
    simpa only [g,weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul] using
      hEntryD.trans_lt (mul_lt_mul_of_pos_right (by linarith only [ReceiverShootingPhaseInterval.properties.2.1,hA,hCstar] :
        mStar/16 < Cstar) hε)
  have hJoint := ContinuousSupportStop.lt_of_stopped_improvement hU (mul_pos hBootPos hε) hg hg₀
  apply hImp
  intro s hs
  apply (hJoint ?_ s hs).le
  intro V hV hB
  have hXiV (z : ℝ) (hz : z ∈ Ioo (0:ℝ) V) : X z ≤ 1 := hXi z ⟨hz.1,hz.2.trans_le hV.2⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hFaces⟩ := (hRaw V hV.1.le (hV.2.trans hUS) hXiV).2 hB
  have hgV := (hFaces hζsmall htol).2.1 V ⟨hV.1.le,le_rfl⟩
  have hHalf : A*epsilon q L k ≤ Cstar*epsilon q L k/2 := by
    linarith only [mul_le_mul_of_nonneg_right hCstar hε.le]
  exact hgV.trans hHalf

/-- Compatibility with the original stronger adjacent-radius API. -/
theorem on_selected_stage {q B K a₀ C₀ ap δ rn CQ Cphase Cres Cb Cf Ccentral Cqs Cqp Cshape Cy τStar
    Cpair Cgrow Cgeometry Ctail : ℝ}
    (hq : 3 ≤ q) (hK : 16 ≤ K) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀) (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ 1/16) (hCQ : 1 ≤ CQ)
    (hPhaseC : 0 ≤ Cphase) (hf : 0 < Cf) (hJac : ShapeJacobianBounds Cf) (hqs : 0 ≤ Cqs)
    (hShape : 0 ≤ Cshape) (hy : 0 ≤ Cy) (hStar : 0 < τStar)
    (hStatic : CoarseInternalQuadraticCapability Ccentral Cqs Cqp) (hPair : 0 ≤ Cpair) (hGrow : 1 ≤ Cgrow)
    (hGeo : 0 ≤ Cgeometry) (hTail : Cgeometry ≤ Ctail)
    (u : ℝ → VortexState) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃ Cz ≥ (1:ℝ), ∃ Mr > 0, ∃ ent > 0, ∃ A ≥ (1:ℝ), ∀ Cstar ≥ 2*A, ∀ hExit > 0,
    ∀ bound ≥ (1:ℝ), ∀ Csched ≥ (0:ℝ), ∀ tol > 0, ∀ᶠ L : ℝ in atTop,
    ∀ {ε η₀ J Cgraph Λ CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Clinear Csh Cph Caction
      rateBound CU CP : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT →
    let μQ := QuietHierarchyInitialCarrier.tag eQ p
    NeutralData q L N μQ → UpperData q L δ CU CP N μQ → QuietPatchBudgetData q L δ rn (2*CQ) N (eQ p).vorticity μQ →
    QuietStableData q L (2*CQ) Cb N μQ → QuietOffsetGrowthData q L (eventConstant (2*CQ)) N μQ →
    SelectedMaterialAuxiliaryComparison.StoppedEstimate q L B δ rn ap K Ctail CQ Λ J Cgraph τStar Cphase Cres Cy Cshape
      CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction
      bound rateBound Csched (mStar/16) N p u eQ eT →
    StoppedGrowth q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cstar hExit tol N p u eQ eT := by
  obtain ⟨Cz,hCz,Mr,hMr,ent,hEnt,A,hA,h⟩ := on_selected_stage_half_gap (B:=B) (Cres:=Cres) (Cb:=Cb)
    (Cpair:=Cpair) (Cgrow:=Cgrow) (Cgeometry:=Cgeometry) (Ctail:=Ctail)
    hq hK ha₀ hC₀ hap hapmax hδ hδmax hrn hrnmax hCQ hPhaseC hf hJac hqs hShape hy hStar hStatic hPair hGrow hGeo hTail u hSource
  refine ⟨Cz,hCz,Mr,hMr,ent,hEnt,A,hA,?_⟩
  intro Cstar hCstar hExit hExit₀ bound hBound Csched hSched tol hTol
  filter_upwards [h Cstar hCstar hExit hExit₀ bound hBound Csched hSched tol hTol] with L hh
  intro ε η₀ J Cgraph Λ CphaseLower Ccompare Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Clinear Csh Cph Caction rateBound CU CP N hq₀ degrees hNum p eQ eT hQ hTag hMatch
  dsimp only
  intro hNeutral hUpper hBud hStable hOffset hStopped
  exact (hh degrees hNum p eQ eT hQ hTag hMatch hNeutral hUpper hBud hStable hOffset hStopped).to_stopped_growth hap

end EulerLean.Patch.SelectedMaterialSignedGrowth
