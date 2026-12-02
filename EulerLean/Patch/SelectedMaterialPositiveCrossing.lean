import EulerLean.Patch.SelectedOriginalUnitImpulseImprovement
import EulerLean.Patch.SelectedMaterialFirstContact
import EulerLean.Patch.MaterialPositiveCrossing

/-! Positive expanding crossing on the stopped geometric window of the
original Euler histories, after improving their actual scaled impulse. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedMaterialPositiveCrossing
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

open StoppedWeightedReceiverCrossing MaterialPositiveCrossing SelectedOriginalUnitImpulseImprovement

/-- With the two original stage histories and geometric guards, a
covered logarithmic window contains the first positive expanding crossing. Every phase is queried on the original angular family. -/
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
      Reached q L Λ te θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G

/-- Intersect the unweighted and signed comparisons on the same
physical evolutions. The unit comparison can choose its own phase lifts. -/
theorem on_original_windows {q L B K a₀ C₀ ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
    Cz Mr ent A Cboot hExit tol ε η₀ J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare Cproj CpMean Cchart
    Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction : ℝ} {N : ℕ} {hq₀ : 1 < q}
    {p : Parameters q L B N} {u : ℝ → VortexState}
    {eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq : 3 ≤ q) (ha₀ : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hK : 16 ≤ K) (hGrow : 1 ≤ Cgrow) (hPair : 0 ≤ Cpair) (hGeo : 0 ≤ Cgeometry) (hTail : Cgeometry ≤ Ctail)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrnmax : rn ≤ 1/16) (hapmax : ap ≤ 1/2) (hSmall : 136*h L^beta q < δ)
    (degrees : Finset ℕ) (hNum : QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees)
    (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hAlt : SelectedMaterialFirstContact.OnFamily q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched
      Cz Mr ent A Cboot hExit tol N p u eQ eT)
    (hUnit : StoppedUnitImprovement q L B δ rn ap K Ctail CQ Λ J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare
      Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction bound rateBound Csched (mStar/16) hExit N p u eQ eT) :
    OnFamily q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched Cz Mr ent A Cboot hExit tol N p u eQ eT := by
  unfold OnFamily
  dsimp only
  intro ψ θ k hk T ta sout S Tplus Rp ζ hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrowSmall hEnd hSchT hSchE
    hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  have hτ := tau_pos q L k
  have hτD := tau_pos q L ((k:ℕ)+1)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτD.le hsout)
  have hteT : te ≤ T := (le_add_of_nonneg_right (mul_nonneg hτD.le hS.le)).trans hEnd
  obtain ⟨Ψ,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hImp⟩ := hUnit ψ k hk T te hT₀ hT hte hteT
    hSchT hSchE hMacro hBox hCore hGap hHigh (fun t ht=>hVar t ⟨ht.1.le,ht.2.le.trans hteT⟩) hPrev hDeep
  obtain ⟨Φ,G,hClosed,hCoarse,hLift,hFirst⟩ := hAlt ψ θ k hk hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap
    hGrowSmall hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh hHalf hVar hPrev hDeep radius hRad hSep hCar
  have hCar₁ := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  obtain ⟨hF,hΩ,h1,hTop,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT₀ hT hF hΩ h1 hTop
  obtain ⟨hL,hSc,_,_,_,_,_,_,_,_,hOuter,_⟩ := hNum
  have hRadius (j : ℕ) : 2*d q L j ≤ δ*R L j := by
    linarith only [hOuter j,(a_pos q L j).le,mul_nonneg hδ.le (R_pos L j).le]
  have hMargin : 3*(d q L ((k:ℕ)+1)*rn) ≤ δ*R L ((k:ℕ)+1) := by
    nlinarith only [hRadius ((k:ℕ)+1),mul_nonneg (d_pos q L ((k:ℕ)+1)).le (sub_nonneg.mpr hrnmax),d_pos q L ((k:ℕ)+1)]
  have hPhys := physical_on_stage (Nat.succ_le_of_lt hk) hT₀ hT hq hL hSc hδ hδmax hSmall hta hsout hS hEnd
    hK hGrow hPair (le_add_of_nonneg_left hζ) hGrowSmall hR hRrn hRap hapmax hMargin ha₀ u hSource p hTag ψ (Circle.exp θ)
    hStage hFull (by
      intro t ht j hj i
      rw [hRef t ht]
      exact hCar₁ t ht j hj i)
  refine ⟨Φ,G,hClosed,hCoarse,hLift,?_⟩
  intro φQ hφQ hζsmall hAngle hH
  apply of_unit_improvement Ψ (hFirst φQ hφQ hζsmall hAngle hH)
  intro v hv hXi hD
  have hvS := hv.2.trans hH
  have hR₂ : Rp ≤ 2 := by linarith only [hRrn,hrnmax]
  have hEndV := (adjacent hT hta hsout hR₂ hGeo hTail hEnd hPhys hvS).1
  exact hImp u (Circle.exp θ) hta hsout hR₂ hGeo hTail rfl hEnd hPhys hv.1.le hvS
    (fun s hs=>hVar _ ⟨add_nonneg hte (mul_nonneg hτ.le hs.1.le),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)).trans (hEndV.trans hEnd)⟩) hXi
    (restrict_coverage le_rfl hEndV hCover) hD

end EulerLean.Patch.SelectedMaterialPositiveCrossing
