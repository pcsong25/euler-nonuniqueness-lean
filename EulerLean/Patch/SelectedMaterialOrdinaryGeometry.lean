import EulerLean.Patch.SelectedOriginalUnitImpulseImprovement
import EulerLean.Patch.MaterialJointEndpointGeometry
import EulerLean.Patch.OriginalFamilyAdjacentRadius
import EulerLean.Patch.MaterialOrdinaryGrowth

/-! The material impulse, signed growth, and strict geometry on one
arbitrary truncated window of the original tagged Euler family. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedMaterialOrdinaryGeometry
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

open StoppedWeightedReceiverCrossing SelectedOriginalUnitImpulseImprovement SelectedMaterialSignedGrowth
open HierarchyQuietSelectedCurrentConcentrationC1 HierarchyQuietSelectedAuxiliaryEntranceC1

/-- On each original, ordinarily stopped donor window, the unweighted
impulse and both weighted estimates hold on the whole expanding prefix.
At every positive physical endpoint all current and lower geometric
faces improve strictly. The adjacent line radius is supplied by the tags. -/
def OnFamily (q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched
    c Cfr sEnt bound rateBound Cz Mr ent A Cstar hExit tol : ℝ) (N : ℕ) {hq₀ : 1 < q} (p : Parameters q L B N) (u : ℝ → VortexState)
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
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), core j t ≤ d q L j*(rn/2)) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, (k:ℕ)<j → ∀ i l : Fin 4, l ≠ i → (ap/2)*d q L j ≤ ‖centers (μ 1 j) i t-centers (μ 1 j) l t‖) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, (k:ℕ)<j → core j t ≤ d q L j*(ap/64)) →
    (∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ (k:ℕ), (∑ i : Fin 4,variance (μ 1 j i t)) ≤ 8*CQ*(Scales.a q L j)^2) →
    (0 < te → CompactThrough q L Ctail te ((k:ℕ)+1) (μ 1)) →
    (0 < te → ∀ m, (k:ℕ)+1 ≤ m → m+1 ≤ N → ThroughHorizon q L δ Ctail K te N m (Ω 1) (μ 1)) →
    ∃ (Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ) (G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ),
      ClosedParameterData q L T k μ Φ ∧ ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T) ∧
      PresectionEntryDiscrepancy.size q L (1/4) Λ k μ Φ G te ≤ (min (mStar/16) 1)*epsilon q L k ∧
      (∃ φQ : ℝ → ℝ,QuietLift q L k μQ φQ) ∧
      ∀ φQ : ℝ → ℝ, QuietLift q L k μQ φQ → ζ ≤ mStar/(32*Cz) →
      (∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative (μ 1) k te θ φQ=x+(m:ℝ)*Real.pi) →
      ∀ U ≥ (0:ℝ), U ≤ timeRatio q L k*S →
      let T' := time te (tau q L k) U
      let D := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ)))
      (∀ s ∈ Icc (0:ℝ) U, |D s| ≤ hExit) →
      (∀ s ∈ Icc (0:ℝ) U, ‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖ ≤ 1/2) ∧
      SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound k μ Φ G ∧
      Prefix q L Λ te U θ ζ tol Cz Mr ent A Cstar hExit N k Ω μ u φQ Φ G ∧
      (0<T' → CurrentConcentrationData q L δ rn c CQ Cfr hExit sEnt te U k Ω μ ∧
        ∀ j : Fin (N+1), (j:ℕ) ≤ k → core j T' < d q L j*(rn/2) ∧
          SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) T' < δ*R L j ∧
          (∑ i : Fin 4,variance (μ 1 j i T')) < 8*CQ*(Scales.a q L j)^2 ∧
          axes q L j (μ 1) T' ∈ interior SourceQuietChartClosure.sourceBox)

/-- The uniform threshold precedes all finite cutoffs and all tested
prefixes. The concentration entrance is the original family entrance. -/
theorem eventually_on_original_windows {q B K a₀ C₀ ap δ rn c Cfr sEnt CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
    Cz Mr ent A Cboot hExit tol J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare Cproj CpMean Cchart
    Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction : ℝ} (u : ℝ → VortexState)
    (hq : 3 ≤ q) (ha₀ : a₀ < 0) (hC₀ : 0 < C₀)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hK : 16 ≤ K) (hGrow : 1 ≤ Cgrow) (hPair : 0 ≤ Cpair) (hGeo : 0 ≤ Cgeometry) (hTail : Cgeometry ≤ Ctail)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hrn : 0 < rn) (hrnmax : rn ≤ ap/64) (hap : 0 < ap) (hapmax : ap ≤ 1/2)
    (hc : c ≤ ap/4) (hCQ : 1 ≤ CQ) (hh : 0 < hExit) (hhmax : hExit ≤ 1/32) (he : 0 < sEnt)
    (hA : 0 ≤ A) (hBoot : A ≤ Cboot) (hSched : 0 ≤ Csched) (hCz : 1 ≤ Cz)
    (htol₀ : 0 ≤ tol) (hTol : tol ≤ mStar/(32*(1+Cboot))) :
    ∀ᶠ L : ℝ in atTop, ∀ {ε η₀ : ℝ} {N : ℕ} {hq₀ : 1 < q},
    ∀ degrees : Finset ℕ, QuietNumericalData q L B ε δ rn η₀ (2*CQ) degrees →
    AuxiliaryData q L sEnt u → ∀ (p : Parameters q L B N)
      (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn CQ N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → SelectedCurrentConcentrationCapability q L B δ rn c CQ Cfr hExit sEnt N p u eQ eT →
    StoppedGrowthHalfGap q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched bound rateBound
      Cz Mr ent A Cboot hExit tol N p u eQ eT →
    StoppedUnitImprovement q L B δ rn ap K Ctail CQ Λ J Cg τStar Cphase Cres Cy Cshape CphaseLower Ccompare
      Cproj CpMean Cchart Cpatch Cfine Cs Cp Cc Ccentral Cqs Cqp Clinear Csh Cph Caction bound rateBound Csched (mStar/16) hExit N p u eQ eT →
    OnFamily q L B K ap δ rn CQ Λ Cpair Cgrow Cgeometry Ctail Csched c Cfr sEnt bound rateBound
      Cz Mr ent A Cboot hExit tol N p u eQ eT := by
  have hrn₁ : rn ≤ 1/16 := by linarith only [hrnmax,hapmax]
  filter_upwards [MaterialJointEndpointGeometry.eventually_strict (B:=B) (Cfr:=Cfr) u hq ha₀ hC₀ hSource
    hCQ hδ hδmax hrn hrnmax hapmax hc hh hhmax he hA hBoot hSched,remote_margin hq hδ] with L hJoint hSmall
  intro ε η₀ N hq₀ degrees hNum hAux p eQ eT hQ hTag hMatch hConc hGrowth hUnit
  unfold OnFamily
  dsimp only
  intro ψ θ k hk T ta sout S Tplus Rp ζ hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap hGrowSmall hEnd hSchT hSchE
    hStage hFull hCover hMacro hBox hHalf hGap hHigh hVar hPrev hDeep
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  have hτ := tau_pos q L k
  have hτD := tau_pos q L ((k:ℕ)+1)
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτD.le hsout)
  have hteT : te ≤ T := (le_add_of_nonneg_right (mul_nonneg hτD.le hS.le)).trans hEnd
  have hCore (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (j : ℕ) (hj : j ≤ (k:ℕ)) :=
    (hHalf t ht j hj).trans (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (d_pos q L j).le)
  obtain ⟨_,hRad,hSep,hCar⟩ := OriginalFamilyAdjacentRadius.on_original_tags hδ.le hT hrn hrnmax hap hapmax
    p (u 0) hTag ψ hMacro hBox hCore hGap hHigh
  have hjN {j : ℕ} (hj : j ∈ Icc (k:ℕ) ((k:ℕ)+1)) : j ≤ N := hj.2.trans (Nat.succ_le_of_lt hk)
  obtain ⟨Ψ,Y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hImp⟩ := hUnit ψ k hk T te hT₀ hT hte hteT
    hSchT hSchE hMacro hBox hCore hGap hHigh (fun t ht=>hVar t ⟨ht.1.le,ht.2.le.trans hteT⟩ k le_rfl) hPrev hDeep
  obtain ⟨Φ,G,hClosed,hCoarse,hEntry,hLift,hSigned⟩ := hGrowth ψ θ k hk hT₀ hT hta hsout hS hζ hζ₁ hR hRrn hRap
    hGrowSmall hEnd hSchT hSchE hStage hFull hCover hMacro hBox hCore hGap hHigh
    (fun t ht=>hHalf t ht k le_rfl) (fun t ht=>hVar t ht k le_rfl) hPrev hDeep (fun _=>ap/2)
    (fun j _=>hRad j) (fun t ht j hj=>hSep t ht j (hjN hj)) (fun t ht j hj=>hCar t ht j (hjN hj))
  have hCar₁ := OriginalReceiverStoppedHistory.triggered_carrier hδ.le hT p (u 0) hTag ψ hMacro
  obtain ⟨hF,hΩ,h1,hTop,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTag ψ
  have hRef := TransportedCanonicalReferenceRestrictionC1.reference_eq_on_prefix hT₀ hT hF hΩ h1 hTop
  have hNumCopy := hNum
  obtain ⟨hL,hSc,_,_,_,_,_,_,_,_,hOuter,_⟩ := hNumCopy
  have hRadius (j : ℕ) : 2*d q L j ≤ δ*R L j := by
    linarith only [hOuter j,(a_pos q L j).le,mul_nonneg hδ.le (R_pos L j).le]
  have hMargin : 3*(d q L ((k:ℕ)+1)*rn) ≤ δ*R L ((k:ℕ)+1) := by
    nlinarith only [hRadius ((k:ℕ)+1),mul_nonneg (d_pos q L ((k:ℕ)+1)).le (sub_nonneg.mpr hrn₁),d_pos q L ((k:ℕ)+1)]
  have hPhys := physical_on_stage (Nat.succ_le_of_lt hk) hT₀ hT hq hL hSc hδ hδmax hSmall hta hsout hS hEnd
    hK hGrow hPair (le_add_of_nonneg_left hζ) hGrowSmall hR hRrn hRap hapmax hMargin ha₀ u hSource p hTag ψ (Circle.exp θ)
    hStage hFull (by
      intro t ht j hj i
      rw [hRef t ht]
      exact hCar₁ t ht j hj i)
  refine ⟨Φ,G,hClosed,hCoarse,hEntry,hLift,?_⟩
  intro φQ hφQ hζsmall hAngle U hU hUS hLevel
  have hR₂ : Rp ≤ 2 := by linarith only [hRrn,hrn₁]
  have hEndU := (adjacent hT hta hsout hR₂ hGeo hTail hEnd hPhys hUS).1
  have hEndT := hEndU.trans hEnd
  have hOn := MaterialOrdinaryGrowth.on_prefix (Ψ:=Ψ) hte hU hEndT hClosed hCoarse hζsmall hTol
    (fun v hv hXi hD=>by
      have hVS := hv.2.trans hUS
      have hvEnd := (adjacent hT hta hsout hR₂ hGeo hTail hEnd hPhys hVS).1
      exact hImp u (Circle.exp θ) hta hsout hR₂ hGeo hTail rfl hEnd hPhys hv.1 hVS
        (fun s hs=>hVar _ ⟨add_nonneg hte (mul_nonneg hτ.le hs.1.le),
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2.le hτ.le)).trans (hvEnd.trans hEnd)⟩ k le_rfl)
        hXi (restrict_coverage le_rfl hvEnd hCover) hD)
    (fun hXi=>by
      obtain ⟨hW,hP⟩ := hSigned φQ hφQ U hU hUS hXi
      exact ⟨hW,fun ht=>hP (Or.inr ht)⟩) hLevel
  refine ⟨hOn.1,hOn.2.1,hOn.2.2,?_⟩
  intro hPos
  have hTime {t : ℝ} (ht : t ∈ Icc (0:ℝ) (time te τ U)) : t ∈ Icc (0:ℝ) T := ⟨ht.1,ht.2.trans hEndT⟩
  exact hJoint degrees hNum hAux hte hU k hk hPos (hEndT.trans hT) (hEndT.trans hSchT) hSchE hCz hζsmall
    htol₀ hTol p eQ eT hQ hTag hMatch hConc ψ φQ Φ G (fun t ht=>hMacro t (hTime ht)) (fun t ht=>hBox t (hTime ht))
    (fun t ht=>hHalf t (hTime ht)) (fun t ht=>hVar t (hTime ht)) (fun t ht=>hGap t (hTime ht)) (fun t ht=>hHigh t (hTime ht))
    hAngle hOn.2.2 hLevel

end EulerLean.Patch.SelectedMaterialOrdinaryGeometry
