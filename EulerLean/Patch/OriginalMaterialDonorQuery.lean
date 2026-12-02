import EulerLean.Patch.SelectedMaterialOrdinaryGeometry
import EulerLean.Patch.MaterialCombinedGeometricStop

/-! Query the original receiving estimate at the physical right endpoint
of an ordinary donor window, including the inherited entry discrepancy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMaterialDonorQuery
open Set MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1 CorrectedEnergyStatic
open ClusterCorrectedTransport HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchySourceCurrentWeightedDefectC1 (axes)
open QuietHierarchyEulerParameterFamily (Parameters)
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open ReceiverShootingPhaseInterval OriginalReceiverStoppedCharts WeightedWienerSpace ReceiverFineWeightedIntegral
open HierarchyQuietSelectedCurrentConcentrationC1 ReceiverMaterialSupremum SelectedMaterialSignedGrowth
open PresectionReceiverTail PresectionDonorCoverage MatchedTriggeredOutgoingImpulse TriggeredOutgoingFullAgeImpulseHelper
open ActivatedDeepGradientTails

/-- Evaluate either of the two material regions on the actual transported
components, with the global physical clock for every finite monitor. -/
abbrev region (q L δ rn CQ : ℝ) (n : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (P : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) →
      (Fin (n+1) → ℝ → ℝ) → (Fin (n+1) → ℝ → ℝ) → (Fin (n+1) → ℝ → ℝ) →
      (Fin (n+1) → ℝ → FullChartSmooth.AxesOffset) → ℝ → Prop) : ℝ → Prop :=
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  P (fun j=>d q L j*(rn/2)) (fun j=>δ*R L j) (fun j=>8*CQ*(Scales.a q L j)^2)
    (fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)))
    (fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ t=>Z t+(R L j:Plane)))
    (fun j t=>∑ i : Fin 4,variance (μ j i t)) (fun j=>axes q L j μ)

/-- The previously activated donors on the tested physical slab. The
adjacent stage uses its full elapsed age and the specific transmitted
rotation. Higher-index stops are the ordinary physical separation,
carrier and macro bounds. -/
def DonorWindow (q L δ rn ap K Rp Cpair Cgrow Cgeo Ctail Tplus ta sout ζ θ T : ℝ)
    (N n : ℕ) (Ω : ℝ → Plane → ℝ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (μ₀ : ℕ → Fin 4 → Plane → ℝ) (u : ℝ → VortexState) : Prop :=
  let τD := tau q L (n+1)
  let te := time ta τD sout
  let S := (T-te)/τD
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
  let Z := TransportedCanonicalReference.reference 1 Ω
  Cgrow*(ζ+(eta q L (n+1))^2+HierarchyRemoteClockCapsC1.clockCap q L (n+1)*S) ≤ 1/8 ∧
  OutgoingStageData q L T te S rn ap Rp Cpair Cgrow K (ζ+(eta q L (n+1))^2) N (n+1) Ω μ u (Circle.exp θ) ∧
  FullAgeImpulseData T q L δ Tplus Cgeo K ta sout S N n Ω μ ∧
  ActivatedCoverage q L δ Ctail K te T N n Ω μ ∧
  ∀ t ∈ Icc (0:ℝ) T, ∀ j ≤ N, n<j →
    SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane)) t ≤ δ*R L j ∧
    (∀ i l : Fin 4,l≠i → (ap/2)*d q L j ≤ ‖centers (μ j) i t-centers (μ j) l t‖) ∧
    SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ j)) t ≤ d q L j*(ap/64)

/-- On a genuinely covered prefix the physical entry and every
expanding value are the actual ones. The simultaneous comparison and
strict geometric improvement require the ordinary expanding bound only
through its tested endpoint. -/
theorem at_endpoint {q L B K ap δ rn CQ Λ Rp Cpair Cgrow Cgeo Ctail Csched c Cfr sEnt bound rateBound
    Cz Mr ent A Cboot hStar tol ta sout Tplus ζ θ T : ℝ} {N : ℕ} {hq₀ : 1 < q}
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ : QuietData q L B δ rn CQ N eQ p)
    (hFamily : SelectedMaterialOrdinaryGeometry.OnFamily q L B K ap δ rn CQ Λ Cpair Cgrow Cgeo Ctail Csched c Cfr sEnt bound rateBound
      Cz Mr ent A Cboot hStar tol N p u eQ eT)
    (ψ : ℝ) (k : Fin (N+1)) (hk : (k:ℕ)<N) (φQ : ℝ → ℝ) (hφ : QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φQ)
    (hta : 0≤ta) (hsout : 0≤sout) (hζ₀ : 0≤ζ) (hζ₁ : ζ+(eta q L ((k:ℕ)+1))^2≤1)
    (hRp : 0<Rp) (hRrn : Rp<3*rn/4) (hRap : Rp≤ap/64) (hζ : ζ≤mStar/(32*Cz)) (hT₁ : T≤1) :
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let te := time ta (tau q L ((k:ℕ)+1)) sout
    let U := (T-te)/tau q L k
    let D := physicalDifference q L k μ
    te<T → T ≤ Csched*(∑ j ∈ Finset.Icc (k:ℕ) N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc ((k:ℕ)+1) N,tau q L j*(1+ell q L j)) →
    (∃ x ∈ Icc psiMinus psiPlus,∃ m : ℤ,relative (μ 1) k te θ φQ=x+(m:ℝ)*Real.pi) →
    (0<te → CompactThrough q L Ctail te ((k:ℕ)+1) (μ 1)) →
    (0<te → ∀ m, (k:ℕ)+1 ≤ m → m+1≤N → ThroughHorizon q L δ Ctail K te N m (Ω 1) (μ 1)) →
    (∀ t ∈ Icc (0:ℝ) T, region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Weak t) →
    DonorWindow q L δ rn ap K Rp Cpair Cgrow Cgeo Ctail Tplus ta sout ζ θ T N k (Ω 1) (μ 1) μ₀ u →
    |D te| ≤ (min (mStar/16) 1)*epsilon q L k ∧
    ∃ (Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ) (G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ),
      ClosedParameterData q L T k μ Φ ∧ ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T) ∧
      (∀ s ∈ Icc (0:ℝ) U,D (time te (tau q L k) s)=MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ))) s) ∧
      ((∀ t ∈ Icc te T,|D t|≤hStar) →
        (∀ s ∈ Icc (0:ℝ) U,‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖≤1/2) ∧
        SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te U bound rateBound k μ Φ G ∧
        Prefix q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G ∧
        CurrentConcentrationData q L δ rn c CQ Cfr hStar sEnt te U k Ω μ ∧ region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Strict T) := by
  dsimp only
  intro hLT hSchT hSchE hPhase hPrev hDeep hWeak hDonor
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let τ := tau q L k
  let τD := tau q L ((k:ℕ)+1)
  let te := time ta τD sout
  let U := (T-te)/τ
  let S := (T-te)/τD
  have hτ := tau_pos q L k
  have hτD := tau_pos q L ((k:ℕ)+1)
  have hte : 0≤te := add_nonneg hta (mul_nonneg hτD.le hsout)
  have hT := hte.trans_lt hLT
  have hS : 0<S := div_pos (sub_pos.mpr hLT) hτD
  have hU : 0<U := div_pos (sub_pos.mpr hLT) hτ
  have hEnd : te+τD*S=T := by dsimp only [S];rw [mul_div_cancel₀ _ hτD.ne'];ring
  have hEndU : time te τ U=T := by dsimp only [U,time];rw [mul_div_cancel₀ _ hτ.ne'];ring
  have hUS : U=timeRatio q L k*S := by
    change (T-te)/τ=(τD/τ)*((T-te)/τD)
    rw [div_mul_div_comm,mul_comm τD (T-te),mul_div_mul_right _ _ (show τD≠0 from hτD.ne')]
  obtain ⟨hGrow,hStage,hFull,hCover,hHigh⟩ := hDonor
  have hLow (t : ℝ) (ht : t∈Icc (0:ℝ) T) (j : ℕ) (hj : j≤(k:ℕ)) :=
    hWeak t ht ⟨j,Nat.lt_succ_of_le hj⟩
  obtain ⟨Φ,G,hClosed,hCoarse,hEntry,_,hQuery⟩ := hFamily ψ θ k hk hT hT₁ hta hsout hS hζ₀ hζ₁ hRp hRrn hRap
    hGrow hEnd.le hSchT hSchE hStage hFull (hEnd.symm ▸ hCover)
    (fun t ht j hj=>by
      by_cases hjk : j≤(k:ℕ)
      · exact (hLow t ht j hjk).2.1
      · exact (hHigh t ht j hj (lt_of_not_ge hjk)).1)
    (fun t ht j hj=>(hLow t ht j hj).2.2.2) (fun t ht j hj=>(hLow t ht j hj).1)
    (fun t ht j hj hlt=>(hHigh t ht j hj hlt).2.1) (fun t ht j hj hlt=>(hHigh t ht j hj hlt).2.2)
    (fun t ht j hj=>(hLow t ht j hj).2.2.1) hPrev hDeep
  have hTime (s : ℝ) (hs : s∈Icc (0:ℝ) U) : time te τ s ∈ Icc te T :=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),(add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans_eq hEndU⟩
  have hTrace (s : ℝ) (hs : s∈Icc (0:ℝ) U) :
      physicalDifference q L k μ (time te τ s)=MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ))) s := by
    apply actualDifference_trace Φ
    intro h
    have ht := hTime s hs
    fin_cases h
    · exact interior_subset (hQ.2.2.2.2.2.2.2.2.2.2 _ ⟨hte.trans ht.1,ht.2.trans hT₁⟩ k).1
    · exact (hLow _ ⟨hte.trans ht.1,ht.2⟩ k le_rfl).2.2.2
  have hZero := hTrace 0 ⟨le_rfl,hU.le⟩
  rw [show time te τ 0=te by simp [time]] at hZero
  refine ⟨(congrArg abs hZero).le.trans (((ReceiverFineFeedbackPayment.entry_components q L (1/4) Λ te k μ Φ G).2.1).trans hEntry),
    Φ,G,hClosed,hCoarse,hTrace,?_⟩
  intro hLevel
  obtain ⟨hX,hW,hP,hEdge⟩ := hQuery φQ hφ hζ hPhase U hU.le hUS.le
    (fun s hs=>(congrArg abs (hTrace s hs)).ge.trans (hLevel _ (hTime s hs)))
  obtain ⟨hCon,hStrict⟩ := hEdge (hEndU.symm ▸ hT)
  refine ⟨hX,hW,hP,hCon,?_⟩
  intro j
  have hj := Nat.le_of_lt_succ j.isLt
  have h := hStrict ⟨j,Nat.lt_succ_of_le (hj.trans hk.le)⟩ hj
  rw [hEndU] at h
  exact h

end EulerLean.Patch.OriginalMaterialDonorQuery
