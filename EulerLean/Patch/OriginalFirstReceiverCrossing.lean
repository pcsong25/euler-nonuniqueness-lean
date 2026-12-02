import EulerLean.Patch.OriginalTopReceiverEntry
import EulerLean.Patch.OriginalReceiverSectionSchedule

/-! The first active receiver starts at the original finest section at
physical zero. One fixed phase lift and one original Euler family
cover the entire shooting interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalFirstReceiverCrossing
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1 CorrectedEnergyStatic
open ClusterCorrectedTransport HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open ReceiverShootingPhaseInterval OriginalReceiverStoppedCharts WeightedWienerSpace ReceiverFineWeightedIntegral
open HierarchyQuietSelectedCurrentConcentrationC1 ReceiverMaterialSupremum SelectedMaterialSignedGrowth
open StoppedWeightedReceiverCrossing OriginalMaterialDonorQuery PresectionReceiverTail PresectionDonorCoverage


open HierarchyQuietSelectedInitialMeanC1

/-- The signed first level, strict joint geometry, current concentration
and both material estimates on the original stopped history. -/
def Section (q L δ rn c CQ Cfr sEnt Λ te ent V θ ζ tol Cz Mr A Cboot hStar bound rateBound : ℝ)
    (N k : ℕ) (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (μ₀ : ℕ → Fin 4 → Plane → ℝ) (u : ℝ → VortexState) (φQ : ℝ → ℝ) : Prop :=
    let D := physicalDifference q L k μ
    let W := region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Weak
    let I := region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Strict
    ∃ v ∈ Ioo ent V,
      let T := time te (tau q L k) v
      D T=hStar ∧ (∀ t ∈ Icc (0:ℝ) T,W t) ∧ (∀ t ∈ Icc te T,I t) ∧
      (∀ t ∈ Ico te T,|D t|<hStar) ∧
      (∀ s ∈ Icc (0:ℝ) v,-hStar<D (time te (tau q L k) s) ∧ |D (time te (tau q L k) s)|≤hStar) ∧
      CurrentConcentrationData q L δ rn c CQ Cfr hStar sEnt te v k Ω μ ∧
      ∃ (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ) (G : Fin k → Fin 4 → Fin 2 → ℝ → Space ℤ),
        ClosedParameterData q L T k μ Φ ∧ ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T) ∧
        (∀ s ∈ Icc (0:ℝ) v,‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖≤1/2) ∧
        SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te v bound rateBound k μ Φ G ∧
        Prefix q L Λ te v θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G

/-- For the top-to-first-receiver step only the actual top donor is
needed on each tested weak prefix. The exact physical schedule and the
original input phase are derived from the initialized family. -/
theorem on_initial_angles {q L B K ap δ rn CQ Λ Rp Cp Cg Cgeo Ctail c Cfr sEnt bound rateBound
    Cz Mr A Cboot hStar tol Tplus : ℝ} {entrance : Fin 2 → ℝ} {N : ℕ} {hq₀ : 1<q}
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ : QuietData q L B δ rn CQ N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hMatch : LowerMatchingData q L B N p u eQ eT) (hMean : InitialMeanData q L B N p u eT)
    (hq : 3≤q) (hL : Real.log 8≤L) (hWidth : ∀ j : ℕ,B*ReferenceBox.width q L j<1/16)
    (hRp : 0<Rp) (hRrn : Rp<3*rn/4) (hRap : Rp≤ap/64)
    (hh : 0<hStar) (he : 0≤entrance 0) (hArc : 0≤Tplus) (hCz : 1≤Cz)
    (hTol : tol≤mStar/(32*(1+Cboot))) (k : Fin (N+1)) (hk : (k:ℕ)+1=N)
    (hε : 0<epsilon q L k) (hε₁ : epsilon q L k≤1) (hMargin : (min (mStar/16) 1)*epsilon q L k<hStar)
    (hη : (eta q L N)^2≤1) :
    let Csched := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus entrance
    let V := schedule lambda (entrance 0) cw hStar*(1+ell q L k)
    SelectedMaterialOrdinaryGeometry.OnFamily q L B K ap δ rn CQ Λ Cp Cg Cgeo Ctail Csched c Cfr sEnt bound rateBound
      Cz Mr (entrance 0) A Cboot hStar tol N p u eQ eT →
    Csched*OriginalSectionSchedule.duration q L k N<1 →
    (∀ ψ T : ℝ,0<T → T≤1 →
      let Ω := (eT ψ).vorticity
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
      let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      (∀ t ∈ Icc (0:ℝ) T,region q L δ rn CQ k Ω μ μ₀ Weak t) →
      DonorWindow q L δ rn ap K Rp Cp Cg Cgeo Ctail 0 0 0 0 ψ T N k Ω μ μ₀ u) →
    ∃ φ : ℝ → ℝ,QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ ∧
    ∀ x ∈ Icc psiMinus psiPlus,
      let ψ := x-φ 0-Real.pi/4
      let Ω := fun b : Fin 2 => if b=0 then (eQ p).vorticity else (eT ψ).vorticity
      let μ := fun b : Fin 2 => if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
      let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      relative (μ 1) k 0 ψ φ=x ∧ Section q L δ rn c CQ Cfr sEnt Λ 0 (entrance 0) V ψ 0 tol Cz Mr A Cboot hStar bound rateBound N k Ω μ μ₀ u φ := by
  dsimp only
  intro hFamily hUnit hDonor
  have hklt : (k:ℕ)<N := by omega
  obtain ⟨φ,hφ,hEntry⟩ := OriginalTopReceiverEntry.at_physical_zero p u eQ eT hQ hTag hMatch hMean hL hWidth k hklt
  refine ⟨φ,hφ,?_⟩
  intro x hx
  let ψ := x-φ 0-Real.pi/4
  obtain ⟨_,_,hAngle,hStrict,hWeak⟩ := hEntry x
  let C := OriginalReceiverSectionSchedule.coefficient lambda cw hStar Tplus entrance
  have hPrevious : (0:ℝ)≤C*OriginalSectionSchedule.duration q L ((k:ℕ)+1) N := by rw [hk,OriginalSectionSchedule.top,mul_zero]
  obtain ⟨hTime,hSchH,hSchE,_⟩ := OriginalReceiverSectionSchedule.from_previous_section (lam:=lambda) (c:=cw) (hStar:=hStar)
    0 hq hL hklt he hArc hPrevious hUnit
  have hζ : (0:ℝ)≤mStar/(32*Cz) := div_nonneg ReceiverShootingPhaseInterval.properties.1.le (by linarith only [hCz])
  have hζ₁ : 0+(eta q L ((k:ℕ)+1))^2≤1 := by simpa only [hk,zero_add] using hη
  have hCross := OriginalJointPositiveCrossing.on_original_tags (Rp:=Rp) (ta:=0) (sout:=0) (Tplus:=0) (θ:=ψ)
    p u eQ eT hQ hTag hFamily ψ k hklt φ hφ hε hε₁ hMargin hh he le_rfl le_rfl le_rfl hζ₁ hRp hRrn hRap hζ hTol
  simp only [time,mul_zero,add_zero,zero_add] at hCross
  simp only [time,zero_add] at hTime hSchH
  refine ⟨hAngle,?_⟩
  unfold Section
  simp only [time,zero_add]
  apply hCross hTime.le hSchH hSchE
  · exact ⟨x,hx,0,by simpa only [ψ,if_neg (by decide : (1:Fin 2)≠0),Int.cast_zero,zero_mul,add_zero] using hAngle⟩
  · exact fun h=>False.elim (lt_irrefl _ h)
  · exact fun h=>False.elim (lt_irrefl _ h)
  · exact hWeak
  · exact hStrict
  · intro T hT hW
    exact hDonor ψ T hT.1 (hT.2.trans hTime.le) hW

end EulerLean.Patch.OriginalFirstReceiverCrossing
