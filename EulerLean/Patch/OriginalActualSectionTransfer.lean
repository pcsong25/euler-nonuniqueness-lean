import EulerLean.Patch.OriginalAmplificationMeasuredArc
import EulerLean.Vortex.ExitMap

/-! A correction from the matched reference angle to the auxiliary
isolated direction of the measured four centroids changes the incoming
relative angle by exactly the same real amount. The lower clock, quiet
phase and physical center line remain those of the original solution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalActualSectionTransfer
open Set Euler Vortex ConfigurationField Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalDescendingPositiveSection OriginalFixedOrdinaryArcFamily
open MaterialCombinedGeometricStop MaterialReceiverSectionPhase OriginalReceiverStoppedCharts
open OriginalFirstReceiverCrossing OriginalSectionTimeContinuity OriginalMeasuredSectionContinuity
open OriginalPhysicalPhaseRestriction OriginalAmplificationState OriginalAmplificationAdvance
open OriginalAmplificationMeasuredArc SourceNormalizationJetsC1
open scoped Topology

def sectionState (q L ta sout : ℝ) (n : ℕ) (μ : Fin 4→ℝ→Plane→ℝ) : Configuration :=
  let ν := SourceNormalizationExteriorC1.components ta (tau q L n) (d q L n) μ
  fun i=>centers ν i sout-SourceRigidResidual.mean (fun j=>centers ν j sout)

theorem relative_change (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (k : ℕ) (t θ θ' : ℝ) (φ : ℝ→ℝ) :
    relative μ k t θ' φ=relative μ k t θ φ+(θ'-θ) := by
  unfold relative
  ring

/-- Bundle the paid time and angle laws, true outgoing stage and
measured direction on precisely the original surviving input interval. -/
theorem of_original_arcs {s : Settings} {N k : ℕ} {hq₀ : 1<s.q} (f : FiniteFamily s N hq₀) (shoot : ℝ→ℝ)
    (J : Frame) (hState : State f shoot (k+1) J) {arcTarget T₀ A₀ : ℝ} (sout θRef θ φ : ℝ→ℝ) :
    let clip := parameter J.left J.right hState.2.2.1.1.le
    let ψ := shoot ∘ clip
    let n := k+1
    let ta := positiveTime f ψ n
    let tout := fun x=>time (ta x) (tau s.q s.L n) (sout x)
    let ti := fun x=>exitTime s.q s.L n (J.donors x n)
    let μ := fun x=>f.tags (ψ x) 1
    let matched := fun x=>relative (μ x) k (tout x) (θRef x) φ
    ArcFamily f ψ k arcTarget sout →
    QuietLift s.q s.L k (QuietHierarchyInitialCarrier.tag f.quiet f.p) φ →
    Continuous θRef → Continuous θ → Continuous matched →
    (∀ x,|matched x-(A₀-tout x/tau s.q s.L n-tout x/tau s.q s.L k)|≤1/256) →
    (∀ x,|θ x-θRef x|≤1/256) →
    (∀ x,(Circle.exp (θ x) : Plane)=ExitMap.exitDirection (sectionState s.q s.L (ta x) (sout x) n (μ x n))) →
    (∀ x,∃ ζ≥(0:ℝ),ζ+(eta s.q s.L n)^2≤s.target ∧
      History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N k
        ⟨ta x,sout x,s.P.Tplus,s.P.Cgeometry,s.P.Rpair,s.P.Cpair,s.P.Cgrowth,ζ,Circle.exp (θ x)⟩
        (f.vorticities (ψ x) 1) (μ x) (f.initialTags (ψ x)) s.u) →
    (∀ x∈Icc J.left J.right,Timing s.q s.L T₀ n J.phase ti tout x) →
    ∃ (w : ℝ→Donor) (next : ℝ→ℝ),Measured f shoot k J w θ φ next T₀ A₀ ∧
      ∀ x∈Icc J.left J.right,((w x).rotation:Plane)=
        ExitMap.exitDirection (sectionState s.q s.L (ta x) (sout x) n (f.tags (shoot x) 1 n)) := by
  dsimp only
  intro hArc hφ hRef hθ hMatched hPrice hShift hActual hHistory hTiming
  let clip := parameter J.left J.right hState.2.2.1.1.le
  let ψ := shoot ∘ clip
  let n := k+1
  let ta := positiveTime f ψ n
  let tout := fun x=>time (ta x) (tau s.q s.L n) (sout x)
  let μ := fun x=>f.tags (ψ x) 1
  let matched := fun x=>relative (μ x) k (tout x) (θRef x) φ
  let next := fun x=>matched x+(θ x-θRef x)
  choose ζ hζ hE hHist using hHistory
  let w := fun x=>(⟨ta x,sout x,s.P.Tplus,s.P.Cgeometry,s.P.Rpair,s.P.Cpair,s.P.Cgrowth,ζ x,Circle.exp (θ x)⟩:Donor)
  have heq (x:ℝ) (hx:x∈Icc J.left J.right) : ψ x=shoot x := congrArg shoot (parameter_eq _ hx)
  have hNext : Continuous next := hMatched.add (hθ.sub hRef)
  refine ⟨w,next,⟨hNext.continuousOn,hφ,?_⟩,?_⟩
  · intro x hx
    have hp := heq x hx
    have hOld := hState.2.2.2.2.2 x hx
    have hOldT := hOld.2.2.2.2.2.2.2.2.2.2.1
    have hMeasured := hArc.2.2.2.2 x
    obtain ⟨_,_,_,_,_,_,hSo,_,_,_,hOutPos,hCost,hEntry,_⟩ := hMeasured
    have hTime : exitTime s.q s.L n (J.donors x n)≤ta x := by
      change _≤firstTime (physicalDifference s.q s.L n (f.tags (ψ x))) s.hStar
      rw [hp]
      exact hOldT.le
    have hOut : ta x≤tout x := by
      have hNonneg : 0≤sout x := (hHist x).2.1
      exact le_add_of_nonneg_right (mul_nonneg (tau_pos s.q s.L n).le hNonneg)
    refine ⟨rfl,rfl,rfl,rfl,rfl,hζ x,hE x,?_,hTime.trans hOut,hOutPos,hCost,?_,?_,hTiming x hx,?_⟩
    · change History s.q s.L s.δ s.rn s.ap s.K s.P.Ccover N k (w x) (f.vorticities (shoot x) 1)
        (f.tags (shoot x) 1) (f.initialTags (shoot x)) s.u
      rw [←hp]
      exact hHist x
    · change OriginalDescendingReceiverEntry.Entry s.q s.L s.δ s.rn s.ap s.C s.hStar (tout x) N k
        (f.vorticities (shoot x)) (f.tags (shoot x)) (f.initialTags (shoot x))
      rw [←hp]
      exact hEntry
    · change matched x+(θ x-θRef x)=relative (f.tags (shoot x) 1) k (tout x) (θ x) φ
      rw [←hp,relative_change (μ x) k (tout x) (θRef x) (θ x) φ]
    · change |next x-(A₀-tout x/tau s.q s.L n-tout x/tau s.q s.L k)|≤1/128
      rw [show next x-(A₀-tout x/tau s.q s.L n-tout x/tau s.q s.L k)=
        (matched x-(A₀-tout x/tau s.q s.L n-tout x/tau s.q s.L k))+(θ x-θRef x) by dsimp only [next];ring]
      exact (abs_add_le _ _).trans ((add_le_add (hPrice x) (hShift x)).trans (by norm_num))
  · intro x hx
    change (Circle.exp (θ x):Plane)=_
    rw [←heq x hx]
    exact hActual x

end EulerLean.Patch.OriginalActualSectionTransfer
