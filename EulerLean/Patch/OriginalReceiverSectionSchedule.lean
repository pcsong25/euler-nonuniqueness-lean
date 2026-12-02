import EulerLean.Scales.OriginalSectionSchedule
import EulerLean.Patch.StoppedWeightedReceiverCrossing
import EulerLean.Patch.SourceNormalizationJetsC1

/-! The same constant in (6.14) pays the first receiver from the top,
every subsequent receiver, and the original compact arc. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalReceiverSectionSchedule
open Scales SourceNormalizationJetsC1 StoppedWeightedReceiverCrossing

/-- Choose the coefficient before the hierarchy scale, with separate
entrance times for the two donor estimates and one uniform arc length. -/
def coefficient (lam c hStar Tplus : ℝ) (entrance : Fin 2 → ℝ) : ℝ :=
  max (schedule lam (entrance 0) c hStar) (schedule lam (entrance 1) c hStar) + Tplus

theorem coefficient_nonneg {lam c hStar Tplus : ℝ} {entrance : Fin 2 → ℝ}
    (he : 0 ≤ entrance 0) (hT : 0 ≤ Tplus) : 0 ≤ coefficient lam c hStar Tplus entrance := by
  have h₀ : 0 ≤ schedule lam (entrance 0) c hStar :=
    (by linarith only [he] : 0 ≤ entrance 0+1).trans (le_max_left _ _)
  exact add_nonneg (h₀.trans (le_max_left _ _)) hT

/-- From the single previous completed section time obtain the physical
deadline, all inclusive bounds required by the comparison, and (6.14)
after any receiver and following arc within their proved durations. -/
theorem from_previous_section {q L lam c hStar Tplus te : ℝ} {entrance : Fin 2 → ℝ}
    (i : Fin 2) {n N : ℕ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hn : n<N)
    (he : 0 ≤ entrance 0) (hT : 0 ≤ Tplus) :
    let C := coefficient lam c hStar Tplus entrance
    let V := schedule lam (entrance i) c hStar*(1+ell q L n)
    let H := time te (tau q L n) V
    te ≤ C*OriginalSectionSchedule.duration q L (n+1) N →
    C*OriginalSectionSchedule.duration q L n N < 1 →
    H < 1 ∧ H ≤ C*(∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j)) ∧
    te ≤ C*(∑ j ∈ Finset.Icc (n+1) N,tau q L j*(1+ell q L j)) ∧
    ∀ v ≤ V, ∀ sArc ≤ Tplus,
      time (time te (tau q L n) v) (tau q L n) sArc ≤ C*OriginalSectionSchedule.duration q L n N := by
  dsimp only
  intro hPrevious hUnit
  have hC := coefficient_nonneg (lam:=lam) (c:=c) (hStar:=hStar) he hT
  have hCoeff : schedule lam (entrance i) c hStar+Tplus ≤ coefficient lam c hStar Tplus entrance := by
    unfold coefficient
    apply add_le_add_left
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hH := OriginalSectionSchedule.advance (v:=schedule lam (entrance i) c hStar*(1+ell q L n))
    (sArc:=0) hq hL hn hT hCoeff hPrevious le_rfl hT
  rw [add_zero] at hH
  refine ⟨hH.trans_lt hUnit,hH.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hq hL n N) hC),
    hPrevious.trans (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hq hL (n+1) N) hC),?_⟩
  intro v hv s hs
  simpa only [time,mul_add,add_assoc] using (OriginalSectionSchedule.advance hq hL hn hT hCoeff hPrevious hv hs)

end EulerLean.Patch.OriginalReceiverSectionSchedule
