import EulerLean.Patch.NonselfCentroidBallSpatial

/-!
# Actual active-source gaps with variable geometric core allowances

Source PDF pp.28--32, the compact/arc and pair radii in Definition 4.1
and the geometric prerequisites of (4.5). Each index keeps its ORIGINAL
local allowance sigma and its actual carrier of radius sigma*d/32.
A single positive cGap below every sigma gives uniform actual pole gaps.
The local companion gap theorem is applied FIRST at sigma; only its
conclusion is lowered to cGap/2. No carrier is shrunk to cGap*d/32.

The result gives original nested-AE active/active gaps, companion gaps
on the observed sigma*d/4 receiver, and own radii at most d/32 when
sigma<=1. The arbitrary index set can be a finite hierarchy prefix or
any honest current family. No stage predicate, crossing, phase, norm,
PDE derivative, transport or desired analytic bound is assumed here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.VariableCoreActiveGaps
open Set MeasureTheory

/-- Preserve the actual local receiver and source carrier while lowering
only the proved pole gap. -/
theorem receiver_gap {cGap σ d : ℝ} (hc : 0<cGap) (hσ : cGap≤σ) (hd : 0<d)
    (b : Fin 4→Plane) (μ : Fin 4→Plane→ℝ) (i : Fin 4)
    (hsep : ∀ j∈Finset.univ.erase i, σ*d≤‖b i-b j‖)
    (hcarrier : ∀ j∈Finset.univ.erase i, ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (b j) (σ*d/32) → μ j y=0)
    {x : Plane} (hx : x∈Metric.closedBall (b i) (σ*d/4)) :
    ∀ j∈Finset.univ.erase i, ∀ᵐ y ∂(volume : Measure Plane),
      μ j y≠0 → (cGap/2)*d≤‖x-y‖ := by
  have hLocal := NonselfCentroidBallSpatial.active_gap (hc.trans_le hσ) hd b μ i hsep hcarrier hx
  have hLower : (cGap/2)*d≤(σ/2)*d :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hσ (by norm_num)) hd.le
  intro j hj
  exact (hLocal j hj).mono (fun y hy hn => hLower.trans (hy hn))

/-- Uniform actual support gaps for a family of variable local allowances.
The active-source quantifiers retain the original ordered pair of labels. -/
theorem properties {ι : Type*} {I : Set ι} {cGap : ℝ} (hc : 0<cGap)
    (d σ : ι→ℝ) (hd : ∀ k∈I, 0<d k)
    (hσ : ∀ k∈I, cGap≤σ k) (hσhi : ∀ k∈I, σ k≤1)
    (b : ι→Fin 4→Plane) (μ : ι→Fin 4→Plane→ℝ)
    (hsep : ∀ k∈I, ∀ i : Fin 4, ∀ j∈Finset.univ.erase i,
      σ k*d k≤‖b k i-b k j‖)
    (hcarrier : ∀ k∈I, ∀ i : Fin 4, ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (b k i) (σ k*d k/32) → μ k i y=0) :
    (∀ k∈I, ∀ i : Fin 4, ∀ᵐ y ∂(volume : Measure Plane), μ k i y≠0 →
      ∀ j∈Finset.univ.erase i, ∀ᵐ z ∂(volume : Measure Plane), μ k j z≠0 →
        (cGap/2)*d k≤‖y-z‖) ∧
    (∀ k∈I, ∀ i : Fin 4, ∀ x∈Metric.closedBall (b k i) (σ k*d k/4),
      ∀ j∈Finset.univ.erase i, ∀ᵐ y ∂(volume : Measure Plane), μ k j y≠0 →
        (cGap/2)*d k≤‖x-y‖) ∧
    ∀ k∈I, σ k*d k/32≤d k/32 := by
  have hReceiver (k : ι) (hk : k∈I) (i : Fin 4) {x : Plane}
      (hx : x∈Metric.closedBall (b k i) (σ k*d k/4)) :=
    receiver_gap hc (hσ k hk) (hd k hk) (b k) (μ k) i (hsep k hk i)
      (fun j _ => hcarrier k hk j) hx
  refine ⟨?_,fun k hk i x hx => hReceiver k hk i hx,?_⟩
  · intro k hk i
    have hσd : 0<σ k*d k := mul_pos (hc.trans_le (hσ k hk)) (hd k hk)
    filter_upwards [hcarrier k hk i] with y hy hn j hj
    have hyCore : y∈Metric.closedBall (b k i) (σ k*d k/32) := by
      by_contra hout
      exact hn (hy hout)
    have hyQuarter : y∈Metric.closedBall (b k i) (σ k*d k/4) :=
      Metric.closedBall_subset_closedBall (by linarith only [hσd]) hyCore
    exact hReceiver k hk i hyQuarter j hj
  · intro k hk
    have hBound := mul_le_mul_of_nonneg_right (hσhi k hk) (hd k hk).le
    simpa only [one_mul] using div_le_div_of_nonneg_right hBound (by norm_num : (0 : ℝ)≤32)

end EulerLean.Patch.VariableCoreActiveGaps
