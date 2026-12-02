import EulerLean.Patch.WienerRadiusRestriction
import EulerLean.Patch.WienerLogDifference

/-!
# Honest terminal right-Dini control of a clamped coefficient graph

Source PDF27 (3.17). Only the coefficient curve is held fixed after the
actual terminal time; the analytic radius continues to decrease. A TRUE
weighted sum at the endpoint dominates every future weighted row before
its norm is compared. Hence the positive right quotient is nonpositive
at that endpoint. The original interior Dini estimate transfers through
the clamp and gives the full closed-time conclusion, without any future
PDE, norm derivative, regularity or endpoint time-jet assumption.
-/

noncomputable section
namespace EulerLean.Patch.WienerTerminalDini
open Set Filter CircularMultiplier
open scoped Topology

def terminalNorm (κ Λ δ H:ℝ) (k:ℕ) (F:ℝ→ℤ→ℂ) (t:ℝ):ℝ:=
  wienerNorm (κ-Λ*t-δ) k (F (min t H))

theorem terminalNorm_eq {κ Λ δ H t:ℝ} {k:ℕ} {F:ℝ→ℤ→ℂ} (ht:t≤H):
    terminalNorm κ Λ δ H k F t=wienerNorm (κ-Λ*t-δ) k (F t):=by
  simp only [terminalNorm,min_eq_left ht]

theorem endpoint_bound {κ Λ δ H h:ℝ} {k:ℕ} {F:ℝ→ℤ→ℂ} (hΛ:0≤Λ)
    (hSum:Summable (fun m=>weight (κ-Λ*H-δ) k m*‖F H m‖)) (hh:0<h):
    Summable (fun m=>weight (κ-Λ*(H+h)-δ) k m*‖F (min (H+h) H) m‖) ∧
      terminalNorm κ Λ δ H k F (H+h)≤terminalNorm κ Λ δ H k F H ∧
      (terminalNorm κ Λ δ H k F (H+h)-terminalNorm κ Λ δ H k F H)/h≤0:=by
  have hRadius:κ-Λ*(H+h)-δ≤κ-Λ*H-δ:=by nlinarith only [mul_nonneg hΛ hh.le]
  have hTerm (m:ℤ):weight (κ-Λ*(H+h)-δ) k m*‖F H m‖≤
      weight (κ-Λ*H-δ) k m*‖F H m‖:=
    mul_le_mul_of_nonneg_right (WienerRadiusRestriction.weight_mono hRadius k m) (norm_nonneg _)
  have hNew:=hSum.of_nonneg_of_le (fun m=>mul_nonneg (weight_pos _ k m).le (norm_nonneg _)) hTerm
  have hMin:min (H+h) H=H:=min_eq_right (by linarith only [hh])
  have hBound:terminalNorm κ Λ δ H k F (H+h)≤terminalNorm κ Λ δ H k F H:=by
    simp only [terminalNorm,hMin,min_self]
    exact Summable.tsum_le_tsum hTerm hNew hSum
  refine ⟨?_,hBound,div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hBound) hh.le⟩
  simpa only [hMin] using hNew

theorem dini_on_closed {κ Λ δ H C:ℝ} {k:ℕ} {F:ℝ→ℤ→ℂ} {Δ:ℝ→ℝ}
    (hH:0≤H) (hΛ:0≤Λ) (hC:0≤C)
    (hDelta:∀t∈Icc (0:ℝ) H,0≤Δ t)
    (hSum:Summable (fun m=>weight (κ-Λ*H-δ) k m*‖F H m‖))
    (hInterior:∀t∈Ico (0:ℝ) H,∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (wienerNorm (κ-Λ*(t+h)-δ) k (F (t+h))-wienerNorm (κ-Λ*t-δ) k (F t))/h≤
        C*(wienerNorm (κ-Λ*t-δ) k (F t)+Δ t)+e):
    ∀t∈Icc (0:ℝ) H,∀e>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (terminalNorm κ Λ δ H k F (t+h)-terminalNorm κ Λ δ H k F t)/h≤
        C*(terminalNorm κ Λ δ H k F t+Δ t)+e:=by
  intro t ht e he
  rcases lt_or_eq_of_le ht.2 with htH|htEq
  · have hNear:∀ᶠh:ℝ in 𝓝[>] 0,h<H-t:=
      (show ∀ᶠh:ℝ in 𝓝 (0:ℝ),h<H-t from Iio_mem_nhds (sub_pos.mpr htH)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hInterior t ⟨ht.1,htH⟩ e he,hNear] with h hineq hnear
    rw [terminalNorm_eq (by linarith only [hnear]:t+h≤H),terminalNorm_eq ht.2]
    exact hineq
  · subst t
    have hDH:=hDelta H ⟨hH,le_rfl⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hEndpoint:=(endpoint_bound hΛ hSum hh).2.2
    have hNonneg:0≤terminalNorm κ Λ δ H k F H:=by
      apply tsum_nonneg
      intro m
      exact mul_nonneg (weight_pos _ _ _).le (norm_nonneg _)
    exact hEndpoint.trans (by positivity)

end EulerLean.Patch.WienerTerminalDini
