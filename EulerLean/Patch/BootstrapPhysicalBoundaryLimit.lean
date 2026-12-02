import EulerLean.Patch.BootstrapMaterialRadius
import EulerLean.Patch.BootstrapNativePatchContinuity

/-! Endpoint closure of the genuinely improved physical monitors. These
lemmas pass earlier quantitative estimates to a first boundary; they do
not assume that a regime with OPEN support guards is a closed condition. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPhysicalBoundaryLimit
open Set Euler Vortex Scales BootstrapFinitePair BootstrapMaterialRadius

/-- A uniform earlier allowance extends to the endpoint for the literal
four-term patch quantity. Positivity then leaves the provisional factor2. -/
theorem patch_limit {q L a T C:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (ha:0≤a) (haT:a<T) (hT:T≤1)
    (hC:0<C)
    (hBound:∀t∈Ico a T,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t)≤C):
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (T/tau q L n) (tags h mode n i T)<2*C:=by
  have ht:T∈closure (Ico a T):=by rw [closure_Ico haT.ne];exact ⟨haT.le,le_rfl⟩
  have hc:=((BootstrapNativePatchContinuity.quantity_continuous h h3 mode n i)
    T ⟨ha.trans haT.le,hT⟩).mono (show Ico a T⊆Icc (0:ℝ) 1 from
      fun t ht=>⟨ha.trans ht.1,ht.2.le.trans hT⟩)
  have hh:=ContinuousWithinAt.closure_le ht hc continuousWithinAt_const hBound
  exact hh.trans_lt (by linarith only [hC])

/-- Earlier improved support at the SMALLER continuous radius gives a
strict carrier at the physical endpoint with the genuine positive gap. -/
theorem support_limit {q L a T gap:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq)
    (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4) (b:ℝ→Plane) (r:ℝ→ℝ)
    (hb:ContinuousOn b (Icc (0:ℝ) 1)) (hr:ContinuousOn r (Icc (0:ℝ) 1))
    (ha:0≤a) (haT:a<T) (hT:T≤1) (hg:0<gap)
    (hBound:∀t∈Ico a T,SourceEssentialSupport.essentialSupport (tags h mode n i t) ⊆
      Metric.ball (b t) (r t-gap)):
    SourceEssentialSupport.essentialSupport (tags h mode n i T) ⊆ Metric.ball (b T) (r T):=by
  have ht:T∈closure (Ico a T):=by rw [closure_Ico haT.ne];exact ⟨haT.le,le_rfl⟩
  have hSub:Ico a T⊆Icc (0:ℝ) 1:=fun t ht=>⟨ha.trans ht.1,ht.2.le.trans hT⟩
  have ht1:T∈Icc (0:ℝ) 1:=⟨ha.trans haT.le,hT⟩
  have hc:=((continuous_radius h h3 mode n i b hb) T ht1).mono hSub
  have hd:ContinuousWithinAt (fun t=>r t-gap) (Ico a T) T:=
    ((hr.sub continuousOn_const) T ht1).mono hSub
  have hh:radius h mode n i b T≤r T-gap:=ContinuousWithinAt.closure_le ht hc hd
    (fun t ht=>((support_ball_iff h h3 mode n i b (hSub ht)).mp (hBound t ht)).le)
  exact (support_ball_iff h h3 mode n i b ht1).mpr (hh.trans_lt (sub_lt_self _ hg))

end EulerLean.Patch.BootstrapPhysicalBoundaryLimit
