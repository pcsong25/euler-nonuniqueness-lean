import EulerLean.Patch.HierarchySharedVelocity

/-!
# Shared-field drift on two current observation balls

Source: PDF page 31, the shared-source part of the first inequality of (4.3).
The actual doubled observation balls have mutual diameter at most twice
the larger hierarchy radius. Combining this with the exact two-endpoint
kernel comparison gives the physical shared-field drift, with every shared
source retained. No segment between configurations is assumed source-free.
The same current translation is used at both endpoints. This is a spatial
ingredient for the material estimate, not a time derivative or bootstrap.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyObservationDiameter
open Set MeasureTheory

theorem distance_bound {L δ:ℝ} (hδ:0≤δ) (hδmax:δ≤1/64) (n k:ℕ) (Z x x':Plane)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx':x'∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k)):
    ‖x-x'‖≤2*max (Scales.R L n) (Scales.R L k):=by
  let R:=Scales.R L n
  let S:=Scales.R L k
  let M:=max R S
  have hR:0≤R:=(Scales.R_pos L n).le
  have hS:0≤S:=(Scales.R_pos L k).le
  have hRM:R≤M:=le_max_left _ _
  have hSM:S≤M:=le_max_right _ _
  have hM:0≤M:=hR.trans hRM
  have hc:‖(Z+(R:Plane))-(Z+(S:Plane))‖≤M:=by
    have he:(Z+(R:Plane))-(Z+(S:Plane))=((R-S:ℝ):Plane):=by push_cast;abel
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have ha:‖x-(Z+(R:Plane))‖≤2*δ*R:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
  have hb:‖(Z+(S:Plane))-x'‖≤2*δ*S:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hx'
  have ht:‖x-x'‖≤‖x-(Z+(R:Plane))‖+
      ‖(Z+(R:Plane))-(Z+(S:Plane))‖+‖(Z+(S:Plane))-x'‖:=by
    have he:x-x'=(x-(Z+(R:Plane)))+((Z+(R:Plane))-(Z+(S:Plane)))+((Z+(S:Plane))-x'):=by abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hδR:=mul_le_mul_of_nonneg_left hRM (show 0≤2*δ by positivity)
  have hδS:=mul_le_mul_of_nonneg_left hSM (show 0≤2*δ by positivity)
  have hδM:=mul_le_mul_of_nonneg_right hδmax hM
  change ‖x-x'‖≤2*M
  nlinarith

theorem shared_drift_bound {q L δ:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k N:ℕ} (hnN:n≤N) (hkN:k≤N) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (Z x x':Plane)
    (hμ:∀j≤N,∀i,Integrable (μ j i) volume)
    (hpos:∀j≤N,∀i,∀ᵐy ∂(volume:Measure Plane),0≤μ j i y)
    (hmass:∀j≤N,∀i,(∫y:Plane,μ j i y)=1)
    (hcarrier:∀j≤N,∀i,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hx':x'∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k)):
    ‖HierarchySharedVelocity.field q L N n k ε μ x-
      HierarchySharedVelocity.field q L N n k ε μ x'‖≤
      128*Scales.h L^Scales.beta q*max (Scales.R L n) (Scales.R L k):=by
  have hv:=(HierarchySharedVelocity.difference_bound hq hL hsep hδ hδmax hnN hkN
    ε hε μ Z x x' hμ hpos hmass hcarrier hx hx').2
  exact hv.trans ((mul_le_mul_of_nonneg_left (distance_bound hδ hδmax n k Z x x' hx hx')
    (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)).trans_eq (by ring))

end EulerLean.Patch.HierarchyObservationDiameter
