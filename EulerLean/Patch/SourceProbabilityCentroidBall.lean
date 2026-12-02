import EulerLean.Patch.CenteredDensityEstimate

/-!
# The actual probability centroid belongs to its genuine AE carrier ball

Source PDF p.34, the macro-carrier improvement. Current positivity,
unit mass and an honest finite carrier first give genuine weighted
first integrability. Only afterward is the centered integral rewritten
and bounded. The literal raw centroid therefore lies in the SAME closed
ball. No moment, centroid, flow, concentration or localization certificate
is input; current transport properties can supply these static premises.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceProbabilityCentroidBall
open Set Filter MeasureTheory

/-- First integrability precedes the genuine centroid bound and membership. -/
theorem centroid_mem_closedBall {μ:Plane→ℝ} (h1:MemLp μ 1 volume) (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐx∂(volume:Measure Plane),0≤μ x) (hmass:(∫x:Plane,μ x)=1)
    {b:Plane} {R:ℝ} (hR:0≤R)
    (hcarrier:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall b R→μ x=0):
    Integrable (fun x:Plane=>μ x • x) volume ∧
      ‖(∫x:Plane,μ x • x)-b‖≤R ∧
      (∫x:Plane,μ x • x)∈Metric.closedBall b R:=by
  have hFirst:Integrable (fun x:Plane=>μ x • x) volume:=
    CenteredDensityEstimate.integrable_weighted hTop hcarrier continuousOn_id
  have hi:Integrable μ volume:=memLp_one_iff_integrable.mp h1
  have hShift:Integrable (fun x:Plane=>μ x • (x-b)) volume:=by
    simpa only [smul_sub,Pi.sub_def] using hFirst.sub (hi.smul_const b)
  have hEq:(∫x:Plane,μ x • (x-b))=(∫x:Plane,μ x • x)-b:=by
    simp_rw [smul_sub]
    rw [integral_sub hFirst (hi.smul_const b),integral_smul_const,hmass,one_smul]
  have hPoint:∀ᵐx∂(volume:Measure Plane),‖μ x • (x-b)‖≤R*μ x:=by
    filter_upwards [hpos,hcarrier] with x hp hc
    by_cases hx:x∈Metric.closedBall b R
    · have hn:=Metric.mem_closedBall.mp hx
      rw [dist_eq_norm] at hn
      rw [norm_smul,Real.norm_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left hn hp).trans_eq (mul_comm _ _)
    · rw [hc hx,zero_smul,norm_zero]
      exact mul_nonneg hR le_rfl
  have hBound:‖(∫x:Plane,μ x • x)-b‖≤R:=by
    rw [←hEq]
    have hh:=norm_integral_le_of_norm_le (hi.const_mul R) hPoint
    simpa only [integral_const_mul,hmass,mul_one] using hh
  exact ⟨hFirst,hBound,Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hBound)⟩

end EulerLean.Patch.SourceProbabilityCentroidBall
