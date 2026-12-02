import EulerLean.Scales.Margins
import EulerLean.Foundation.PlaneMeasure

/-!
# Actual clearance between stopped hierarchy configurations

Source: PDF pages 28--31, Definition 4.1(1) and the separation preceding
Lemma 4.2. The CURRENT localization balls share one arbitrary translation
Z. Gaussian scale separation and delta_loc <= 1/64 give a genuine gap on
the doubled receiving ball, uniformly in both distinct indices. The final
lemma transfers the actual AE source carrier to an ACTIVE-source pole gap,
as needed by off-source differentiation under the canonical integral.

No initial-time restriction, prescribed crossing, stage transition,
exterior estimate, source norm or space-time regularity is assumed here.
One may apply these pointwise geometric statements at each time of the
SAME stopped interval, with the SAME moving translation Z(t).
-/

noncomputable section
namespace EulerLean.Patch.StoppedHierarchySeparation
open Set MeasureTheory
open scoped ENNReal

theorem radius_antitone {L:ℝ} (hL:0≤L) : Antitone (Scales.R L) := by
  intro n m hnm
  rw [Scales.R,Scales.R]
  apply Real.exp_le_exp.mpr
  have hs : (n:ℝ)^2≤(m:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hnm) 2
  nlinarith [mul_nonneg hL (sub_nonneg.mpr hs)]

theorem finer_radius_le_eighth {L:ℝ} (hL:Real.log 8≤L) {n k:ℕ} (hnk:n<k):
    Scales.R L k≤Scales.R L n/8 := by
  have hmon := radius_antitone (Scales.L_pos_of_log_eight_le hL).le (Nat.succ_le_of_lt hnk)
  have hs := (div_le_iff₀ (Scales.R_pos L n)).mp (Scales.radialRatio_le_one_eighth hL n)
  exact hmon.trans (by nlinarith only [hs])

theorem ordered_ball_gap {δ R S:ℝ} (_hδ:0≤δ) (hδmax:δ≤1/64)
    (hR:0≤R) (hS:0≤S) (hSR:S≤R/8) (Z x y:Plane)
    (hx:x∈Metric.closedBall (Z+(R:Plane)) (2*δ*R))
    (hy:y∈Metric.closedBall (Z+(S:Plane)) (2*δ*S)) :
    R/2≤‖x-y‖ := by
  have hRS:S≤R := by linarith
  have he : (Z+(R:Plane))-(Z+(S:Plane))=((R-S:ℝ):Plane) := by push_cast; abel
  have hn:‖(Z+(R:Plane))-(Z+(S:Plane))‖=R-S := by
    rw [he,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hRS)]
  have hx':‖(Z+(R:Plane))-x‖≤2*δ*R := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hx
  have hy':‖y-(Z+(S:Plane))‖≤2*δ*S := by
    simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
  have ht: R-S≤‖(Z+(R:Plane))-x‖+‖x-y‖+‖y-(Z+(S:Plane))‖ := by
    rw [←hn]
    have heq : (Z+(R:Plane))-(Z+(S:Plane))=
        ((Z+(R:Plane))-x)+(x-y)+(y-(Z+(S:Plane))) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hδR := mul_le_mul_of_nonneg_right hδmax hR
  have hδS := mul_le_mul_of_nonneg_right hδmax hS
  nlinarith

theorem ball_gap {L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k:ℕ} (hnk:n≠k) (Z x y:Plane)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hy:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)) :
    max (Scales.R L n) (Scales.R L k)/2≤‖x-y‖ := by
  have hy2:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k) :=
    Metric.closedBall_subset_closedBall (by nlinarith [mul_nonneg hδ (Scales.R_pos L k).le]) hy
  rcases lt_or_gt_of_ne hnk with hlt|hgt
  · have hr := finer_radius_le_eighth hL hlt
    have hmax:max (Scales.R L n) (Scales.R L k)=Scales.R L n :=
      max_eq_left (by linarith [Scales.R_pos L n])
    rw [hmax]
    exact ordered_ball_gap hδ hδmax (Scales.R_pos L n).le (Scales.R_pos L k).le hr Z x y hx hy2
  · have hr := finer_radius_le_eighth hL hgt
    have hmax:max (Scales.R L n) (Scales.R L k)=Scales.R L k :=
      max_eq_right (by linarith [Scales.R_pos L k])
    rw [hmax,norm_sub_rev]
    exact ordered_ball_gap hδ hδmax (Scales.R_pos L k).le (Scales.R_pos L n).le hr Z y x hy2 hx

theorem active_source_gap {L δ:ℝ} (hL:Real.log 8≤L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n k:ℕ} (hnk:n≠k) (Z x:Plane) {μ:Plane→ℝ}
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hcarrier:∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ y=0):
    ∀ᵐy ∂(volume:Measure Plane), μ y≠0→
      max (Scales.R L n) (Scales.R L k)/2≤‖x-y‖ := by
  filter_upwards [hcarrier] with y hy hμ
  have hmem:y∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k) := by
    by_contra hn
    exact hμ (hy hn)
  exact ball_gap hL hδ hδmax hnk Z x y hx hmem

end EulerLean.Patch.StoppedHierarchySeparation
