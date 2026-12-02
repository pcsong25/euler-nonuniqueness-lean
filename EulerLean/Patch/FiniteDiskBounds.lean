import EulerLean.Patch.TranslatedDiskLp

/-!
# Actual uniform heights and compact carriers of the literal finite disk data

Source PDF67–68, bounded finite data for Corollary6.6; Section6.3 common
initial-carrier ingredients. The original normalized translated open disks
have actual pointwise height bounds. The true finite signed sum therefore
has a center-independent L-infinity bound, proved before the raw ENNReal
bound is used. No disjointness or assigned infinity norm is required.

Actual center and radius bounds give pointwise zero outside the SAME
closed carrier ball, then genuine compact TOPOLOGICAL support by closure.
These are data statements, not Euler/flow/section continuity or the
infinite strong common datum. The full Corollary6.6 remains open.
-/

noncomputable section
namespace EulerLean.Patch.FiniteDiskBounds
open Set Filter MeasureTheory TranslatedDiskLp
open scoped ENNReal Topology

theorem norm_density_le (η:ℝ) (c x:Plane):
    ‖density η c x‖≤(Real.pi*η^2)⁻¹:=by
  rw [density,Real.norm_of_nonneg (DiskDensity.density_nonneg η (x+ -c))]
  exact DiskDensity.density_le η (x+ -c)

theorem norm_finiteDensity_le {J:Type*} (s:Finset J) (η Γ:J→ℝ) (c:J→Plane) (x:Plane):
    ‖finiteDensity s η Γ c x‖≤∑j∈s,|Γ j| *(Real.pi*(η j)^2)⁻¹:=by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_density_le (η j) (c j) x) (abs_nonneg _)

theorem memLp_top_bound {J:Type*} (s:Finset J) (η Γ:J→ℝ) (c:J→Plane):
    eLpNorm (finiteDensity s η Γ c) ⊤ volume≤
      ENNReal.ofReal (∑j∈s,|Γ j| *(Real.pi*(η j)^2)⁻¹):=by
  exact eLpNormEssSup_le_of_ae_bound
    (Eventually.of_forall (norm_finiteDensity_le s η Γ c))

theorem zero_outside {J:Type*} (s:Finset J) (η Γ:J→ℝ) (c:J→Plane) {B a:ℝ}
    (hc:∀j∈s,‖c j‖≤B) (hη:∀j∈s,η j≤a) (x:Plane)
    (hx:x∉Metric.closedBall (0:Plane) (B+a)) : finiteDensity s η Γ c x=0:=by
  apply Finset.sum_eq_zero
  intro j hj
  have hz:density (η j) (c j) x=0:=by
    apply DiskDensity.density_of_notMem
    intro hm
    have hn:‖x-c j‖<η j:=by simpa only [Metric.mem_ball,dist_zero_right,sub_eq_add_neg] using hm
    have ht:=norm_add_le (x-c j) (c j)
    rw [sub_add_cancel] at ht
    have hout:B+a<‖x‖:=by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
    linarith [hc j hj,hη j hj]
  rw [hz,mul_zero]

theorem hasCompactSupport_finiteDensity {J:Type*} (s:Finset J) (η Γ:J→ℝ) (c:J→Plane)
    {B a:ℝ} (hc:∀j∈s,‖c j‖≤B) (hη:∀j∈s,η j≤a):
    HasCompactSupport (finiteDensity s η Γ c):=by
  apply (isCompact_closedBall (0:Plane) (B+a)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hout
  exact hx (zero_outside s η Γ c hc hη x hout)

end EulerLean.Patch.FiniteDiskBounds
