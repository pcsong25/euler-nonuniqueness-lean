import EulerLean.Patch.Definition41
import EulerLean.Patch.BootstrapFiniteMaterial
import EulerLean.Patch.OriginalHierarchyReferenceSpeed

/-!
# Reference speed in every stage of Proposition 4.5

The two point trajectories start at zero in their own canonical Euler
fields. A single hierarchy scale works before all cutoffs. At physical
time zero or at a stage change the same reference has the ordinary
derivative obtained from the complete finite velocity.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReferenceSpeed

open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial
open scoped ENNReal Topology

theorem in_all_stages {q L : ℝ} {N : ℕ} {hq : 1 < q} {h : Pair q L N hq} {H : ℝ}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Definition41.Reference}
    (hreg : Definition41.Regime C B r h H) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*alpha q*L)
    (mode : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H) :
    let Z := reference h mode
    HasDerivAt Z (canonicalVelocity ((h.evolution mode).vorticity t) (Z t)) t ∧
      ‖deriv Z t‖ ≤ 8*(∑ k ∈ Finset.range (N+1), Gamma q L k/R L k) ∧ ‖deriv Z t‖ ≤ 32*(Scales.h L)^beta q := by
  obtain ⟨h3, _, _, _, hg, _⟩ := hreg
  have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hg.1.2⟩
  obtain ⟨hf, hw, hTag⟩ := on_unit h h3 mode
  have hε (i : Fin 4) : |strength i| = 1 := by fin_cases i <;> norm_num [strength]
  apply OriginalHierarchyReferenceSpeed.at_time h3 hL hScale hg.2.1.1.le hg.2.1.2.1.le zero_lt_one hf hw
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    strength hε (canonicalTags h mode) (initial h mode) (fun k _ i => (hTag k i).1)
    (EventuallyEq.of_eq (initial_partition h mode))
    (fun k _ i => (disk_properties h mode k i).1 1) (fun k _ i => (disk_properties h mode k i).1 ⊤)
    (fun k _ i => Eventually.of_forall (disk_properties h mode k i).2.1)
    (fun k _ i => (disk_properties h mode k i).2.2.1) t ht1
  intro k hk i
  exact vanishes_off h3 mode k i ht1 (((hg.2.2 mode k hk t ht).2.1 i).trans Metric.ball_subset_closedBall)

theorem eventually_all_cutoffs {q : ℝ} (hq : 3 ≤ q) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {H : ℝ}
      {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Definition41.Reference},
      Definition41.Regime C B r h H → ∀ mode t, t ∈ Icc (0 : ℝ) H →
        ‖deriv (reference h mode) t‖ ≤ 32*(Scales.h L)^beta q := by
  filter_upwards [Scales.eventually_scale_admissible hq] with L hL
  intro N hq₀ h H C B r hreg mode t ht
  exact (in_all_stages hreg hL.1 hL.2 mode ht).2.2

end EulerLean.Patch.BootstrapReferenceSpeed
