import EulerLean.Patch.BootstrapStageMaterial

/-! The native regime supplies the actual patch-to-patch separation
required in the source rotation budget, including all already activated
stages. No current separation certificate is an ordinary input. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartGap
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
variable {q L H : ℝ} {N : ℕ} {hq : 1<q}

/-- Actual component supports, rather than centroid gaps alone, are
separated at every closed time of every stage on the same history. -/
theorem same_index_source_gap {C : Constants} {B : BootstrapRegimeComparison.Constants}
    {r : Reference} {h : Pair q L N hq} (hb : Regime C B r h H)
    (hδ : C.δarc≤1/128) (hcone : 4≤C.c₀*C.Kout) (mode : Fin 2)
    {t : ℝ} (ht : t∈Icc (0:ℝ) H) {k : ℕ} (hk : k≤N) (l : Fin 4) :
    ∀ᵐ y ∂(volume:Measure Plane),canonicalTags h mode k l t y≠0 →
      ∀ j∈Finset.univ.erase l,∀ᵐ z ∂(volume:Measure Plane),
        canonicalTags h mode k j t z≠0 →
          (C.cstar/2)*d q L k≤‖y-z‖ := by
  have hg := (BootstrapStageMaterial.geometry hb hδ hcone mode ht).2
  have hd := d_pos q L k
  have hLower := mul_le_mul_of_nonneg_right (hg.lower k hk) hd.le
  filter_upwards [hg.core k hk l] with y hy hny
  have hyBall := Classical.byContradiction (fun hout=>hny (hy hout))
  intro j hj
  filter_upwards [hg.core k hk j] with z hz hnz
  have hzBall := Classical.byContradiction (fun hout=>hnz (hz hout))
  have hSep := hg.separation k hk l j hj
  have hTri : ‖TransportMoment.centroid (canonicalTags h mode k l) t-
      TransportMoment.centroid (canonicalTags h mode k j) t‖≤
      ‖y-TransportMoment.centroid (canonicalTags h mode k l) t‖+‖y-z‖+
        ‖z-TransportMoment.centroid (canonicalTags h mode k j) t‖ := by
    have h₁ := dist_triangle (TransportMoment.centroid (canonicalTags h mode k l) t) y
      (TransportMoment.centroid (canonicalTags h mode k j) t)
    have h₂ := dist_triangle y z (TransportMoment.centroid (canonicalTags h mode k j) t)
    simp only [dist_eq_norm] at h₁ h₂
    rw [norm_sub_rev (TransportMoment.centroid (canonicalTags h mode k l) t) y] at h₁
    linarith only [h₁,h₂]
  rw [Metric.mem_closedBall,dist_eq_norm] at hyBall hzBall
  have hc := mul_nonneg hb.2.1.1.2.2.2.2.1.le hd.le
  nlinarith only [hTri,hyBall,hzBall,hSep,hLower,hc]

end EulerLean.Patch.BootstrapChartGap
