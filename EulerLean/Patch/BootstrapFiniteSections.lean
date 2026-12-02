import EulerLean.Patch.BootstrapFinitePair
import EulerLean.Euler.FiniteDiskEulerContinuity

/-!
# Actual first hits for the two finite Euler histories

Moment continuity, including normalization by the original length, comes
from the transported disks. It makes every physical first hit an attained
level and excludes every earlier hit on the corresponding active interval.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapFiniteSections

open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic CanonicalSpatialRescaling
open BootstrapFinitePair BootstrapSectionTimes HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal

variable {q L : ℝ} {N : ℕ} {hq : 1 < q}

theorem normalized_center (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ)
    (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    center (density (d q L n) 1 (tags h mode n i t)) = (d q L n)⁻¹ • center (tags h mode n i t) := by
  let e := h.evolution mode
  have h₁ := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) 1
  have hTop := OriginalFiniteDiskNorms.mem_finite q L (N+1) (h.initialCenters mode) ⊤
  have hs := TaggedMomentContinuity.disk_tag_carrier h3 e h₁ hTop le_rfl le_rfl (tag_transport h mode n i) t ht
  have hm : MemLp (tags h mode n i t) ⊤ volume :=
    (TranslatedDiskLp.memLp _ _ ⊤).comp_measurePreserving (e.regularLagrangianFlow.inverse_at t ht).inverse_measurePreserving
  exact (SourceProbabilityMoments.centroid (d_pos q L n) hm hs).2.2

theorem axes_continuous (h : Pair q L N hq) (h3 : 3 ≤ q) (mode : Fin 2) (n : ℕ) :
    ContinuousOn (axes q L n (tags h mode)) (Icc (0 : ℝ) 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply CenteredChart.axesCLM.continuous.comp
  apply continuous_pi
  intro i
  have hc := FiniteDiskEulerContinuity.continuous_tag_moment h3 (h.evolution mode)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ _)
    (tag_transport h mode n i) (E := Plane) (show Continuous (fun x : Plane => x) from continuous_id)
  exact (hc.const_smul (d q L n)⁻¹).congr fun t => (normalized_center h h3 mode n i t.2).symm

theorem monitors_continuous (h : Pair q L N hq) (h3 : 3 ≤ q) (n : ℕ) :
    ContinuousOn (MaterialCombinedGeometricStop.physicalDifference q L n (tags h)) (Icc (0 : ℝ) 1) ∧
    ContinuousOn (shapeRadius q L n (tags h)) (Icc (0 : ℝ) 1) := by
  have hc := axes_continuous h h3 1 n
  exact ⟨(ContinuousUnstableObservable.continuous_value.comp_continuousOn hc.fst).sub
    (ContinuousUnstableObservable.continuous_value.comp_continuousOn (axes_continuous h h3 0 n).fst),
    (continuousOn_const.mul hc.fst.fst.norm).mul hc.fst.snd.norm⟩

theorem physical_radius (h : Pair q L N hq) (h3 : 3 ≤ q) (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    SourceSectionRadius.radius (centers h 1 n t) = (d q L n)^2*shapeRadius q L n (tags h) t := by
  let y := centers h 1 n t
  have hz : (fun i => center (density (d q L n) 1 (tags h 1 n i t))) =
      fun i => (d q L n)⁻¹ • y i := funext fun i => normalized_center h h3 1 n i ht
  change SourceSectionRadius.radius y = (d q L n)^2*SourceSectionRadius.radius
    (fun i => center (density (d q L n) 1 (tags h 1 n i t)))
  rw [hz, SourceSectionRadiusScaling.radius_smul, inv_pow, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 (d_pos q L n).ne'), one_mul]

theorem positive_iff (h : Pair q L N hq) (h3 : 3 ≤ q) {H hStar Rout te t : ℝ}
    (hH : H ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : n < N)
    (hdonor : outgoing q L N (n+1) H hStar Rout (tags h) = some te) :
    positive q L N n H hStar Rout (tags h) = some t ↔
      t ∈ Icc te H ∧ MaterialCombinedGeometricStop.physicalDifference q L n (tags h) t = hStar ∧
      ∀ u ∈ Ico te t, MaterialCombinedGeometricStop.physicalDifference q L n (tags h) u ≠ hStar := by
  have hle : n+1 ≤ N := hn
  have hin := (section_mem (q := q) (L := L) (N := N) (hStar := hStar) (Rout := Rout)
    hH.1 (tags h) (N-(n+1))).2 te (by simpa [outgoing, hle] using hdonor)
  rw [(ordinary_sections (q := q) (L := L) (H := H) (hStar := hStar) (Rout := Rout) hn (tags h)).1, hdonor]
  exact first_spec ((monitors_continuous h h3 n).1.mono (Icc_subset_Icc hin.1 hH.2))

theorem outgoing_iff (h : Pair q L N hq) (h3 : 3 ≤ q) {H hStar Rout ts t : ℝ}
    (hH : H ∈ Icc (0 : ℝ) 1) {n : ℕ} (hn : n < N)
    (hpos : positive q L N n H hStar Rout (tags h) = some ts) :
    outgoing q L N n H hStar Rout (tags h) = some t ↔
      t ∈ Icc ts H ∧ shapeRadius q L n (tags h) t = Rout ∧
      ∀ u ∈ Ico ts t, shapeRadius q L n (tags h) u ≠ Rout := by
  have hin := (section_mem (q := q) (L := L) (N := N) (hStar := hStar) (Rout := Rout)
    hH.1 (tags h) (N-n)).1 ts (by simpa [positive, hn.le] using hpos)
  rw [(ordinary_sections (q := q) (L := L) (H := H) (hStar := hStar) (Rout := Rout) hn (tags h)).2, hpos]
  exact first_spec ((monitors_continuous h h3 n).2.mono (Icc_subset_Icc hin.1 hH.2))

end EulerLean.Patch.BootstrapFiniteSections
