import EulerLean.Foundation.ACTimeScaling
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Genuine measure transfer for a positive finite time change

The actual nonzero scalar time map is quasi-measure-preserving on the
restricted intervals and on the time-space product. This transfers joint
a.e. measurability without choosing an uncountable common spatial null set.
-/

namespace EulerLean.TimeScalingMeasure

open Set Filter MeasureTheory Measure

theorem quasiMeasurePreserving_time {T : ℝ} (hT : 0 < T) :
    QuasiMeasurePreserving (fun t : ℝ => T * t)
      ((volume : Measure ℝ).restrict (Icc 0 1))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hT.ne').restrict
    (s := Icc (0 : ℝ) 1) (t := Icc (0 : ℝ) T) (fun t ht => ?_)
  · simpa only [smul_eq_mul] using h
  · change T * t ∈ Icc 0 T
    exact ⟨mul_nonneg hT.le ht.1,
      by simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hT.le⟩

theorem quasiMeasurePreserving_spacetime {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SFinite ν] {T : ℝ} (hT : 0 < T) :
    QuasiMeasurePreserving (fun p : ℝ × E => (T * p.1, p.2))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod ν)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod ν) :=
  MeasureTheory.QuasiMeasurePreserving.prodMap (quasiMeasurePreserving_time hT)
    (MeasurePreserving.id ν).quasiMeasurePreserving

theorem aestronglyMeasurable_normalize {E F : Type*} [MeasurableSpace E]
    [TopologicalSpace F] (ν : Measure E) [SFinite ν] {T : ℝ} (hT : 0 < T)
    {f : ℝ × E → F}
    (hf : AEStronglyMeasurable f (((volume : Measure ℝ).restrict (Icc 0 T)).prod ν)) :
    AEStronglyMeasurable (fun p : ℝ × E => f (T * p.1, p.2))
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod ν) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_spacetime ν hT)

end EulerLean.TimeScalingMeasure
