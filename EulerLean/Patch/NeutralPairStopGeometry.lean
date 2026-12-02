import EulerLean.Patch.NeutralPairCentroidDynamics

/-!
# The genuine continuous neutral-pair separation monitor

Source: the simultaneous support/separation stop in Section7.2,
PDF pp.80--81. The denominators below are fixed positive geometric
constants, never the possibly vanishing current separation. The value
is therefore continuous even at a collision. Its level <=1 is EXACTLY
the closed stopped separation range. Initial source separation gives
value <=0, and the proved quarter-gap estimate gives value <=1/2.
Actual transported centroid AC supplies time continuity with no supplied
centroid regularity, hitting time, maximum derivative or radius ODE.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairStopGeometry

open Set MeasureTheory Euler TransportMoment NeutralPairCentroidDynamics
open scoped Topology

def monitor (ellMinus ellPlus : ℝ) (d : Plane) : ℝ :=
  max ((ellMinus - ‖d‖) / (ellMinus / 2)) ((‖d‖ - ellPlus) / ellPlus)

theorem continuous_monitor (ellMinus ellPlus : ℝ) : Continuous (monitor ellMinus ellPlus) := by
  unfold monitor
  fun_prop

theorem le_one_iff {ellMinus ellPlus : ℝ} (hMinus : 0 < ellMinus) (hPlus : 0 < ellPlus)
    (d : Plane) :
    monitor ellMinus ellPlus d ≤ 1 ↔ ellMinus / 2 ≤ ‖d‖ ∧ ‖d‖ ≤ 2 * ellPlus := by
  rw [monitor, max_le_iff, div_le_iff₀ (half_pos hMinus), div_le_iff₀ hPlus]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem lt_one_iff {ellMinus ellPlus : ℝ} (hMinus : 0 < ellMinus) (hPlus : 0 < ellPlus)
    (d : Plane) :
    monitor ellMinus ellPlus d < 1 ↔ ellMinus / 2 < ‖d‖ ∧ ‖d‖ < 2 * ellPlus := by
  rw [monitor, max_lt_iff, div_lt_iff₀ (half_pos hMinus), div_lt_iff₀ hPlus]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem nonpos_of_initial {ellMinus ellPlus : ℝ} (hMinus : 0 < ellMinus) (hPlus : 0 < ellPlus)
    {d₀ : Plane} (hinit : ellMinus ≤ ‖d₀‖ ∧ ‖d₀‖ ≤ ellPlus) :
    monitor ellMinus ellPlus d₀ ≤ 0 := by
  rw [monitor, max_le_iff, div_le_iff₀ (half_pos hMinus), div_le_iff₀ hPlus]
  constructor <;> linarith only [hinit.1, hinit.2]

/-- The first branch improves to one half and the second to one quarter.
Only the ACTUAL vector displacement and initial source range are used. -/
theorem branches_of_quarter_gap {ellMinus ellPlus : ℝ} (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) {d d₀ : Plane}
    (hinit : ellMinus ≤ ‖d₀‖ ∧ ‖d₀‖ ≤ ellPlus) (hgap : ‖d - d₀‖ ≤ ellMinus / 4) :
    (ellMinus - ‖d‖) / (ellMinus / 2) ≤ (1 / 2 : ℝ) ∧
      (‖d‖ - ellPlus) / ellPlus ≤ (1 / 4 : ℝ) := by
  have hPlus : 0 < ellPlus := hMinus.trans_le hOrder
  have hlo : ‖d₀‖ - ‖d‖ ≤ ‖d - d₀‖ := by simpa only [norm_sub_rev] using norm_sub_norm_le d₀ d
  have hhi := norm_sub_norm_le d d₀
  constructor
  · rw [div_le_iff₀ (half_pos hMinus)]
    linarith only [hlo, hgap, hinit.1]
  · rw [div_le_iff₀ hPlus]
    linarith only [hhi, hgap, hinit.2, hOrder]

theorem le_half_of_quarter_gap {ellMinus ellPlus : ℝ} (hMinus : 0 < ellMinus)
    (hOrder : ellMinus ≤ ellPlus) {d d₀ : Plane}
    (hinit : ellMinus ≤ ‖d₀‖ ∧ ‖d₀‖ ≤ ellPlus) (hgap : ‖d - d₀‖ ≤ ellMinus / 4) :
    monitor ellMinus ellPlus d ≤ (1 / 2 : ℝ) := by
  have hb := branches_of_quarter_gap hMinus hOrder hinit hgap
  exact max_le hb.1 (hb.2.trans (by norm_num))

/-- Actual AC center paths give monitor continuity on the same closed
physical interval. No separation condition is needed for continuity. -/
theorem continuousOn_of_ac {T : ℝ} (hT : 0 ≤ T) {b : Fin 2 → ℝ → Plane}
    (hb : ∀ i, AbsolutelyContinuousOnInterval (b i) 0 T) (ellMinus ellPlus : ℝ) :
    ContinuousOn (fun t => monitor ellMinus ellPlus (b 0 t - b 1 t)) (Icc (0 : ℝ) T) := by
  have hc (i : Fin 2) : ContinuousOn (b i) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using (hb i).continuousOn
  exact (continuous_monitor ellMinus ellPlus).comp_continuousOn ((hc 0).sub (hc 1))

/-- The SAME original RLF derives the needed center AC before the
separation monitor is declared continuous. Initial L1/compact support,
actual joint measurability and physical speed suffice; no point-vortex,
centroid, separation, support-confinement or monitor regularity oracle
is supplied. -/
theorem continuousOn_transported {T : ℝ} (hT : 0 < T)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, Integrable (μ₀ i) volume) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ U)
    (ellMinus ellPlus : ℝ) :
    ContinuousOn (fun t => monitor ellMinus ellPlus (separation μ t)) (Icc (0 : ℝ) T) := by
  have hb (i : Fin 2) := (IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (h1 i) (hc i) (hμ i) hu hU hspeed).2.1
  exact continuousOn_of_ac hT.le hb ellMinus ellPlus

end EulerLean.Patch.NeutralPairStopGeometry
