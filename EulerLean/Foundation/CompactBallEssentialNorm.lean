import EulerLean.Foundation.PlaneMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Data.ENNReal.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Data.Finset.Lattice.Prod

/-!
# Open-ball essential norms equal actual compact closed-ball maxima

Source: the exterior L-infinity norms on the union of open balls in
Lemma 3.2, PDF page 24. For a function continuous on the closed ball of
positive radius, an almost-everywhere norm bound on the open ball becomes
a true bound there by positivity of Lebesgue measure on open sets. Actual
continuity extends the bound to the closed ball. Compactness proves that
the resulting closed-ball norm maximum is finite before any conversion
to a real number. No essential-norm or pointwise-bound oracle is supplied.
-/

noncomputable section
namespace EulerLean.CompactBallEssentialNorm

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E]

def closedBallNorm (b : Plane) (r : ℝ) (f : Plane → E) : ℝ≥0 :=
  sSup (Set.range (fun x : Metric.closedBall b r => ‖f x‖₊))

theorem bddAbove_norm_range {b : Plane} {r : ℝ} {f : Plane → E}
    (hf : ContinuousOn f (Metric.closedBall b r)) :
    BddAbove (Set.range (fun x : Metric.closedBall b r => ‖f x‖₊)) := by
  have hc : Continuous (fun x : Metric.closedBall b r => f x) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  simpa only [image_univ] using (isCompact_univ.image hc.nnnorm).bddAbove

theorem nnnorm_le_closedBallNorm {b : Plane} {r : ℝ} {f : Plane → E}
    (hf : ContinuousOn f (Metric.closedBall b r)) {x : Plane}
    (hx : x ∈ Metric.closedBall b r) : ‖f x‖₊ ≤ closedBallNorm b r f :=
  le_csSup (bddAbove_norm_range hf) (mem_range_self (⟨x, hx⟩ : Metric.closedBall b r))

/-- The genuine essential norm bounds EVERY point of the closed ball.
The proof uses real continuity and open-set Lebesgue positivity, including
boundary points by closure, and makes no finite-norm assumption. -/
theorem enorm_le_eLpNorm_top_ball {b : Plane} {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : ContinuousOn f (Metric.closedBall b r)) {x : Plane}
    (hx : x ∈ Metric.closedBall b r) :
    ‖f x‖ₑ ≤ eLpNorm f ⊤ ((volume : Measure Plane).restrict (Metric.ball b r)) := by
  let N := eLpNormEssSup f ((volume : Measure Plane).restrict (Metric.ball b r))
  have hae : (fun y => ‖f y‖ₑ) =ᵐ[(volume : Measure Plane).restrict (Metric.ball b r)]
      (fun y => min ‖f y‖ₑ N) :=
    (ae_le_eLpNormEssSup (f := f) (μ := (volume : Measure Plane).restrict (Metric.ball b r))).mono
      (fun _ hy => (min_eq_left hy).symm)
  have hfc := hf.enorm
  have hgc : ContinuousOn (fun y => min ‖f y‖ₑ N) (Metric.closedBall b r) :=
    hfc.inf continuousOn_const
  have hOpen := Measure.eqOn_open_of_ae_eq hae Metric.isOpen_ball
    (hfc.mono Metric.ball_subset_closedBall) (hgc.mono Metric.ball_subset_closedBall)
  have hClosed := hOpen.of_subset_closure hfc hgc Metric.ball_subset_closedBall
    (show Metric.closedBall b r ⊆ closure (Metric.ball b r) by rw [closure_ball b hr.ne'])
  rw [eLpNorm_exponent_top]
  exact (hClosed hx).trans_le (min_le_right _ _)

/-- Equality in the extended nonnegative reals, with the RHS a genuinely
finite compact norm maximum rather than an unguarded toReal value. -/
theorem eLpNorm_top_ball_eq {b : Plane} {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : ContinuousOn f (Metric.closedBall b r)) :
    eLpNorm f ⊤ ((volume : Measure Plane).restrict (Metric.ball b r)) = closedBallNorm b r f := by
  apply le_antisymm
  · rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_nnnorm_bound
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact nnnorm_le_closedBallNorm hf (Metric.ball_subset_closedBall hx)
  · change (↑(sSup (Set.range (fun x : Metric.closedBall b r => ‖f x‖₊))) : ℝ≥0∞) ≤ _
    rw [ENNReal.coe_sSup (bddAbove_norm_range hf)]
    refine iSup_le (fun a => iSup_le (fun ha => ?_))
    obtain ⟨x, rfl⟩ := ha
    exact enorm_le_eLpNorm_top_ball hr hf x.property

theorem memLp_top_ball {b : Plane} {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : ContinuousOn f (Metric.closedBall b r)) :
    MemLp f ⊤ ((volume : Measure Plane).restrict (Metric.ball b r)) := by
  refine ⟨(hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable Metric.isOpen_ball.measurableSet, ?_⟩
  rw [eLpNorm_top_ball_eq hr hf]
  exact ENNReal.coe_lt_top

theorem toReal_eLpNorm_top_ball_eq {b : Plane} {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : ContinuousOn f (Metric.closedBall b r)) :
    (eLpNorm f ⊤ ((volume : Measure Plane).restrict (Metric.ball b r))).toReal = closedBallNorm b r f := by
  rw [eLpNorm_top_ball_eq hr hf, ENNReal.coe_toReal]

/-- Exact translation to a compact offset ball; no regularity assumption
is needed for this bijective reindexing of the same actual norm values. -/
theorem closedBallNorm_eq_offset (b : Plane) (r : ℝ) (f : Plane → E) :
    closedBallNorm b r f =
      sSup (Set.range (fun z : Metric.closedBall (0 : Plane) r => ‖f (b + z)‖₊)) := by
  change sSup _ = sSup _
  congr 1
  ext a
  constructor
  · rintro ⟨x, hx⟩
    have hz : (x : Plane) - b ∈ Metric.closedBall (0 : Plane) r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using x.property
    refine ⟨⟨x - b, hz⟩, ?_⟩
    have heq : b + ((x : Plane) - b) = x := by
      rw [← add_sub_assoc, add_comm b (x : Plane), add_sub_cancel_right]
    simpa only [heq] using hx
  · rintro ⟨z, hz⟩
    have hx : b + (z : Plane) ∈ Metric.closedBall b r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using z.property
    exact ⟨⟨b + z, hx⟩, hz⟩

variable {ι : Type*} [Fintype ι]

def closedBallsNorm (b : ι → Plane) (r : ℝ) (f : Plane → E) : ℝ≥0 :=
  Finset.univ.sup (fun i => closedBallNorm (b i) r f)

/-- The exact essential norm on the finite UNION of open receiving balls.
Overlaps and the empty index family are both covered by the genuine norm
and finite-sup definitions. -/
theorem eLpNorm_top_iUnion_balls_eq {b : ι → Plane} {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : ∀ i, ContinuousOn f (Metric.closedBall (b i) r)) :
    eLpNorm f ⊤ ((volume : Measure Plane).restrict (⋃ i, Metric.ball (b i) r)) =
      closedBallsNorm b r f := by
  apply le_antisymm
  · rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_nnnorm_bound
    filter_upwards [ae_restrict_mem (MeasurableSet.iUnion fun i => Metric.isOpen_ball.measurableSet)] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact (nnnorm_le_closedBallNorm (hf i) (Metric.ball_subset_closedBall hi)).trans
      (Finset.le_sup (f := fun j => closedBallNorm (b j) r f) (Finset.mem_univ i))
  · change ((Finset.univ.sup (fun i => closedBallNorm (b i) r f) : ℝ≥0) : ℝ≥0∞) ≤ _
    rw [ENNReal.coe_finset_sup]
    apply Finset.sup_le
    intro i _
    rw [← eLpNorm_top_ball_eq hr (hf i)]
    exact eLpNorm_mono_measure f (Measure.restrict_mono (subset_iUnion (fun i => Metric.ball (b i) r) i) le_rfl)

theorem toReal_eLpNorm_top_iUnion_balls_eq {b : ι → Plane} {r : ℝ} (hr : 0 < r) {f : Plane → E}
    (hf : ∀ i, ContinuousOn f (Metric.closedBall (b i) r)) :
    (eLpNorm f ⊤ ((volume : Measure Plane).restrict (⋃ i, Metric.ball (b i) r))).toReal =
      closedBallsNorm b r f := by
  rw [eLpNorm_top_iUnion_balls_eq hr hf, ENNReal.coe_toReal]

/-- Independent frozen-field and receiving-ball indices give the exact
finite family formula used by the source material coefficient B. -/
theorem max_eLpNorm_top_iUnion_balls_eq {κ : Type*} [Fintype κ]
    {b : ι → Plane} {r : ℝ} (hr : 0 < r) {F : κ → Plane → E}
    (hF : ∀ k i, ContinuousOn (F k) (Metric.closedBall (b i) r)) :
    Finset.univ.sup (fun k => eLpNorm (F k) ⊤
      ((volume : Measure Plane).restrict (⋃ i, Metric.ball (b i) r))) =
      ((Finset.univ.sup (fun ki : κ × ι => closedBallNorm (b ki.2) r (F ki.1)) : ℝ≥0) : ℝ≥0∞) := by
  calc
    _ = Finset.univ.sup (fun k => (closedBallsNorm b r (F k) : ℝ≥0∞)) :=
      Finset.sup_congr rfl (fun k _ => eLpNorm_top_iUnion_balls_eq hr (hF k))
    _ = _ := by
      simp only [closedBallsNorm, ENNReal.coe_finset_sup]
      simpa only [Finset.univ_product_univ] using
        (Finset.sup_product_left (Finset.univ : Finset κ) (Finset.univ : Finset ι)
          (fun ki : κ × ι => (closedBallNorm (b ki.2) r (F ki.1) : ℝ≥0∞))).symm

theorem toReal_max_eLpNorm_top_iUnion_balls_eq {κ : Type*} [Fintype κ]
    {b : ι → Plane} {r : ℝ} (hr : 0 < r) {F : κ → Plane → E}
    (hF : ∀ k i, ContinuousOn (F k) (Metric.closedBall (b i) r)) :
    (Finset.univ.sup (fun k => eLpNorm (F k) ⊤
      ((volume : Measure Plane).restrict (⋃ i, Metric.ball (b i) r)))).toReal =
      ((Finset.univ.sup (fun ki : κ × ι => closedBallNorm (b ki.2) r (F ki.1)) : ℝ≥0) : ℝ) := by
  rw [max_eLpNorm_top_iUnion_balls_eq hr hF, ENNReal.coe_toReal]

end EulerLean.CompactBallEssentialNorm
