import EulerLean.Euler.GlobalBoundedEulerExtension
import EulerLean.Euler.BoundedEulerUnitAnalytic

/-!
# Identifying a regular bounded unit model with the global solution

The unit model may use a different approximation or support radius.
Overlap uniqueness identifies every physical field with the previously
chosen global field, including the spatial pressure class. The continuous
inverse upgrades its displacement bound to every point and gives the
topological support bound for the literal transported representative.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.GlobalBoundedEulerUnitIdentification
open Set MeasureTheory BoundedEulerCanonicalWindow BoundedEulerGlobalFields CompactLabelTransport
open scoped ENNReal

variable {p : ℝ} {hp : 1 < p} {f : Plane → ℝ}

theorem regular_unit (A : Family p hp f) (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hc : HasCompactSupport f) {e : LagrangianEulerEvolution p hp f} (he : Regular e)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Agree (global A t) (atTime e t) := by
  have hd : f = (fun x => (1 : ℝ) * f x) := by funext x; simp
  let E := withDatum e hd
  have hE : Regular E :=
    ⟨he.forward, he.inverse, he.velocity, fun s hs x => by simpa [E, withDatum] using he.pullback s hs x,
      he.pressure⟩
  obtain ⟨hX, hY, hu, hw⟩ := overlap zero_lt_one (le_refl (1 : ℝ)) h1 hTop hc (A.regular 1) hE ht
  have hP := pressure_overlap zero_lt_one (le_refl (1 : ℝ)) h1 hTop hc (A.regular 1) hE ht
  simp only [E, withDatum, div_one, one_mul, one_pow, one_smul] at hX hY hu hw hP
  have h := window A h1 hTop hc zero_lt_one ht
  refine ⟨h.vorticity.trans ?_, h.velocity.trans ?_, h.pressure.trans ?_, h.flow.trans ?_, h.inverse.trans ?_⟩
  all_goals simpa only [physical, atTime, div_one, inv_one, one_smul, one_pow]
    using (by assumption)

def speed (q M : ℝ) : ℝ := BoundedEulerSupport.lqSpeed q M + 1

theorem support_unit {R q M : ℝ} (h1 : MemLp f 1 volume) (hTop : MemLp f ⊤ volume)
    (hs : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → f x = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)} (hX : ∀ n, RegularizedEuler.Conclusion f h1 n R (X n))
    (hq : 2 < q)
    (hM : (eLpNorm f 1 volume).toReal + (eLpNorm f (ENNReal.ofReal q) volume).toReal ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tsupport (BoundedEulerTransport.vorticity f R X t) ⊆ Metric.ball (0 : Plane) (R + speed q M) := by
  let Y := BoundedEulerFlow.inverse f R X t
  let U := BoundedEulerSupport.lqSpeed q M
  have hi := (BoundedEulerFlow.flow_properties h1 hTop hs hX).inverse_continuous
  have hY : Continuous Y := hi.comp
    (show Continuous (fun x : Plane => ((⟨t, ht⟩ : Icc (0 : ℝ) 1), x)) from
      continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {x : Plane | ‖Y x - x‖ ≤ U} :=
    isClosed_le (hY.sub continuous_id).norm continuous_const
  have hd := (volume : Measure Plane).dense_of_ae
    (BoundedEulerSupport.inverse_displacement_of_initial_lq_bound h1 hTop hs hX hq hM t ht)
  have hmove (x : Plane) : ‖Y x - x‖ ≤ U := by
    change x ∈ {y : Plane | ‖Y y - y‖ ≤ U}
    rw [← hclosed.closure_eq]
    exact hd x
  have hsupp : Function.support (BoundedEulerTransport.vorticity f R X t) ⊆
      Metric.closedBall (0 : Plane) (R + U) := by
    intro x hx
    have hx' : f (Y x) ≠ 0 := hx
    have hy : Y x ∈ Metric.closedBall (0 : Plane) R := by
      by_contra h
      exact hx' (hs _ h)
    simp only [Metric.mem_closedBall, dist_zero_right] at hy ⊢
    have htri : ‖x‖ ≤ ‖x - Y x‖ + ‖Y x‖ := by simpa using norm_add_le (x-Y x) (Y x)
    have hdist := hmove x
    rw [norm_sub_rev] at hdist
    linarith
  exact (closure_minimal hsupp Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by dsimp [speed, U]; linarith))

end EulerLean.Euler.GlobalBoundedEulerUnitIdentification
