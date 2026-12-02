import EulerLean.Euler.FiniteEulerFlowCauchy
import EulerLean.Euler.BoundedLpPathContinuity
import EulerLean.Foundation.LocalL1JointRepresentative

/-!
# Noncircular actual inverse compactness with every-time joint classes

Source PDF65-66. Each actual finite Euler inverse map is genuinely jointly
continuous by the bounded-data construction. Actual canonical finite-q
speed and MP displacement give a common finite-ball norm bound. Primary
bounded dominated convergence proves EACH approximate inverse L1 class
path continuous; no common temporal Lipschitz estimate is inferred.

Actual BOTH-map Cauchy control, whose Jacobian/speed/drift inputs are
already derived from the SAME selected velocity family, gives a genuine
WHOLE-sequence limit in the complete space C(Time,L1(B_r)). Contractive
restriction and uniqueness of the SAME sequence's limits prove every-time
nested-ball compatibility BEFORE joint representative selection. The
proved countable L1 joint gluing and exact measurable time clamp then
produce ONE global jointly strongly measurable inverse representative,
with actual continuous local L1 classes at EVERY closed time and uniform
WHOLE-sequence convergence on EVERY real observation ball.

The selected velocity representative and its index sequence remain
unchanged. No limiting flow/backward flow, inverse time-Lipschitz bound,
trajectory AC, measure preservation, inverse identities or limiting ODE is
assumed or concluded. Those remain separate obligations. All numerical
bounds are finite-q bounds, without uniform vorticity-infinity dependence.
-/

noncomputable section
namespace EulerLean.Euler.FiniteEulerInverseCompactness
open Set Filter MeasureTheory Metric BoundedEulerSupport
open CanonicalLocalTimeCompactness LocalL1Completion
open scoped ENNReal Topology

section Family
variable {q M R : ℝ} (hq : 3 ≤ q) {w₀ : ℕ → Plane → ℝ}
  (h1 : ∀ n, MemLp (w₀ n) 1 volume) (hTop : ∀ n, MemLp (w₀ n) ⊤ volume)
  (hs : ∀ n x, x ∉ closedBall (0 : Plane) R → w₀ n x = 0)
  {X : ℕ → ℕ → ℝ → C(CompactLabelTransport.Labels R, Plane)}
  (hX : ∀ n k, RegularizedEuler.Conclusion (w₀ n) (h1 n) k R (X n k))
  (hM : ∀ n, (eLpNorm (w₀ n) 1 volume).toReal +
    (eLpNorm (w₀ n) (ENNReal.ofReal q) volume).toReal ≤ M)
  {u : ℝ → Plane → Plane} (hu : StrongLocalL2Path u)
  (hum : StronglyMeasurable (Function.uncurry u))
  (hconv : ∀ (S : ℝ) (hS : 0 < S), TendstoUniformly
    (fun n t => fieldClass (h1 n) (hTop n) (hs n) (hX n) S hS t)
    (fun t : Time => ((hu S hS).memLp t t.2).toLp (u t)) atTop)

include hq h1 hTop hs hX hM in
theorem inverse_bound_on_ball {r : ℝ} (_hr : 0 ≤ r) (n : ℕ) (t : Time) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Plane) r),
      ‖BoundedEulerFlow.inverse (w₀ n) R (X n) t x‖ ≤ r + lqSpeed q M := by
  filter_upwards [(inverse_displacement_of_initial_lq_bound (h1 n) (hTop n) (hs n) (hX n)
    (by linarith : 2 < q) (hM n) t t.2).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_ball] with x hx hxr
  have hn : ‖BoundedEulerFlow.inverse (w₀ n) R (X n) t x‖ ≤
      ‖BoundedEulerFlow.inverse (w₀ n) R (X n) t x - x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (BoundedEulerFlow.inverse (w₀ n) R (X n) t x - x) x
  exact hn.trans ((add_le_add hx (mem_ball_zero_iff.mp hxr).le).trans_eq (add_comm _ _))

include hq h1 hTop hs hX hM hu hum hconv in
/-- Individual inverse class paths are genuinely continuous. Their true
common bound and actual BOTH-map Cauchy control give a WHOLE-sequence CtL1
limit, without any inverse temporal Lipschitz or AC premise. -/
theorem exists_inverse_class_limit {r : ℝ} (hr : 0 < r) :
    ∃ hY : ∀ (n : ℕ) (t : Time),
      MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1 (volume.restrict (ball (0 : Plane) r)),
      (∀ n, Continuous (fun t : Time => (hY n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))) ∧
      ∃ Z : C(Time, Lp Plane 1 (volume.restrict (ball (0 : Plane) r))),
        TendstoUniformly (fun n t => (hY n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t)) Z atTop := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let f (n : ℕ) (t : Time) : Plane → Plane := BoundedEulerFlow.inverse (w₀ n) R (X n) t
  have hm (n : ℕ) (t : Time) : Measurable (f n t) :=
    ((FiniteEulerFlowCauchy.regularFlow h1 hTop hs hX n).inverse_at t t.2).measurable_inverse
  have hb (n : ℕ) (t : Time) : ∀ᵐ x ∂μ, ‖f n t x‖ ≤ r + lqSpeed q M :=
    inverse_bound_on_ball hq h1 hTop hs hX hM hr.le n t
  have hU := FiniteEulerFlowCauchy.speed_nonneg hM
  have hB : 0 ≤ r + lqSpeed q M := by positivity
  have hct (n : ℕ) (x : Plane) : Continuous (fun t : Time => f n t x) :=
    ((BoundedEulerFlow.flow_properties (h1 n) (hTop n) (hs n) (hX n)).inverse_continuous).comp
      (show Continuous (fun t : Time => (t, x)) by fun_prop)
  have hcont (n : ℕ) : Continuous (fun t : Time =>
      (BoundedMapCauchy.memLp_one hm hb n t).toLp (f n t)) :=
    BoundedLpPathContinuity.continuous_l1 hB (hm n) (hb n) (Eventually.of_forall (hct n))
  have hCauchy : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t : Time,
      μ {x | ε < ‖f n t x - f m t x‖} < ENNReal.ofReal η := by
    intro ε hε η hη
    obtain ⟨N, hN⟩ := FiniteEulerFlowCauchy.uniform_cauchy hq h1 hTop hs hX hM hu hum hconv hr ε hε η hη
    exact ⟨N, fun n hn m hm t => (hN n hn m hm t t.2).2⟩
  obtain ⟨Z, hZ⟩ := BoundedMapCauchy.exists_continuous_l1_limit_of_continuous hB hm hb hcont hCauchy
  refine ⟨BoundedMapCauchy.memLp_one hm hb, hcont, Z, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hZ ε hε] with n hn t
  rw [dist_comm, dist_eq_norm]
  exact hn t

include hq h1 hTop hs hX hM hu hum hconv in
/-- ONE spatially global joint inverse representative has EVERY-time local
L1 classes and whole-sequence uniform-in-time convergence on EVERY real
ball. Compatibility is derived from the SAME actual maps before gluing.
No temporal Lipschitz, AC, MP, inverse identity or limit-flow premise is used. -/
theorem exists_joint_inverse :
    ∃ Y : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry Y) ∧
      ∃ hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (ball (0 : Plane) r)),
        ∃ hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
          MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1 (volume.restrict (ball (0 : Plane) r)),
          ∀ r : ℝ, TendstoUniformly
            (fun n (t : Time) => (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t))
            (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop := by
  have hex (k : ℕ) := exists_inverse_class_limit hq h1 hTop hs hX hM hu hum hconv
    (r := (k : ℝ) + 1) (by positivity)
  choose hF hc Z hZ using hex
  have hcompat (j k : ℕ) (hjk : j ≤ k) (t : Time) :
      LocalLpRestriction.restrict (LocalL1JointRepresentative.ballMeasure_mono hjk) (Z k t) = Z j t :=
    LocalLpRestriction.limits_compatible (LocalL1JointRepresentative.ballMeasure_mono hjk)
      (fun n => hF k n t) ((hZ k).tendsto_at t) ((hZ j).tendsto_at t)
  obtain ⟨U, hUm, hU, hUc, hUeq⟩ := LocalL1JointRepresentative.exists_joint_continuous_all_local
    (fun k t => Z k t) (fun k => (Z k).continuous) hcompat
  let Y := RepresentedClosedTimeLimit.extend U
  have hYm : StronglyMeasurable (Function.uncurry Y) :=
    RepresentedClosedTimeLimit.stronglyMeasurable_extend hUm
  have hYmem (r t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (Y t) 1 (volume.restrict (ball (0 : Plane) r)) := by
    have heq : Y t = fun x => U (⟨t, ht⟩, x) := funext (RepresentedClosedTimeLimit.extend_eq U ⟨t, ht⟩)
    rw [heq]
    exact hU r ⟨t, ht⟩
  have hclasses (r : ℝ) (t : Time) :
      (hYmem r t t.2).toLp (Y t) = (hU r t).toLp (fun x => U (t, x)) := by
    apply MemLp.toLp_congr
    exact Eventually.of_forall (RepresentedClosedTimeLimit.extend_eq U t)
  let hY (r : ℝ) : StrongLpPath Y 1 le_rfl (volume.restrict (ball (0 : Plane) r)) :=
    ⟨hYmem r, by simpa only [hclasses] using hUc r⟩
  have hn (r : ℝ) (n : ℕ) (t : Time) :
      MemLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) 1 (volume.restrict (ball (0 : Plane) r)) := by
    obtain ⟨k, hk⟩ := exists_nat_gt r
    exact (hF k n t).mono_measure
      (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ (k : ℝ) + 1)) le_rfl)
  refine ⟨Y, hYm, hY, hn, ?_⟩
  intro r
  obtain ⟨k, hk⟩ := exists_nat_gt r
  have hle : volume.restrict (ball (0 : Plane) r) ≤ ballMeasure k :=
    Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ (k : ℝ) + 1)) le_rfl
  let L : Lp Plane 1 (ballMeasure k) →L[ℝ] Lp Plane 1 (volume.restrict (ball (0 : Plane) r)) :=
    LocalLpRestriction.restrict hle
  have hfn (n : ℕ) (t : Time) :
      (hn r n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t) =
        L ((hF k n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t)) :=
    (LocalLpRestriction.restrict_toLp hle (hF k n t)).symm
  have hlim (t : Time) : ((hY r).memLp t t.2).toLp (Y t) = L (Z k t) := by
    calc
      _ = (hU r t).toLp (fun x => U (t, x)) := hclasses r t
      _ = L ((hU ((k : ℝ) + 1) t).toLp (fun x => U (t, x))) :=
        (LocalLpRestriction.restrict_toLp hle (hU ((k : ℝ) + 1) t)).symm
      _ = _ := congrArg L (hUeq k t)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp (hZ k)) ε hε] with n hn' t
  rw [dist_comm, dist_eq_norm, hfn, hlim]
  let a : Lp Plane 1 (ballMeasure k) :=
    (hF k n t).toLp (BoundedEulerFlow.inverse (w₀ n) R (X n) t)
  let b : Lp Plane 1 (ballMeasure k) := Z k t
  have hsub : L (a - b) = L a - L b := map_sub L a b
  have hbt := hn' t
  rw [dist_comm, dist_eq_norm] at hbt
  calc
    _ = ‖L (a - b)‖ := congrArg norm hsub.symm
    _ ≤ ‖a - b‖ := LocalLpRestriction.norm_restrict_apply_le hle _
    _ < ε := hbt

end Family
end EulerLean.Euler.FiniteEulerInverseCompactness
