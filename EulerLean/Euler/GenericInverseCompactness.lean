import EulerLean.Euler.FlowCauchyInMeasure
import EulerLean.Euler.BoundedLpPathContinuity
import EulerLean.Euler.BoundedMapCauchy
import EulerLean.Foundation.LocalL1JointRepresentative
import EulerLean.Euler.RepresentedClosedTimeLimit
import EulerLean.Euler.FlowSupport

/-! Generic inverse-class compactness for source PDF65–66.
All time statements concern the original physical unit interval. Actual
approximate inverse continuity is derived by the smooth-flow application,
not inferred from a forward speed bound. The SAME whole sequence supplies
ONE joint local-L1 representative; no limiting inverse law or ODE is input
or concluded. The proof reuses the existing finite-Euler class/gluing proof
after replacing its canonical inputs by actual generic flow facts. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.GenericInverseCompactness
open Set Filter MeasureTheory Metric
open CanonicalLocalTimeCompactness LocalL1Completion
open scoped ENNReal Topology

section Approximation
variable {U K q : ℝ} (hU : 0 ≤ U) (hq : 1 < q)
  {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane}
  {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane}
  {Xn Yn : ℕ → ℝ → Plane → Plane}
  (hfn : ∀ n, Flow.IsInvertibleRegularLagrangianFlowOn 1 (un n) (Xn n) (Yn n))
  (hum : ∀ n, AEStronglyMeasurable (Function.uncurry (un n))
    (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
  (hJm : ∀ n, AEStronglyMeasurable (Function.uncurry (Jn n))
    (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
  (hweak : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
    CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
  (hJq : ∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
    MemLp (Jn n t) (ENNReal.ofReal q) volume)
  (hJNI : ∀ n, Integrable
    (fun t => (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
    ((volume : Measure ℝ).restrict (Icc 0 1)))
  (hJB : ∀ n, (∫ t in Icc 0 1,
    (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal) ≤ K)
  (hspeed : ∀ n, ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
    ‖un n z.1 z.2‖ ≤ U)
  (hlocal : ∀ R > 0, ∀ n, Integrable
    (fun z : ℝ × Plane => ‖un n z.1 z.2 - v z.1 z.2‖)
    (((volume : Measure ℝ).restrict (Icc 0 1)).prod
      (volume.restrict (ball (0 : Plane) R))))
  (herror : ∀ R > 0, Tendsto
    (fun n => BackwardFlowConvergence.localError 1 R (un n) v) atTop (𝓝 0))
  (hInvCt : ∀ (n : ℕ) (x : Plane), Continuous (fun t : Time => Yn n t x))

include hU hfn hspeed in
private theorem inverse_bound_on_ball {r : ℝ} (n : ℕ) (t : Time) :
    ∀ᵐ x ∂volume.restrict (ball (0 : Plane) r), ‖Yn n t x‖ ≤ r + U := by
  have hUnit : Flow.IsInvertibleRegularLagrangianFlow (un n) (Xn n) (Yn n) :=
    ⟨(hfn n).measurable, (hfn n).inverse_at, (hfn n).trajectories⟩
  have hOpen : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioo 0 1)).prod volume),
      ‖un n z.1 z.2‖ ≤ U :=
    (hspeed n).filter_mono (ae_mono (Measure.prod_mono
      (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl))
  have hDisp := hUnit.inverse_displacement_of_spacetime_ae_bound hU hOpen t t.2
  have hTime : U * (t : ℝ) ≤ U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 hU
  filter_upwards [hDisp.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_ball] with x hx hxr
  have hn : ‖Yn n t x‖ ≤ ‖Yn n t x - x‖ + ‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (Yn n t x - x) x
  exact hn.trans ((add_le_add (hx.trans hTime) (mem_ball_zero_iff.mp hxr).le).trans_eq
    (add_comm _ _))

include hU hq hfn hum hJm hweak hJq hJNI hJB hspeed hlocal herror hInvCt in
private theorem exists_inverse_class_limit {r : ℝ} (hr : 0 < r) :
    ∃ hY : ∀ (n : ℕ) (t : Time),
      MemLp (Yn n t) 1 (volume.restrict (ball (0 : Plane) r)),
      (∀ n, Continuous (fun t : Time => (hY n t).toLp (Yn n t))) ∧
      ∃ Z : C(Time, Lp Plane 1 (volume.restrict (ball (0 : Plane) r))),
        TendstoUniformly (fun n t => (hY n t).toLp (Yn n t)) Z atTop := by
  let μ : Measure Plane := volume.restrict (ball (0 : Plane) r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let f (n : ℕ) (t : Time) : Plane → Plane := Yn n t
  have hm (n : ℕ) (t : Time) : Measurable (f n t) :=
    ((hfn n).inverse_at t t.2).measurable_inverse
  have hb (n : ℕ) (t : Time) : ∀ᵐ x ∂μ, ‖f n t x‖ ≤ r + U :=
    inverse_bound_on_ball hU hfn hspeed n t
  have hB : 0 ≤ r + U := by positivity
  have hcont (n : ℕ) : Continuous (fun t : Time =>
      (BoundedMapCauchy.memLp_one hm hb n t).toLp (f n t)) :=
    BoundedLpPathContinuity.continuous_l1 hB (hm n) (hb n)
      (Eventually.of_forall (hInvCt n))
  have hCauchy : ∀ ε > 0, ∀ η > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, ∀ t : Time,
      μ {x | ε < ‖f n t x - f m t x‖} < ENNReal.ofReal η := by
    intro ε hε η hη
    have hTube : 0 < r + U * 1 := by positivity
    obtain ⟨N, hN⟩ := FlowCauchyInMeasure.uniform_cauchy_of_local_convergence
      zero_le_one hU hfn hq hum hJm hweak hJq hJNI hJB hspeed
      (hlocal _ hTube) (herror _ hTube) ε hε η hη
    exact ⟨N, fun n hn m hm t => (hN n hn m hm t t.2).2⟩
  obtain ⟨Z, hZ⟩ :=
    BoundedMapCauchy.exists_continuous_l1_limit_of_continuous hB hm hb hcont hCauchy
  refine ⟨BoundedMapCauchy.memLp_one hm hb, hcont, Z, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hZ ε hε] with n hn t
  rw [dist_comm, dist_eq_norm]
  exact hn t

include hU hq hfn hum hJm hweak hJq hJNI hJB hspeed hlocal herror hInvCt in
theorem exists_joint_inverse :
    ∃ Y : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry Y) ∧
      ∃ hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (ball (0 : Plane) r)),
        ∃ hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
          MemLp (Yn n t) 1 (volume.restrict (ball (0 : Plane) r)),
          ∀ r : ℝ, TendstoUniformly
            (fun n (t : Time) => (hn r n t).toLp (Yn n t))
            (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop := by
  have hex (k : ℕ) := exists_inverse_class_limit hU hq hfn hum hJm hweak hJq hJNI hJB
    hspeed hlocal herror hInvCt (r := (k : ℝ) + 1) (by positivity)
  choose hF hc Z hZ using hex
  have hcompat (j k : ℕ) (hjk : j ≤ k) (t : Time) :
      LocalLpRestriction.restrict (LocalL1JointRepresentative.ballMeasure_mono hjk) (Z k t) = Z j t :=
    LocalLpRestriction.limits_compatible (LocalL1JointRepresentative.ballMeasure_mono hjk)
      (fun n => hF k n t) ((hZ k).tendsto_at t) ((hZ j).tendsto_at t)
  obtain ⟨W, hWm, hW, hWc, hWeq⟩ := LocalL1JointRepresentative.exists_joint_continuous_all_local
    (fun k t => Z k t) (fun k => (Z k).continuous) hcompat
  let Y := RepresentedClosedTimeLimit.extend W
  have hYm : StronglyMeasurable (Function.uncurry Y) :=
    RepresentedClosedTimeLimit.stronglyMeasurable_extend hWm
  have hYmem (r t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (Y t) 1 (volume.restrict (ball (0 : Plane) r)) := by
    have heq : Y t = fun x => W (⟨t, ht⟩, x) := funext (RepresentedClosedTimeLimit.extend_eq W ⟨t, ht⟩)
    rw [heq]
    exact hW r ⟨t, ht⟩
  have hclasses (r : ℝ) (t : Time) :
      (hYmem r t t.2).toLp (Y t) = (hW r t).toLp (fun x => W (t, x)) := by
    apply MemLp.toLp_congr
    exact Eventually.of_forall (RepresentedClosedTimeLimit.extend_eq W t)
  let hY (r : ℝ) : StrongLpPath Y 1 le_rfl (volume.restrict (ball (0 : Plane) r)) :=
    ⟨hYmem r, by simpa only [hclasses] using hWc r⟩
  have hn (r : ℝ) (n : ℕ) (t : Time) :
      MemLp (Yn n t) 1 (volume.restrict (ball (0 : Plane) r)) := by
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
  have happrox (n : ℕ) (t : Time) :
      (hn r n t).toLp (Yn n t) = L ((hF k n t).toLp (Yn n t)) :=
    (LocalLpRestriction.restrict_toLp hle (hF k n t)).symm
  have hlim (t : Time) : ((hY r).memLp t t.2).toLp (Y t) = L (Z k t) := by
    calc
      _ = (hW r t).toLp (fun x => W (t, x)) := hclasses r t
      _ = L ((hW ((k : ℝ) + 1) t).toLp (fun x => W (t, x))) :=
        (LocalLpRestriction.restrict_toLp hle (hW ((k : ℝ) + 1) t)).symm
      _ = _ := congrArg L (hWeq k t)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp (hZ k)) ε hε] with n hn' t
  rw [dist_comm, dist_eq_norm, happrox, hlim]
  let a : Lp Plane 1 (ballMeasure k) := (hF k n t).toLp (Yn n t)
  let b : Lp Plane 1 (ballMeasure k) := Z k t
  have hsub : L (a - b) = L a - L b := map_sub L a b
  have hbt := hn' t
  rw [dist_comm, dist_eq_norm] at hbt
  calc
    _ = ‖L (a - b)‖ := congrArg norm hsub.symm
    _ ≤ ‖a - b‖ := LocalLpRestriction.norm_restrict_apply_le hle _
    _ < ε := hbt

end Approximation
end EulerLean.Euler.GenericInverseCompactness
