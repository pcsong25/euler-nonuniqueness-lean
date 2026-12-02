import EulerLean.Foundation.MeasurableContinuousCurves
import EulerLean.Euler.BackwardRegularFlow

/-!
# Actual measurable continuous-curve representatives of an RLF

Genuine spacetime speed, actual skew MP/Fubini and AC trajectories yield the
proved common-label all-pair-time Lipschitz bound. The actual maps are measurable
at each physical time by MP. The genuine measurable continuous-curve selection
therefore agrees with the ORIGINAL trajectories at EVERY time on ONE conull
label set, retaining the actual initial position and common Lipschitz constant.

On a finite label ball this SAME curve representative has the actual uniform
curve-norm bound R+U*T. No continuous-curve measurability, curve regularity,
displacement bound, limiting flow or derivative of a limit is assumed.
-/

noncomputable section
namespace EulerLean.Euler.FlowCurveSelection
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem exists_curves {T U : ℝ} (hT : 0≤T) (hU : 0≤U)
    {u X Y : ℝ → Plane → Plane} (hf : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (hspeed : ∀ᵐ z ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume), ‖u z.1 z.2‖≤U) :
    ∃ F : Plane → C(Icc (0:ℝ) T,Plane),
      @Measurable Plane C(Icc (0:ℝ) T,Plane) _ (borel _) F ∧
      ∀ᵐ x ∂volume, (∀ t:Icc (0:ℝ) T,F x t=X t x) ∧
        LipschitzWith U.toNNReal (F x) ∧ F x ⟨0,⟨le_rfl,hT⟩⟩=x := by
  have hLip : ∀ᵐ x ∂volume, LipschitzWith U.toNNReal (fun t:Icc (0:ℝ) T ↦ X t x) := by
    filter_upwards [BackwardRegularFlow.trajectories_lipschitz hT hU hf hspeed] with x hx
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro s t
    exact (lipschitzOnWith_iff_dist_le_mul.mp hx) s s.property t t.property
  have hm (t:Icc (0:ℝ) T) : Measurable (fun x ↦ X t x) :=
    (hf.inverse_at t t.property).measurePreserving.measurable
  obtain ⟨F,hFm,hFeq⟩ := MeasurableContinuousCurves.exists_measurable_curves
    (fun x (t:Icc (0:ℝ) T) ↦ X t x) hm (hLip.mono fun _ hx ↦ hx.continuous)
  refine ⟨F,hFm,?_⟩
  filter_upwards [hFeq,hLip,hf.trajectories] with x hx hxl hxt
  refine ⟨hx,?_,?_⟩
  · have he : (F x:Icc (0:ℝ) T → Plane)=(fun t:Icc (0:ℝ) T ↦ X t x) := funext hx
    rw [he]
    exact hxl
  · exact (hx ⟨0,⟨le_rfl,hT⟩⟩).trans hxt.2.1

theorem norm_bound_on_ball {T U R : ℝ} (hT : 0≤T) (hU : 0≤U) (hR : 0≤R)
    {F : Plane → C(Icc (0:ℝ) T,Plane)}
    (hF : ∀ᵐ x ∂volume, LipschitzWith U.toNNReal (F x) ∧ F x ⟨0,⟨le_rfl,hT⟩⟩=x) :
    ∀ᵐ x ∂volume.restrict (ball (0:Plane) R), ‖F x‖≤R+U*T := by
  filter_upwards [hF.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_ball] with x hx hxr
  apply (ContinuousMap.norm_le _ (by positivity : 0≤R+U*T)).mpr
  intro t
  have hd := hx.1.dist_le_mul t ⟨0,⟨le_rfl,hT⟩⟩
  have ht : dist t (⟨0,⟨le_rfl,hT⟩⟩:Icc (0:ℝ) T)≤T := by
    change dist (t:ℝ) 0≤T
    simpa only [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg t.property.1] using t.property.2
  rw [hx.2,dist_eq_norm,Real.coe_toNNReal _ hU] at hd
  have hdx : ‖F x t-x‖≤U*T := hd.trans (mul_le_mul_of_nonneg_left ht hU)
  have hxb : ‖x‖≤R := (mem_ball_zero_iff.mp hxr).le
  have hn : ‖F x t‖≤‖F x t-x‖+‖x‖ := by
    simpa only [sub_add_cancel] using norm_add_le (F x t-x) x
  linarith

end EulerLean.Euler.FlowCurveSelection
