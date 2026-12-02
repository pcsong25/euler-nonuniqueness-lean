import EulerLean.Euler.FlowCauchyInMeasure
import EulerLean.Euler.FlowCurveSelection
import EulerLean.Euler.BoundedCurveLimit

/-!
# Genuine common-label uniform trajectory limits without a limiting flow

All approximating maps are actual interval RLFs. The actual Sobolev/logarithmic
stability theorem derives uniform-time Cauchy-in-measure from joint weak
Jacobians, genuine uniform time-integrated Lq bounds, common spacetime speed,
and LOCAL drift L1 convergence. No limiting flow or path-cost oracle is input.

Actual MP slices, skew MP/Fubini and AC trajectories construct genuinely
measurable C([0,T],Plane)-valued representatives agreeing with the ORIGINAL
flows for ALL times on ONE common conull set for each n. Their true curve norm
is bounded by R+U*T on B_R. The finite-grid and complete path-space L1 theorems
then produce a whole-sequence L1 limit and ONE strict subsequence converging
uniformly over EVERY time on ONE conull set of labels in B_R. These SAME labels
retain the common temporal Lipschitz constant and the actual initial position.

This is a genuine trajectory limit on one finite label ball. It is not merely
an arbitrary every-time-AE representative of time-indexed L1 classes. Global
spatial gluing, MP/inverse identities and convergence of the drift composition
in the trajectory ODE still require proof. No temporal Lipschitz assertion for
inverse maps, limiting RLF or Euler equation is assumed or concluded.
-/

noncomputable section
namespace EulerLean.Euler.ForwardFlowCurveLimit
open Set Filter MeasureTheory Measure Metric
open scoped ENNReal Topology

theorem exists_limit {T U R K : ℝ} (hT : 0≤T) (hU : 0≤U) (hR : 0<R)
    {un : ℕ → ℝ → Plane → Plane} {v : ℝ → Plane → Plane}
    {Jn : ℕ → ℝ → Plane → Plane →L[ℝ] Plane} {Xn Yn : ℕ → ℝ → Plane → Plane}
    (hfn : ∀ n, Flow.IsInvertibleRegularLagrangianFlowOn T (un n) (Xn n) (Yn n))
    {q : ℝ} (hq : 1<q)
    (hum : ∀ n,AEStronglyMeasurable (Function.uncurry (un n))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hJm : ∀ n,AEStronglyMeasurable (Function.uncurry (Jn n))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod volume))
    (hweak : ∀ n,∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 T)),
      CanonicalWeakGradient.IsWeakJacobian (un n t) (Jn n t))
    (hJq : ∀ n,∀ᵐ t ∂((volume:Measure ℝ).restrict (Icc 0 T)),MemLp (Jn n t) (ENNReal.ofReal q) volume)
    (hJNI : ∀ n,Integrable (fun t ↦ (eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)
      ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hJB : ∀ n,(∫t in Icc 0 T,(eLpNorm (Jn n t) (ENNReal.ofReal q) volume).toReal)≤K)
    (hspeed : ∀ n,∀ᵐ z ∂(((volume:Measure ℝ).restrict (Icc 0 T)).prod volume),‖un n z.1 z.2‖≤U)
    (hlocal : ∀ n,Integrable (fun z:ℝ×Plane ↦ ‖un n z.1 z.2-v z.1 z.2‖)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume.restrict (ball (0:Plane) (R+U*T)))))
    (herror : Tendsto (fun n ↦ BackwardFlowConvergence.localError T (R+U*T) (un n) v) atTop (𝓝 0)) :
    ∃ F : ℕ → Plane → C(Icc (0:ℝ) T,Plane),
      (∀ n,@Measurable Plane C(Icc (0:ℝ) T,Plane) _ (borel _) (F n)) ∧
      (∀ n,∀ᵐ x ∂volume,∀ t:Icc (0:ℝ) T,F n x t=Xn n t x) ∧
      ∃ hF : ∀ n,MemLp (F n) 1 (volume.restrict (ball (0:Plane) R)),
      ∃ Z : Lp C(Icc (0:ℝ) T,Plane) 1 (volume.restrict (ball (0:Plane) R)),
        Tendsto (fun n ↦ (hF n).toLp (F n)) atTop (𝓝 Z) ∧
        ∃ φ:ℕ→ℕ,StrictMono φ ∧ ∀ᵐ x ∂volume.restrict (ball (0:Plane) R),
          LipschitzWith U.toNNReal (Z x) ∧ Z x ⟨0,⟨le_rfl,hT⟩⟩=x ∧
          ∀ ε>0,∀ᶠ n in atTop,∀ t:Icc (0:ℝ) T,‖Xn (φ n) t x-Z x t‖<ε := by
  classical
  let μ : Measure Plane := volume.restrict (ball (0:Plane) R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  choose F hFm hFprop using fun n ↦ FlowCurveSelection.exists_curves hT hU (hfn n) (hspeed n)
  have hb (n:ℕ) : ∀ᵐ x ∂μ,‖F n x‖≤R+U*T :=
    FlowCurveSelection.norm_bound_on_ball hT hU hR.le ((hFprop n).mono fun _ hx ↦ hx.2)
  have hLip (n:ℕ) : ∀ᵐ x ∂μ,LipschitzWith U.toNNReal (F n x) :=
    ((hFprop n).mono fun _ hx ↦ hx.2.1).filter_mono (ae_mono Measure.restrict_le_self)
  have heq (n:ℕ) : ∀ᵐ x ∂μ,∀ t:Icc (0:ℝ) T,F n x t=Xn n t x :=
    ((hFprop n).mono fun _ hx ↦ hx.1).filter_mono (ae_mono Measure.restrict_le_self)
  have hc : ∀ ε>0,∀ η>0,∃ N:ℕ,∀ n≥N,∀ m≥N,∀ t:Icc (0:ℝ) T,
      μ {x | ε<dist (F n x t) (F m x t)}<ENNReal.ofReal η := by
    intro ε hε η hη
    obtain ⟨N,hN⟩ := FlowCauchyInMeasure.uniform_cauchy_of_local_convergence hT hU hfn hq
      hum hJm hweak hJq hJNI hJB hspeed hlocal herror ε hε η hη
    refine ⟨N,fun n hn m hm t ↦ ?_⟩
    have he : {x | ε<dist (F n x t) (F m x t)}=ᵐ[μ]
        {x | ε<‖Xn n t x-Xn m t x‖} := by
      filter_upwards [heq n,heq m] with x hx hy
      apply propext
      change (ε<dist (F n x t) (F m x t)) ↔ (ε<‖Xn n t x-Xn m t x‖)
      rw [hx t,hy t,dist_eq_norm]
    rw [measure_congr he]
    exact (hN n hn m hm t t.property).1
  have hB : 0≤R+U*T := by positivity
  obtain ⟨Z,hZ,φ,hφ,hconv⟩ := BoundedCurveLimit.exists_limit hB hU hFm hb hLip hc
  refine ⟨F,hFm,fun n ↦ (hFprop n).mono (fun _ hx ↦ hx.1),
    fun n ↦ BoundedCurveLimit.memLp_one hFm hb n,Z,hZ,φ,hφ,?_⟩
  have hi : ∀ᵐ x ∂μ,∀ n,F n x ⟨0,⟨le_rfl,hT⟩⟩=x :=
    ae_all_iff.mpr (fun n ↦ ((hFprop n).mono fun _ hx ↦ hx.2.2).filter_mono
      (ae_mono Measure.restrict_le_self))
  have heAll : ∀ᵐ x ∂μ,∀ n,∀ t:Icc (0:ℝ) T,F n x t=Xn n t x := ae_all_iff.mpr heq
  filter_upwards [hconv,hi,heAll] with x hx hxi hxe
  have hzero := (continuous_eval_const (⟨0,⟨le_rfl,hT⟩⟩:Icc (0:ℝ) T)).tendsto (Z x) |>.comp hx.1
  have hinit : Z x ⟨0,⟨le_rfl,hT⟩⟩=x := by
    apply tendsto_nhds_unique hzero
    change Tendsto (fun n ↦ F (φ n) x ⟨0,⟨le_rfl,hT⟩⟩) atTop (𝓝 x)
    simpa only [hxi] using (tendsto_const_nhds: Tendsto (fun _:ℕ ↦ x) atTop (𝓝 x))
  refine ⟨hx.2,hinit,fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hx.1 ε hε] with n hn t
  have hd : dist (F (φ n) x t) (Z x t)<ε := (ContinuousMap.dist_apply_le_dist t).trans_lt hn
  simpa only [hxe (φ n) t,dist_eq_norm] using hd

end EulerLean.Euler.ForwardFlowCurveLimit
