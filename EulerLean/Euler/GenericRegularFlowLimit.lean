import EulerLean.Euler.GenericInverseCompactness
import EulerLean.Euler.GlobalForwardFlowCurveLimit
import EulerLean.Euler.FlowCurveODELimit
import EulerLean.Euler.StaticInverseLimit
import EulerLean.Euler.FlowSupport

/-! Generic unit-interval limiting inverse laws and actual RLF.
ONE joint inverse-class representative and ONE forward curve extraction are
chosen from the SAME approximation sequence. The inverse AE subsubsequence
is chosen only AFTER fixing a physical time, retaining those representatives.
The real-time maps are clamped representations; no outside-unit ODE or
common all-time pointwise inverse convergence is asserted. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.GenericRegularFlowLimit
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

  (hvm : AEStronglyMeasurable (Function.uncurry v)
    (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))

include hU hfn hspeed in
private theorem inverse_at
    {Y : ℝ → Plane → Plane} (hYm : StronglyMeasurable (Function.uncurry Y))
    (hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (ball (0 : Plane) r)))
    (hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
      MemLp (Yn n t) 1 (volume.restrict (ball (0 : Plane) r)))
    (hconvY : ∀ r : ℝ, TendstoUniformly
      (fun n (t : Time) => (hn r n t).toLp (Yn n t))
      (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop)
    {Z : Plane → C(Time, Plane)} (hZm : StronglyMeasurable Z)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconvZ : ∀ᵐ x ∂volume, ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Time,
      ‖Xn (φ n) t x - Z x t‖ < ε) :
    ∀ t : Time, Flow.IsAEMeasurePreservingInverse (fun x => Z x t) (Y t) := by
  intro t
  obtain ⟨ψ, hψ, hψlim⟩ := LocalL1Completion.exists_subsequence
    (fun k n => hn ((k : ℝ) + 1) (φ n) t)
    (fun k => (hY ((k : ℝ) + 1)).memLp t t.2)
    (fun k => ((hconvY ((k : ℝ) + 1)).tendsto_at t).comp hφ.tendsto_atTop)
  have hfl : ∀ᵐ x ∂volume, Tendsto
      (fun n => Xn (φ (ψ n)) t x) atTop (𝓝 (Z x t)) := by
    filter_upwards [hconvZ] with x hx
    have ht : Tendsto (fun n => Xn (φ n) t x) atTop (𝓝 (Z x t)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hx ε hε] with n hn'
      simpa only [dist_eq_norm] using hn' t
    exact ht.comp hψ.tendsto_atTop
  have hTime : U * (t : ℝ) ≤ U := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left t.2.2 hU
  have hfb (n : ℕ) : ∀ᵐ x ∂volume, ‖Xn (φ (ψ n)) t x - x‖ ≤ U := by
    filter_upwards [IntervalLogarithmicFlowEstimate.displacement_of_spacetime_bound
      zero_le_one hU (hfn (φ (ψ n))) (hspeed (φ (ψ n)))] with x hx
    exact (hx t t.2).trans hTime
  have hgb (n : ℕ) : ∀ᵐ x ∂volume, ‖Yn (φ (ψ n)) t x - x‖ ≤ U := by
    have hUnit : Flow.IsInvertibleRegularLagrangianFlow
        (un (φ (ψ n))) (Xn (φ (ψ n))) (Yn (φ (ψ n))) :=
      ⟨(hfn (φ (ψ n))).measurable, (hfn (φ (ψ n))).inverse_at,
        (hfn (φ (ψ n))).trajectories⟩
    have hOpen : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Ioo 0 1)).prod volume),
        ‖un (φ (ψ n)) z.1 z.2‖ ≤ U :=
      (hspeed (φ (ψ n))).filter_mono (ae_mono (Measure.prod_mono
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) le_rfl))
    filter_upwards [hUnit.inverse_displacement_of_spacetime_ae_bound hU hOpen t t.2] with x hx
    exact hx.trans hTime
  have hfm : Measurable (fun x => Z x t) :=
    ((continuous_eval_const t).comp_stronglyMeasurable hZm).measurable
  have hgm : Measurable (Y t) :=
    (hYm.comp_measurable (measurable_const.prodMk measurable_id)).measurable
  exact StaticInverseLimit.inverse_pair hU hfm hgm
    (fun n => (hfn (φ (ψ n))).inverse_at t t.2) hfb hgb hfl hψlim

include hU hq hfn hum hJm hweak hJq hJNI hJB hspeed hlocal herror hInvCt hvm in
theorem exists_regularFlow :
    ∃ Y : ℝ → Plane → Plane, StronglyMeasurable (Function.uncurry Y) ∧
      ∃ hY : ∀ r : ℝ, StrongLpPath Y 1 le_rfl (volume.restrict (ball (0 : Plane) r)),
      ∃ hn : ∀ (r : ℝ) (n : ℕ) (t : Time),
        MemLp (Yn n t) 1 (volume.restrict (ball (0 : Plane) r)),
      (∀ r : ℝ, TendstoUniformly
        (fun n (t : Time) => (hn r n t).toLp (Yn n t))
        (fun t : Time => ((hY r).memLp t t.2).toLp (Y t)) atTop) ∧
      ∃ Z : Plane → C(Time, Plane), StronglyMeasurable Z ∧
        Measurable (fun p : Time × Plane => Z p.2 p.1) ∧
        (∀ k : ℕ, MemLp Z 1 (LocalL1Completion.ballMeasure k)) ∧
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          (∀ᵐ x ∂volume, LipschitzWith U.toNNReal (Z x) ∧
            Z x ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x ∧
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ t : Time,
              ‖Xn (φ n) t x - Z x t‖ < ε) ∧
          (∀ t : Time, Flow.IsAEMeasurePreservingInverse (fun x => Z x t) (Y t)) ∧
          let F := CurveFlowRealization.map zero_le_one Z
          Measurable (Function.uncurry F) ∧
          Flow.IsInvertibleRegularLagrangianFlow v F Y ∧
          ∀ᵐ x ∂volume, ∀ t : ℝ, ‖F t x - x‖ ≤ U := by
  obtain ⟨Y, hYm, hY, hn, hconvY⟩ := GenericInverseCompactness.exists_joint_inverse
    hU hq hfn hum hJm hweak hJq hJNI hJB hspeed hlocal herror hInvCt
  obtain ⟨Z, hZm, hZjoint, hZLp, φ, hφ, hZconv⟩ :=
    GlobalForwardFlowCurveLimit.exists_limit zero_le_one hU hfn hq
      hum hJm hweak hJq hJNI hJB hspeed hlocal herror
  have hInv := inverse_at hU hfn hspeed hYm hY hn hconvY hZm hφ
    (hZconv.mono fun _ hx => hx.2.2)
  have hZ : ∀ᵐ x ∂volume, LipschitzWith U.toNNReal (Z x) ∧
      Z x ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x :=
    hZconv.mono fun _ hx => ⟨hx.1, hx.2.1⟩
  have hconvZ := hZconv.mono fun _ hx => hx.2.2
  have hTraj := FlowCurveODELimit.trajectories zero_le_one hU hfn hum hvm hspeed
    hZm hZ hφ hconvZ hlocal herror
  let F := CurveFlowRealization.map zero_le_one Z
  have hFm : Measurable (Function.uncurry F) :=
    CurveFlowRealization.measurable zero_le_one hZm
  have hFlow : Flow.IsInvertibleRegularLagrangianFlow v F Y := by
    refine ⟨?_, ?_, ?_⟩
    · exact hFm.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
    · intro t ht
      have he : F t = fun x => Z x ⟨t, ht⟩ :=
        funext (CurveFlowRealization.map_eq zero_le_one Z ht)
      rw [he]
      exact hInv ⟨t, ht⟩
    · filter_upwards [hTraj] with x hx
      exact ⟨hx.1, hx.2.1, hx.2.2.2.2⟩
  refine ⟨Y, hYm, hY, hn, hconvY, Z, hZm, hZjoint, hZLp, φ, hφ, hZconv, hInv,
    hFm, hFlow, ?_⟩
  simpa only [mul_one] using CurveFlowRealization.displacement zero_le_one hU hZ

end Approximation
end EulerLean.Euler.GenericRegularFlowLimit
