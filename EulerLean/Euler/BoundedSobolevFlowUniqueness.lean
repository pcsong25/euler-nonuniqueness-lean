import EulerLean.Euler.InverseFlowConvergence
import EulerLean.Euler.FlowSupport
import EulerLean.Euler.CanonicalLocalTimeCompactness
import EulerLean.Foundation.LocalL1Completion
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.DenseEmbedding

/-! Uniqueness of actual bounded divergence-free Sobolev RLFs.
Original-data header and physical unit interval are retained. Per-time inverse
AE equality is upgraded to common-label ALL-time forward equality using actual
AC trajectories, never continuity or a common null set for inverse maps. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Euler.BoundedSobolevFlowUniqueness
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

private theorem inverse_eq_of_constant_uniform
    {A B : ℝ → Plane → Plane}
    (h : Compactness.UniformLocalInverseConvergence (fun _ : ℕ => A) B) :
    ∀ t ∈ Icc (0 : ℝ) 1, A t =ᵐ[volume] B t := by
  intro t ht
  have hball (R : ℝ) (hR : 0 < R) :
      A t =ᵐ[volume.restrict (ball (0 : Plane) R)] B t := by
    let μ : Measure Plane := volume.restrict (ball (0 : Plane) R)
    have hself : TendstoInMeasure μ (fun _ : ℕ => A t) atTop (A t) := by
      apply tendstoInMeasure_iff_norm.mpr
      intro ε hε
      simpa only [sub_self, norm_zero, not_le.mpr hε, Set.ofPred_false, measure_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    have hother : TendstoInMeasure μ (fun _ : ℕ => A t) atTop (B t) := by
      apply tendstoInMeasure_iff_norm.mpr
      intro ε hε
      apply ENNReal.tendsto_atTop_zero.mpr
      intro δ hδ
      by_cases hδtop : δ = ⊤
      · exact ⟨0, fun _ _ => hδtop ▸ le_top⟩
      have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
      obtain ⟨N, hN⟩ := eventually_atTop.mp (h R hR (ε / 2) (half_pos hε) δ.toReal hδreal)
      refine ⟨N, fun n hn => ?_⟩
      have hb : volume {x | x ∈ ball (0 : Plane) R ∧ ε / 2 < ‖A t x - B t x‖} ≤ δ :=
        (hN n hn t ht).le.trans_eq (ENNReal.ofReal_toReal hδtop)
      dsimp only [μ]
      rw [Measure.restrict_apply' measurableSet_ball]
      apply le_trans (measure_mono ?_) hb
      intro x hx
      exact ⟨hx.2, (half_lt_self hε).trans_le hx.1⟩
    exact tendstoInMeasure_ae_unique hself hother
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ,
      x ∈ ball (0 : Plane) ((k : ℝ) + 1) → A t x = B t x := by
    apply ae_all_iff.mpr
    intro k
    exact (ae_restrict_iff' measurableSet_ball).mp (hball ((k : ℝ) + 1) (by positivity))
  filter_upwards [hall] with x hx
  obtain ⟨k, hk⟩ := LocalL1Completion.exists_ball x
  exact hx k (mem_ball_zero_iff.mpr hk)

private theorem forward_eq_of_inverse_eq
    {F1 Y1 F2 Y2 : Plane → Plane}
    (h1 : Flow.IsAEMeasurePreservingInverse F1 Y1)
    (h2 : Flow.IsAEMeasurePreservingInverse F2 Y2)
    (hY : Y1 =ᵐ[volume] Y2) : F1 =ᵐ[volume] F2 := by
  filter_upwards [h1.left_inverse_ae,
    h1.measurePreserving.quasiMeasurePreserving.ae hY,
    h1.measurePreserving.quasiMeasurePreserving.ae h2.right_inverse_ae] with x hleft heq hright
  have hY2 : Y2 (F1 x) = x := heq.symm.trans hleft
  rw [hY2] at hright
  exact hright.symm

theorem unique_regularFlow {u : ℝ → Plane → Plane}
    {J : ℝ → Plane → Plane →L[ℝ] Plane} {U q : ℝ}
    (hU : 0 ≤ U) (hq : 1 < q)
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hspeed : ∀ᵐ z ∂(((volume : Measure ℝ).restrict (Icc 0 1)).prod volume),
      ‖u z.1 z.2‖ ≤ U)
    (hJm : AEStronglyMeasurable (Function.uncurry J)
      (((volume : Measure ℝ).restrict (Icc 0 1)).prod volume))
    (hWeakLp : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      CanonicalWeakGradient.IsWeakJacobian (u t) (J t) ∧
        MemLp (J t) (ENNReal.ofReal q) volume)
    (hNI : Integrable (fun t => (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal)
      ((volume : Measure ℝ).restrict (Icc 0 1)))
    (hdiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 1)),
      ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        Integrable (fun z : Plane => fderiv ℝ ψ z (u t z)) volume ∧
          (∫ z : Plane, fderiv ℝ ψ z (u t z)) = 0)
    {F1 Y1 F2 Y2 : ℝ → Plane → Plane}
    (h1 : Flow.IsInvertibleRegularLagrangianFlow u F1 Y1)
    (h2 : Flow.IsInvertibleRegularLagrangianFlow u F2 Y2) :
    (∀ᵐ x ∂volume, ∀ t ∈ Icc (0 : ℝ) 1, F1 t x = F2 t x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Y1 t =ᵐ[volume] Y2 t := by
  have _ := hdiv
  let K : ℝ := ∫ t in Icc (0 : ℝ) 1, (eLpNorm (J t) (ENNReal.ofReal q) volume).toReal
  have hlocal (S : ℝ) (_hS : 0 < S) (_n : ℕ) :
      Integrable (fun z : ℝ × Plane => ‖u z.1 z.2 - u z.1 z.2‖)
        (((volume : Measure ℝ).restrict (Icc 0 1)).prod
          (volume.restrict (ball (0 : Plane) S))) := by
    simp only [sub_self, norm_zero]
    exact ⟨aestronglyMeasurable_const, by simp [HasFiniteIntegral]⟩
  have hzero (S : ℝ) : BackwardFlowConvergence.localError 1 S u u = 0 := by
    simp [BackwardFlowConvergence.localError]
  have herror (S : ℝ) (_hS : 0 < S) :
      Tendsto (fun _ : ℕ => BackwardFlowConvergence.localError 1 S u u) atTop (𝓝 0) := by
    simpa only [hzero S] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hconv := InverseFlowConvergence.uniformLocalInverseConvergence
    (U := U) (K := K) (un := fun _ : ℕ => u) (v := u) (Jn := fun _ : ℕ => J)
    (Xn := fun _ : ℕ => F1) (Yn := fun _ : ℕ => Y1) (X := F2) (Y := Y2)
    hU (fun _ => h1) h2 hq (fun _ => hu) (fun _ => hJm)
    (fun _ => hWeakLp.mono fun _ ht => ht.1)
    (fun _ => hWeakLp.mono fun _ ht => ht.2)
    (fun _ => hNI) (fun _ => le_rfl) (fun _ => hspeed) hspeed hlocal herror
  have hInv : ∀ t ∈ Icc (0 : ℝ) 1, Y1 t =ᵐ[volume] Y2 t :=
    inverse_eq_of_constant_uniform hconv
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : F1 t =ᵐ[volume] F2 t :=
    forward_eq_of_inverse_eq (h1.inverse_at t ht) (h2.inverse_at t ht) (hInv t ht)
  have : Nonempty CanonicalLocalTimeCompactness.Time := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let D : ℕ → CanonicalLocalTimeCompactness.Time :=
    TopologicalSpace.denseSeq CanonicalLocalTimeCompactness.Time
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  have hDense : ∀ᵐ x ∂volume, ∀ n : ℕ, F1 (D n) x = F2 (D n) x :=
    ae_all_iff.mpr fun n => hF (D n) (D n).property
  refine ⟨?_, hInv⟩
  filter_upwards [hDense, h1.trajectories, h2.trajectories] with x hx hx1 hx2
  have hC1 : ContinuousOn (fun t : ℝ => F1 t x) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hx1.1.continuousOn
  have hC2 : ContinuousOn (fun t : ℝ => F2 t x) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hx2.1.continuousOn
  have hT1 : Continuous (fun t : CanonicalLocalTimeCompactness.Time => F1 t x) :=
    hC1.comp_continuous continuous_subtype_val fun t => t.property
  have hT2 : Continuous (fun t : CanonicalLocalTimeCompactness.Time => F2 t x) :=
    hC2.comp_continuous continuous_subtype_val fun t => t.property
  have heq : (fun t : CanonicalLocalTimeCompactness.Time => F1 t x) =
      (fun t : CanonicalLocalTimeCompactness.Time => F2 t x) :=
    hD.equalizer hT1 hT2 (funext hx)
  intro t ht
  exact congrFun heq ⟨t, ht⟩

end EulerLean.Euler.BoundedSobolevFlowUniqueness
