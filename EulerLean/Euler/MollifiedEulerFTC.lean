import EulerLean.Foundation.WeakTimeFTC
import EulerLean.Euler.MollifiedMomentumTime
import EulerLean.Euler.BoundedEulerPressureBounds
import EulerLean.Euler.BoundedEulerMomentum

/-!
# Actual endpoint FTC for the mollified constructed Euler field

Source: the mollified time estimate preceding (6.7), PDF p.65.
Continuity of the actual velocity gives continuity of its spatial convolution
by genuine dominated convergence. Uniform L6 velocity/L3 pressure and joint
measurability give the literal negative smoothed stress divergence genuine
time integrability. The previously proved weak momentum equation then gives
the FTC for the SAME convolution at every closed temporal endpoint.

The constructed-field wrapper derives all of those inputs from the actual
bounded compact construction and the SAME existing joint Poisson pressure.
No weak momentum, time derivative, time continuity, or integrability of the
desired derivative is supplied to that wrapper. Constants in the common
norm bounds use only the initial L1/Lq bound and support, not an L∞ norm.
The optimized local-L2 one-half modulus (6.7) remains a separate step.
-/

noncomputable section
namespace EulerLean.Euler.MollifiedEulerFTC

open Set Filter MeasureTheory WeakEquation CompactConvolutionLp MollifiedMomentumTime
open BoundedEulerTimeAverages CompactLabelTransport
open scoped ENNReal Topology Convolution

theorem continuousOn_convolve {u : ℝ → Plane → Plane} {U : ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    ContinuousOn (fun t => convolve ρ (u t) x) (Icc (0 : ℝ) 1) := by
  have hspace (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Continuous (fun y => u t (x - y)) :=
    hu.comp_continuous (f := fun y : Plane => (t, x - y))
      (continuous_const.prodMk (continuous_const.sub continuous_id)) (fun _ => ⟨ht, mem_univ _⟩)
  have htime (y : Plane) : ContinuousOn (fun t => ρ y • u t (x - y)) (Icc (0 : ℝ) 1) := by
    have hv : ContinuousOn (fun t => u t (x - y)) (Icc (0 : ℝ) 1) :=
      hu.comp (f := fun t : ℝ => (t, x - y))
      (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht, mem_univ _⟩)
    have hsmul : ContinuousOn ((fun _ : ℝ => ρ y) • fun t => u t (x - y)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.smul hv
    have heq : ((fun _ : ℝ => ρ y) • fun t => u t (x - y)) = fun t => ρ y • u t (x - y) := by
      funext t
      rfl
    rwa [heq] at hsmul
  have hI := (hρ.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure Plane)) hc).norm.mul_const U
  have hcont : ContinuousOn (fun t => ∫ y, ρ y • u t (x - y)) (Icc (0 : ℝ) 1) := by
    apply continuousOn_of_dominated
      (bound := fun y => ‖ρ y‖ * U)
    · intro t ht
      exact (hρ.continuous.smul (hspace t ht)).aestronglyMeasurable
    · intro t ht
      exact Eventually.of_forall fun y => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hU t ht _) (norm_nonneg _)
    · exact hI
    · exact Eventually.of_forall htime
  exact hcont

/-- Actual L1 time sections of both smoothed velocity and literal smoothed
stress divergence. The constant time weight is genuinely integrable. -/
theorem integrable_sections {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
    (hP : AEStronglyMeasurable (Function.uncurry P) (timeMeasure.prod volume))
    {C6 CP : ℝ} (hC6 : 0 ≤ C6) (hCP : 0 ≤ CP)
    (hu6 : ∀ᵐ t ∂timeMeasure, MemLp (u t) 6 volume ∧ (eLpNorm (u t) 6 volume).toReal ≤ C6)
    (hP3 : ∀ᵐ t ∂timeMeasure, MemLp (P t) 3 volume ∧ (eLpNorm (P t) 3 volume).toReal ≤ CP)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun t => convolve ρ (u t) x) timeMeasure ∧
      Integrable (fun t => timeDerivative ρ u P t x) timeMeasure := by
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) timeMeasure := integrable_const 1
  have hs (l : Plane →L[ℝ] ℝ) (hl : ∀ z, ‖l z‖ ≤ ‖z‖) (e : Plane) (he : ‖e‖ ≤ 1) :
      ∀ᵐ t ∂timeMeasure, MemLp (MomentumStress.row l e (u t) (P t)) 3 volume ∧
        (eLpNorm (MomentumStress.row l e (u t) (P t)) 3 volume).toReal ≤ C6 ^ 2 + CP := by
    filter_upwards [hu6, hP3] with t ht hp
    have hr := row_memLp_three_and_bound ht.1 hp.1 l hl e he
    exact ⟨hr.1, hr.2.trans (add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg ht.2 2) hp.2)⟩
  have ha := integrable_weighted_convolve hu (by norm_num : (1 : ℝ) < 6) hC6
    (by simpa only [ENNReal.ofReal_ofNat] using hu6) hone hρ hc x
  have hb := integrable_weighted_convolve (F := fun t => MomentumStress.row Complex.reCLM 1 (u t) (P t))
    (MomentumStress.aestronglyMeasurable_row hu hP _ _) (by norm_num : (1 : ℝ) < 3)
    (add_nonneg (sq_nonneg _) hCP)
    (by simpa only [ENNReal.ofReal_ofNat] using hs Complex.reCLM (fun z => Complex.abs_re_le_norm z) 1 (by simp))
    hone (SmoothedResidual.contDiff_directionalKernel hρ 1)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc 1) x
  have hi := integrable_weighted_convolve (F := fun t => MomentumStress.row Complex.imCLM Complex.I (u t) (P t))
    (MomentumStress.aestronglyMeasurable_row hu hP _ _) (by norm_num : (1 : ℝ) < 3)
    (add_nonneg (sq_nonneg _) hCP)
    (by simpa only [ENNReal.ofReal_ofNat] using hs Complex.imCLM (fun z => Complex.abs_im_le_norm z) Complex.I (by simp))
    hone (SmoothedResidual.contDiff_directionalKernel hρ Complex.I)
    (SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I) x
  simp only [one_smul] at ha hb hi
  refine ⟨ha, (hb.neg.sub hi).congr ?_⟩
  filter_upwards with t
  rfl

/-- Genuine weak momentum, continuity and finite section bounds imply the
FTC for the original mollified representative, including times zero and one. -/
theorem integral_eq_sub {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hEuler : HasWeakEulerMomentum u P)
    (hu : AEStronglyMeasurable (Function.uncurry u) (timeMeasure.prod volume))
    (hP : AEStronglyMeasurable (Function.uncurry P) (timeMeasure.prod volume))
    (hcont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ univ))
    {U C6 CP : ℝ} (hU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    (hC6 : 0 ≤ C6) (hCP : 0 ≤ CP)
    (hu6 : ∀ᵐ t ∂timeMeasure, MemLp (u t) 6 volume ∧ (eLpNorm (u t) 6 volume).toReal ≤ C6)
    (hP3 : ∀ᵐ t ∂timeMeasure, MemLp (P t) 3 volume ∧ (eLpNorm (P t) 3 volume).toReal ≤ CP)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun t => timeDerivative ρ u P t x) timeMeasure ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (∫ r in s..t, timeDerivative ρ u P r x) = convolve ρ (u t) x - convolve ρ (u s) x := by
  have hg := (integrable_sections hu hP hC6 hCP hu6 hP3 hρ hc x).2
  refine ⟨hg, fun s hs t ht => WeakTimeFTC.integral_eq_sub (by norm_num)
    (continuousOn_convolve hcont hU hρ hc x) hg ?_ hs ht⟩
  intro h hh hhc hhs
  exact (weak_time_identity hEuler hu hP hC6 hCP hu6 hP3 hh hhc hhs hρ hc x).2.2

def derivativeKernelBound (ρ : Plane → ℝ) : ℝ :=
  (eLpNorm (SmoothedResidual.directionalKernel ρ 1) (ENNReal.ofReal (Real.conjExponent 3)) volume).toReal +
    (eLpNorm (SmoothedResidual.directionalKernel ρ Complex.I) (ENNReal.ofReal (Real.conjExponent 3)) volume).toReal

theorem norm_timeDerivative_le {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    {t : ℝ} (hu : MemLp (u t) 6 volume) (hP : MemLp (P t) 3 volume)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    ‖timeDerivative ρ u P t x‖ ≤ derivativeKernelBound ρ *
      ((eLpNorm (u t) 6 volume).toReal ^ 2 + (eLpNorm (P t) 3 volume).toReal) := by
  have : ENNReal.HolderTriple (ENNReal.ofReal (Real.conjExponent 3)) 3 1 := by
    simpa only [ENNReal.ofReal_ofNat] using
      (Real.HolderConjugate.conjExponent (by norm_num : (1 : ℝ) < 3)).symm.ennrealOfReal
  have hr1 := row_memLp_three_and_bound hu hP Complex.reCLM (fun z => Complex.abs_re_le_norm z) 1 (by simp)
  have hri := row_memLp_three_and_bound hu hP Complex.imCLM (fun z => Complex.abs_im_le_norm z) Complex.I (by simp)
  have hk1 : MemLp (SmoothedResidual.directionalKernel ρ 1) (ENNReal.ofReal (Real.conjExponent 3)) volume :=
    (SmoothedResidual.contDiff_directionalKernel hρ 1).continuous.memLp_of_hasCompactSupport
      (SmoothedResidual.hasCompactSupport_directionalKernel hc 1)
  have hki : MemLp (SmoothedResidual.directionalKernel ρ Complex.I) (ENNReal.ofReal (Real.conjExponent 3)) volume :=
    (SmoothedResidual.contDiff_directionalKernel hρ Complex.I).continuous.memLp_of_hasCompactSupport
      (SmoothedResidual.hasCompactSupport_directionalKernel hc Complex.I)
  have h1 := (integrable_and_norm_le_of_holder hr1.1 hk1 x).2
  have hi := (integrable_and_norm_le_of_holder hri.1 hki x).2
  have hn := norm_sub_le
    (-convolve (SmoothedResidual.directionalKernel ρ 1) (MomentumStress.row Complex.reCLM 1 (u t) (P t)) x)
    (convolve (SmoothedResidual.directionalKernel ρ Complex.I)
      (MomentumStress.row Complex.imCLM Complex.I (u t) (P t)) x)
  rw [norm_neg] at hn
  exact hn.trans ((add_le_add
    (h1.trans (mul_le_mul_of_nonneg_left hr1.2 ENNReal.toReal_nonneg))
    (hi.trans (mul_le_mul_of_nonneg_left hri.2 ENNReal.toReal_nonneg))).trans_eq (by unfold derivativeKernelBound; ring))

/-- A fixed-kernel time constant using only the common source norms/support. -/
def timeBound (q M R : ℝ) (ρ : Plane → ℝ) : ℝ :=
  derivativeKernelBound ρ *
    (CanonicalGlobalLp.l6Bound q M (BoundedEulerSupport.supportRadius q M R) ^ 2 +
      BoundedEulerPressureBounds.uniformBound q M R)

section Construction
variable {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
  {R : ℝ} (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
  {X : ℕ → ℝ → C(Labels R, Plane)}
  (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n))
  {P : ℝ → Plane → ℝ} (hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P)
include h1 hTop hsupport hX hP

/-- All analytic, weak PDE, and continuity inputs are discharged for the
actual constructed field and the SAME joint pressure. -/
theorem constructed_integral_eq_sub {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    Integrable (fun t => timeDerivative ρ (BoundedEulerFlow.field w₀ R X) P t x) timeMeasure ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (∫ r in s..t, timeDerivative ρ (BoundedEulerFlow.field w₀ R X) P r x) =
          convolve ρ (BoundedEulerFlow.field w₀ R X t) x - convolve ρ (BoundedEulerFlow.field w₀ R X s) x := by
  have hU : AEStronglyMeasurable (Function.uncurry (BoundedEulerFlow.field w₀ R X))
      (timeMeasure.prod volume) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact BoundedEulerTransport.velocity_measurable h1 hTop hsupport hX
  have h6 := BoundedEulerSupport.memLp_six_field_and_bound h1 hTop hsupport hX hq hM
  have hp3 := BoundedEulerPressureBounds.pressure_bound_at h1 hTop hsupport hX hq hM hP
  exact integral_eq_sub (BoundedEulerMomentum.weakEuler h1 hTop hsupport hX hP).1
    hU hP.1.aestronglyMeasurable
    (RegularizedVelocityLimit.limitVelocity_properties h1 hTop hsupport hX).2.1
    (BoundedEulerSupport.field_speed_of_initial_lq_bound h1 hTop hsupport hX hq hM)
    (CanonicalGlobalLp.l6Bound_pos _ _ _).le (BoundedEulerPressureBounds.uniformBound_pos _ _ _).le
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact h6 t (Ioo_subset_Icc_self ht))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; exact hp3 t (Ioo_subset_Icc_self ht))
    hρ hc x

/-- The SAME constructed convolution has an actual fixed-kernel Lipschitz
time bound with no vorticity infinity norm in its coefficient. This is not
the optimized local-L2 bound (6.7). -/
theorem constructed_time_bound {q M : ℝ} (hq : 2 < q)
    (hM : (eLpNorm w₀ 1 volume).toReal + (eLpNorm w₀ (ENNReal.ofReal q) volume).toReal ≤ M)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    (x : Plane) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖convolve ρ (BoundedEulerFlow.field w₀ R X t) x - convolve ρ (BoundedEulerFlow.field w₀ R X s) x‖ ≤
      timeBound q M R ρ * |t - s| := by
  have hFTC := constructed_integral_eq_sub h1 hTop hsupport hX hP hq hM hρ hc x
  rw [← hFTC.2 s hs t ht]
  have hbound (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ‖timeDerivative ρ (BoundedEulerFlow.field w₀ R X) P r x‖ ≤ timeBound q M R ρ := by
    have h6 := BoundedEulerSupport.memLp_six_field_and_bound h1 hTop hsupport hX hq hM r hr
    have hp3 := BoundedEulerPressureBounds.pressure_bound_at h1 hTop hsupport hX hq hM hP r hr
    apply (norm_timeDerivative_le h6.1 hp3.1 hρ hc x).trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (pow_le_pow_left₀ ENNReal.toReal_nonneg h6.2 2) hp3.2)
      (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hinterval : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ uIoc s t →
      ‖timeDerivative ρ (BoundedEulerFlow.field w₀ R X) P r x‖ ≤ timeBound q M R ρ :=
    Eventually.of_forall fun r hr => hbound r (uIcc_subset_Icc hs ht (uIoc_subset_uIcc hr))
  exact intervalIntegral.norm_integral_le_of_norm_le_const_ae hinterval

end Construction

/-- One actual joint pressure is chosen BEFORE every kernel, point and
time pair; no time/PDE/continuity certificate is an input. -/
theorem exists_pressure_with_mollified_FTC {w₀ : Plane → ℝ}
    (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume) {R : ℝ}
    (hsupport : ∀ a : Plane, a ∉ Metric.closedBall (0 : Plane) R → w₀ a = 0)
    {X : ℕ → ℝ → C(Labels R, Plane)}
    (hX : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (X n)) :
    ∃ P : ℝ → Plane → ℝ, JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P ∧
      ∀ ρ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → HasCompactSupport ρ → ∀ x : Plane,
        Integrable (fun t => timeDerivative ρ (BoundedEulerFlow.field w₀ R X) P t x) timeMeasure ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
            (∫ r in s..t, timeDerivative ρ (BoundedEulerFlow.field w₀ R X) P r x) =
              convolve ρ (BoundedEulerFlow.field w₀ R X t) x - convolve ρ (BoundedEulerFlow.field w₀ R X s) x := by
  obtain ⟨P, hPs, hP2, hPloc, hPt⟩ := JointPressure.exists_joint_pressure_constructed h1 hTop hsupport hX
  have hP : JointPoissonPressure (BoundedEulerFlow.field w₀ R X) P := ⟨hPs, hP2, hPloc, hPt⟩
  exact ⟨P, hP, fun ρ hρ hc x => constructed_integral_eq_sub h1 hTop hsupport hX hP
    (q := 3) (by norm_num) (le_refl _) hρ hc x⟩

end EulerLean.Euler.MollifiedEulerFTC
