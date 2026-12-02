import EulerLean.Euler.CanonicalLogLipschitz
import EulerLean.Euler.OsgoodModulus
import EulerLean.Euler.FlowSupport

/-!
# Uniqueness from actual log-Lipschitz canonical velocities

This module proves an analytic prerequisite of the bounded-vorticity construction
in Lemma 6.2, PDF pp.63–64, arXiv:2610.40553v1. All trajectories are absolutely
continuous on the whole closed interval and obey their actual ODE almost
everywhere in its interior. No trajectory, flow, or Euler existence is asserted.
The uniqueness statements compare trajectories of the same prescribed
vorticity field; they do not assert uniqueness of Euler vorticity solutions.
-/

namespace EulerLean.Euler.Osgood

open MeasureTheory Measure Set Filter
open scoped Topology ENNReal

/-- Scalar FTC on a fixed real-linear projection gives an actual variable-speed
bound for an absolutely continuous planar trajectory. The dominating function
is genuinely integrable before the inequality is used. -/
theorem norm_sub_le_integral_of_ac_ae_hasDerivAt
    {f v : ℝ → Plane} {m : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AbsolutelyContinuousOnInterval f a b)
    (hm : IntervalIntegrable m volume a b) (hm0 : ∀ s ∈ Icc a b, 0 ≤ m s)
    (hv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      HasDerivAt f (v s) s ∧ ‖v s‖ ≤ m s) :
    ‖f b - f a‖ ≤ ∫ s in a..b, m s := by
  let d : Plane := f b - f a
  let g : ℝ → ℝ := fun s ↦ inner ℝ d (f s)
  have hg : AbsolutelyContinuousOnInterval g a b :=
    Flow.absolutelyContinuousOnInterval_continuousLinearMap hf (innerSL ℝ d)
  have hderiv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      deriv g s ≤ ‖d‖ * m s := by
    filter_upwards [hv] with s hs
    have hd : HasDerivAt g (inner ℝ d (v s)) s :=
      (innerSL ℝ d).hasFDerivAt.comp_hasDerivAt s hs.1
    rw [hd.deriv]
    exact (real_inner_le_norm d (v s)).trans
      (mul_le_mul_of_nonneg_left hs.2 (norm_nonneg d))
  have hderiv' : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc a b)),
      deriv g s ≤ ‖d‖ * m s := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hbound : ‖d‖ ^ 2 ≤ ‖d‖ * ∫ s in a..b, m s := by
    have hmono := intervalIntegral.integral_mono_ae_restrict hab hg.intervalIntegrable_deriv
      (hm.const_mul ‖d‖) hderiv'
    rw [hg.integral_deriv_eq_sub, intervalIntegral.integral_const_mul] at hmono
    have hdiff : g b - g a = ‖d‖ ^ 2 := by
      change inner ℝ d (f b) - inner ℝ d (f a) = ‖d‖ ^ 2
      rw [← inner_sub_right]
      exact real_inner_self_eq_norm_sq d
    rwa [hdiff] at hmono
  by_cases hd : ‖d‖ = 0
  · change ‖d‖ ≤ _
    rw [hd]
    exact intervalIntegral.integral_nonneg hab hm0
  · have hdpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hd)
    nlinarith

/-- The actual running supremum, rather than an assumed increasing distance. -/
noncomputable def runningNorm (f : ℝ → Plane) (t : ℝ) : ℝ :=
  sSup ((fun s ↦ ‖f s‖) '' Icc 0 t)

/-- A true bound for the original trajectory bounds its running supremum; the
latter is increasing and still dominates the original pointwise norm. -/
theorem runningNorm_properties {f : ℝ → Plane} {T A : ℝ}
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ A) :
    MonotoneOn (runningNorm f) (Icc 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, 0 ≤ runningNorm f t ∧ runningNorm f t ≤ A) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ runningNorm f t := by
  have hne (t : ℝ) (ht : 0 ≤ t) : ((fun s ↦ ‖f s‖) '' Icc 0 t).Nonempty :=
    ⟨‖f 0‖, 0, ⟨le_rfl, ht⟩, rfl⟩
  have hbdd (t : ℝ) (ht : t ≤ T) : BddAbove ((fun s ↦ ‖f s‖) '' Icc 0 t) := by
    refine ⟨A, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact hbound s ⟨hs.1, hs.2.trans ht⟩
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ runningNorm f t :=
    le_csSup (hbdd t ht.2) (mem_image_of_mem _ ⟨ht.1, le_rfl⟩)
  refine ⟨?_, ?_, hnorm⟩
  · intro s hs t ht hst
    apply csSup_le (hne s hs.1)
    rintro z ⟨a, ha, rfl⟩
    exact le_csSup (hbdd t ht.2) (mem_image_of_mem _ ⟨ha.1, ha.2.trans hst⟩)
  · intro t ht
    refine ⟨(norm_nonneg _).trans (hnorm t ht), csSup_le (hne t ht.1) ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact hbound s ⟨hs.1, hs.2.trans ht.2⟩

/-- Osgood uniqueness for a genuine absolutely continuous planar curve. The
actual a.e. derivative inequality yields the integral inequality by FTC, and
the increasing envelope is constructed from the curve itself. -/
theorem eq_zero_of_ac_ae_norm_deriv_le_osgood
    {f v : ℝ → Plane} {T A C : ℝ} (hT : 0 ≤ T) (hA : 0 < A) (hC : 0 ≤ C)
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hf0 : f 0 = 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ A)
    (hv : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt f (v s) s ∧ ‖v s‖ ≤ C * osgoodModulus A ‖f s‖) :
    ∀ t ∈ Icc (0 : ℝ) T, f t = 0 := by
  let w := runningNorm f
  obtain ⟨hw, hwbound, hnorm⟩ := runningNorm_properties hbound
  have hφw : MonotoneOn (fun s ↦ osgoodModulus A (w s)) (Icc 0 T) := by
    intro s hs t ht hst
    exact monotoneOn_osgoodModulus hA (hwbound s hs) (hwbound t ht) (hw hs ht hst)
  have hint {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable (fun s ↦ osgoodModulus A (w s)) volume 0 t := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hφw.mono (Icc_subset_Icc le_rfl ht.2)
  have hnonneg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) : 0 ≤ osgoodModulus A (w s) :=
    osgoodModulus_nonneg (hwbound s hs).1 (hwbound s hs).2
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖f t‖ ≤ C * ∫ s in (0 : ℝ)..t, osgoodModulus A (w s) := by
    have hft : AbsolutelyContinuousOnInterval f 0 t := hf.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2)
    have hv' : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 t)),
        HasDerivAt f (v s) s ∧ ‖v s‖ ≤ C * osgoodModulus A (w s) := by
      filter_upwards [hv.filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo le_rfl ht.2) le_rfl)), ae_restrict_mem measurableSet_Ioo] with s hs hst
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hst.1.le, hst.2.le.trans ht.2⟩
      refine ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
      exact monotoneOn_osgoodModulus hA ⟨norm_nonneg _, hbound s hsT⟩
        (hwbound s hsT) (hnorm s hsT)
    have hb := norm_sub_le_integral_of_ac_ae_hasDerivAt ht.1 hft ((hint ht).const_mul C)
      (fun s hs ↦ mul_nonneg hC (hnonneg s ⟨hs.1, hs.2.trans ht.2⟩)) hv'
    simpa only [hf0, sub_zero, intervalIntegral.integral_const_mul] using hb
  have henv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      w t ≤ C * ∫ s in (0 : ℝ)..t, osgoodModulus A (w s) := by
    apply csSup_le (show ((fun s ↦ ‖f s‖) '' Icc 0 t).Nonempty from
      ⟨‖f 0‖, 0, ⟨le_rfl, ht.1⟩, rfl⟩)
    rintro z ⟨s, hs, rfl⟩
    apply (hpoint s ⟨hs.1, hs.2.trans ht.2⟩).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 _ (hint ht)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact hnonneg a ⟨ha.1.le, ha.2.trans ht.2⟩
  have hwzero := eq_zero_of_le_integral_osgoodModulus hA hC hw
    (fun t ht ↦ (hwbound t ht).1) (fun t ht ↦ (hwbound t ht).2) henv
  intro t ht
  apply norm_eq_zero.mp
  exact le_antisymm ((hnorm t ht).trans_eq (hwzero t ht)) (norm_nonneg _)

/-- The proved local log-Lipschitz bound and global bounded speed give a
genuine Osgood modulus on every bounded separation range. The coefficient is
independent of that range and of the datum. -/
theorem canonicalVelocity_sub_le_osgood
    {ω : Plane → ℝ} (hω₁ : MemLp ω 1 volume) (hωTop : MemLp ω ⊤ volume)
    {M A : ℝ} (hM : (eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal ≤ M)
    (hA : 1 ≤ A) (x x' : Plane) (hdA : ‖x - x'‖ ≤ A) :
    ‖canonicalVelocity ω x - canonicalVelocity ω x'‖ ≤
      ((28 * Real.pi + 8) * M) * osgoodModulus A ‖x - x'‖ := by
  let d : ℝ := ‖x - x'‖
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans hM
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hφ0 : 0 ≤ osgoodModulus A d := osgoodModulus_nonneg (norm_nonneg _) hdA
  by_cases hd : d = 0
  · have hxx' : x = x' := sub_eq_zero.mp (norm_eq_zero.mp hd)
    simp only [hxx', sub_self, norm_zero, osgoodModulus_zero, mul_zero, le_refl]
  have hd0 : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
  by_cases hdhalf : d ≤ 1 / 2
  · have hlog : osgoodModulus 1 d = d * (1 + |Real.log d|) := by
      rw [osgoodModulus, one_div, Real.log_inv,
        abs_of_nonpos (Real.log_nonpos hd0.le (by linarith))]
    have hbase := norm_canonicalVelocity_sub_le_logLipschitz hω₁ hωTop hd0 hdhalf
    calc
      _ ≤ (20 * Real.pi + 4) *
          ((eLpNorm ω 1 volume).toReal + (eLpNorm ω ⊤ volume).toReal) * osgoodModulus 1 d := by
        simpa only [hlog, d, mul_assoc] using hbase
      _ ≤ (20 * Real.pi + 4) * M * osgoodModulus A d := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM (by positivity))
          (osgoodModulus_le_osgoodModulus (by norm_num) hA hd0.le)
          (osgoodModulus_nonneg hd0.le (by linarith)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos] : 20 * Real.pi + 4 ≤ 28 * Real.pi + 8) hM0) hφ0
  · have hone : (eLpNorm ω 1 volume).toReal ≤ M :=
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hM
    have htop : (eLpNorm ω ⊤ volume).toReal ≤ M :=
      (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hM
    have hspeed (z : Plane) : ‖canonicalVelocity ω z‖ ≤ (2 * Real.pi + 1) * M := by
      apply (norm_canonicalVelocity_le_one_top hω₁ hωTop z).trans
      nlinarith [mul_le_mul_of_nonneg_left htop (by positivity : 0 ≤ 2 * Real.pi)]
    have hU : 0 ≤ (2 * Real.pi + 1) * M := by positivity
    have hlarge : (1 : ℝ) ≤ 2 * d := by linarith
    calc
      _ ≤ ‖canonicalVelocity ω x‖ + ‖canonicalVelocity ω x'‖ := norm_sub_le _ _
      _ ≤ 2 * ((2 * Real.pi + 1) * M) := by linarith [hspeed x, hspeed x']
      _ ≤ (4 * ((2 * Real.pi + 1) * M)) * d := by nlinarith [mul_le_mul_of_nonneg_left hlarge hU]
      _ ≤ ((28 * Real.pi + 8) * M) * d := by
        apply mul_le_mul_of_nonneg_right _ hd0.le
        nlinarith [mul_nonneg Real.pi_pos.le hM0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_osgoodModulus hd0.le hdA) (by positivity)

/-- Absolutely continuous trajectories of the actual bounded-vorticity
canonical field with the same initial point coincide on the whole interval.
Uniform `L¹ + L∞` control is an actual norm bound, not a uniqueness hypothesis. -/
theorem canonical_trajectories_unique
    {ω : ℝ → Plane → ℝ} {a b : ℝ → Plane} {T M : ℝ} (hT : 0 ≤ T)
    (hω₁ : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (hωTop : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) ⊤ volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) T,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
    (ha : AbsolutelyContinuousOnInterval a 0 T) (hb : AbsolutelyContinuousOnInterval b 0 T)
    (hinit : a 0 = b 0)
    (haode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt a (canonicalVelocity (ω t) (a t)) t)
    (hbode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt b (canonicalVelocity (ω t) (b t)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, a t = b t := by
  let f : ℝ → Plane := fun t ↦ a t - b t
  have hf : AbsolutelyContinuousOnInterval f 0 T := ha.sub hb
  have hfcont : ContinuousOn f (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT] using hf.continuousOn
  obtain ⟨A, hAbound⟩ := isCompact_Icc.bddAbove_image hfcont.norm
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ‖f t‖ ≤ max 1 A :=
    (hAbound (mem_image_of_mem _ ht)).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans (hM 0 ⟨le_rfl, hT⟩)
  have hzero := eq_zero_of_ac_ae_norm_deriv_le_osgood hT
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 A))
    (show 0 ≤ (28 * Real.pi + 8) * M by positivity) hf
    (show f 0 = 0 by exact sub_eq_zero.mpr hinit) hbound
    (v := fun t ↦ canonicalVelocity (ω t) (a t) - canonicalVelocity (ω t) (b t))
  have hode : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt f (canonicalVelocity (ω t) (a t) - canonicalVelocity (ω t) (b t)) t ∧
        ‖canonicalVelocity (ω t) (a t) - canonicalVelocity (ω t) (b t)‖ ≤
          ((28 * Real.pi + 8) * M) * osgoodModulus (max 1 A) ‖f t‖ := by
    filter_upwards [haode, hbode, ae_restrict_mem measurableSet_Ioo] with t hat hbt ht
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    exact ⟨hat.sub hbt, canonicalVelocity_sub_le_osgood (hω₁ t htT) (hωTop t htT)
      (hM t htT) (le_max_left _ _) (a t) (b t) (hbound t htT)⟩
  intro t ht
  exact sub_eq_zero.mp (hzero hode t ht)

/-- The preceding uniqueness theorem applies on a common conull set of labels
of two actual regular Lagrangian flows of the same canonical field. No flow
existence or pointwise inverse identity is added. -/
theorem canonical_regularLagrangianFlows_eq_ae
    {ω : ℝ → Plane → ℝ} {X Y X' Y' : ℝ → Plane → Plane} {M : ℝ}
    (hω₁ : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) 1 volume)
    (hωTop : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω t) ⊤ volume)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1,
      (eLpNorm (ω t) 1 volume).toReal + (eLpNorm (ω t) ⊤ volume).toReal ≤ M)
    (hX : Flow.IsInvertibleRegularLagrangianFlow (fun t ↦ canonicalVelocity (ω t)) X Y)
    (hX' : Flow.IsInvertibleRegularLagrangianFlow (fun t ↦ canonicalVelocity (ω t)) X' Y') :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1, X t x = X' t x := by
  filter_upwards [hX.trajectories, hX'.trajectories] with x hx hx'
  exact canonical_trajectories_unique (by norm_num) hω₁ hωTop hM hx.1 hx'.1
    (hx.2.1.trans hx'.2.1.symm) hx.2.2 hx'.2.2

/-- Exact transport and genuine measure preservation derive the required
uniform norms from one actual `L¹ ∩ L∞` initial datum. The second flow is of the
same prescribed canonical field and need not be assumed to transport it. -/
theorem canonical_regularLagrangianFlows_eq_ae_of_exactTransport
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} {X Y X' Y' : ℝ → Plane → Plane}
    (hX : Flow.IsInvertibleRegularLagrangianFlow (fun t ↦ canonicalVelocity (ω t)) X Y)
    (hX' : Flow.IsInvertibleRegularLagrangianFlow (fun t ↦ canonicalVelocity (ω t)) X' Y')
    (htransport : Flow.ExactTransport ω ω₀ X)
    (hω₀₁ : MemLp ω₀ 1 volume) (hω₀Top : MemLp ω₀ ⊤ volume) :
    ∀ᵐ x ∂(volume : Measure Plane), ∀ t ∈ Icc (0 : ℝ) 1, X t x = X' t x := by
  have h₁ := Invariants.memLp_and_eLpNorm_at_every_time hX htransport hω₀₁
  have hTop := Invariants.memLp_and_eLpNorm_at_every_time hX htransport hω₀Top
  apply canonical_regularLagrangianFlows_eq_ae
    (fun t ht ↦ (h₁ t ht).1) (fun t ht ↦ (hTop t ht).1)
    (M := (eLpNorm ω₀ 1 volume).toReal + (eLpNorm ω₀ ⊤ volume).toReal) _ hX hX'
  intro t ht
  rw [(h₁ t ht).2, (hTop t ht).2]

end EulerLean.Euler.Osgood
