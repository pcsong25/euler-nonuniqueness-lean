import EulerLean.Euler.CanonicalSpatialRescaling
import EulerLean.Euler.IntervalFlow
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Actual space/time conjugation of an original interval flow

Source: (3.11), PDF page23. The positive time slope is d²/Gamma;
the maps are d⁻¹ X((d²/Gamma)s,d y), and the velocity factor is d/Gamma.
Dilation itself does NOT preserve planar Lebesgue measure. Its actual
inverse-square Haar factor cancels the inverse dilation's factor in the
conjugated map. The same common conull trajectory set, true AC and actual
ODE jets are then transferred with their complete time factor.

The density divisor in the transport theorem is independent of the time
circulation: divisor Gamma gives normalized total vorticity, divisor 1
gives the source probability-component density d² mu. No restart or Euler
momentum rescaling is asserted by these transport and canonical identities.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalSpatialFlowScaling

open Set Filter MeasureTheory
open scoped ENNReal Topology

def slope (d Γ : ℝ) : ℝ := d ^ 2 / Γ

def conjugate (d : ℝ) (F : Plane → Plane) (x : Plane) : Plane := d⁻¹ • F (d • x)

def flowMap (d Γ : ℝ) (X : ℝ → Plane → Plane) (s : ℝ) : Plane → Plane :=
  conjugate d (X (slope d Γ * s))

def velocity (d Γ : ℝ) (u : ℝ → Plane → Plane) (s : ℝ) (x : Plane) : Plane :=
  (d / Γ) • u (slope d Γ * s) (d • x)

def vorticity (d Γ : ℝ) (ω : ℝ → Plane → ℝ) (s : ℝ) : Plane → ℝ :=
  CanonicalSpatialRescaling.density d Γ (ω (slope d Γ * s))

theorem slope_pos {d Γ : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) : 0 < slope d Γ := by
  unfold slope
  positivity

/-- Both nontrivial dilation Jacobians cancel in the actual measure map. -/
theorem measurePreserving_conjugate {d : ℝ} (hd : 0 < d) {F : Plane → Plane}
    (hF : MeasurePreserving F (volume : Measure Plane) volume) :
    MeasurePreserving (conjugate d F) volume volume := by
  have hD : Measurable (fun x : Plane => d • x) := measurable_const_smul d
  have hI : Measurable (fun x : Plane => d⁻¹ • x) := measurable_const_smul d⁻¹
  refine ⟨hI.comp (hF.measurable.comp hD), ?_⟩
  have hfactor : ENNReal.ofReal |(d ^ 2)⁻¹| * ENNReal.ofReal |((d⁻¹) ^ 2)⁻¹| = 1 := by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul]
    have hr : (d ^ 2)⁻¹ * ((d⁻¹) ^ 2)⁻¹ = 1 := by field_simp
    rw [hr, abs_one, ENNReal.ofReal_one]
  calc
    Measure.map (conjugate d F) volume =
        Measure.map (fun x : Plane => d⁻¹ • x)
          (Measure.map F (Measure.map (fun x : Plane => d • x) volume)) := by
      rw [Measure.map_map hF.measurable hD, Measure.map_map hI (hF.measurable.comp hD)]
      rfl
    _ = volume := by
      rw [Measure.map_addHaar_smul volume hd.ne', Measure.map_smul, hF.map_eq,
        Measure.map_smul, Measure.map_addHaar_smul volume (inv_ne_zero hd.ne'), smul_smul,
        Complex.finrank_real_complex, hfactor, one_smul]

/-- Actual AE inverse identities pull back through the nonsingular
label dilation; no measure-preservation assertion about dilation is used. -/
theorem inverse_conjugate {d : ℝ} (hd : 0 < d) {X Y : Plane → Plane}
    (h : Flow.IsAEMeasurePreservingInverse X Y) :
    Flow.IsAEMeasurePreservingInverse (conjugate d X) (conjugate d Y) := by
  refine ⟨measurePreserving_conjugate hd h.measurePreserving,
    (measurable_const_smul d⁻¹).comp (h.measurable_inverse.comp (measurable_const_smul d)), ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae h.left_inverse_ae]
      with x hx
    simpa only [conjugate, smul_smul, mul_inv_cancel₀ hd.ne', inv_mul_cancel₀ hd.ne', one_smul] using
      congrArg (fun y : Plane => d⁻¹ • y) hx
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae h.right_inverse_ae]
      with x hx
    simpa only [conjugate, smul_smul, mul_inv_cancel₀ hd.ne', inv_mul_cancel₀ hd.ne', one_smul] using
      congrArg (fun y : Plane => d⁻¹ • y) hx

/-- The actual positive time change takes the entire new closed interval
into the original one, with no change of the physical velocity yet. -/
def timeMap {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    (s : Icc (0 : ℝ) (T / slope d Γ)) : Icc (0 : ℝ) T :=
  ⟨slope d Γ * s, mul_nonneg (slope_pos hd hΓ).le s.property.1,
    by simpa only [mul_comm] using (le_div_iff₀ (slope_pos hd hΓ)).mp s.property.2⟩

theorem continuous_timeMap {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) :
    Continuous (timeMap (T := T) hd hΓ) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

/-- The genuine nonsingular time change on restricted CLOSED intervals,
including a zero-length interval, for product-measure density transfer. -/
theorem quasiMeasurePreserving_time {a T : ℝ} (ha : 0 < a) :
    Measure.QuasiMeasurePreserving (fun s : ℝ => a * s)
      ((volume : Measure ℝ).restrict (Icc 0 (T / a)))
      ((volume : Measure ℝ).restrict (Icc 0 T)) := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').restrict
    (s := Icc (0 : ℝ) (T / a)) (t := Icc (0 : ℝ) T) (fun s hs => ?_)
  · simpa only [smul_eq_mul] using h
  · exact ⟨mul_nonneg ha.le hs.1, by simpa only [smul_eq_mul, mul_comm] using (le_div_iff₀ ha).mp hs.2⟩

/-- Actual ORIGINAL joint density AE measurability transfers through the
nonsingular time-space product before any later density integration. -/
theorem aestronglyMeasurable_density {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {μ : ℝ → Plane → ℝ}
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) (Λ : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × Plane =>
      CanonicalSpatialRescaling.density d Λ (μ (slope d Γ * p.1)) p.2)
      (((volume : Measure ℝ).restrict (Icc 0 (T / slope d Γ))).prod (volume : Measure Plane)) := by
  have hp := MeasureTheory.QuasiMeasurePreserving.prodMap (quasiMeasurePreserving_time (T := T) (slope_pos hd hΓ))
    (Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne')
  exact (hμ.comp_quasiMeasurePreserving hp).const_mul (d ^ 2 / Λ)

/-- Actual null exceptional time sets pull back through the nonzero
slope on the correct original and normalized open intervals. -/
theorem ae_time {a T : ℝ} (ha : 0 < a) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)), P t) :
    ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 (T / a))), P (a * s) := by
  have hg := (ae_restrict_iff' measurableSet_Ioo).mp hP
  have hp := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) ha.ne').ae hg
  filter_upwards [hp.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem measurableSet_Ioo] with s hs hsm
  apply hs
  exact ⟨mul_pos ha hsm.1, by simpa only [smul_eq_mul, mul_comm] using (lt_div_iff₀ ha).mp hsm.2⟩

/-- The SAME actual interval RLF is conjugated in space and time.
The slope times inverse length is exactly d/Gamma in every ODE jet. -/
theorem regularLagrangianFlow {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (_hT : 0 ≤ T)
    {u X Y : ℝ → Plane → Plane} (h : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y) :
    Flow.IsInvertibleRegularLagrangianFlowOn (T / slope d Γ)
      (velocity d Γ u) (flowMap d Γ X) (flowMap d Γ Y) := by
  have ha := slope_pos hd hΓ
  have hcoef : d⁻¹ * slope d Γ = d / Γ := by
    unfold slope
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable (fun p : Icc (0 : ℝ) (T / slope d Γ) × Plane =>
        (timeMap hd hΓ p.1, d • p.2)) :=
      ((continuous_timeMap hd hΓ).measurable.comp measurable_fst).prodMk
        ((measurable_const_smul d).comp measurable_snd)
    exact (measurable_const_smul d⁻¹).comp (h.measurable.comp hm)
  · intro s hs
    exact inverse_conjugate hd (h.inverse_at (slope d Γ * s) (timeMap hd hΓ ⟨s, hs⟩).property)
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae h.trajectories]
      with x hx
    have hAC : AbsolutelyContinuousOnInterval (fun s => X (slope d Γ * s) (d • x)) 0 (T / slope d Γ) := by
      apply ACTimeScaling.precomp_positive_mul (f := fun t => X t (d • x)) ha
      simpa only [mul_zero, mul_div_cancel₀ T ha.ne'] using hx.1
    refine ⟨hAC.const_smul d⁻¹, ?_, ?_⟩
    · simp only [flowMap, conjugate, mul_zero, hx.2.1, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    · filter_upwards [ae_time ha hx.2.2] with s hs
      have hdScaled := (hs.scomp s ((hasDerivAt_id s).const_mul (slope d Γ))).const_smul d⁻¹
      convert! hdScaled using 1
      simp only [flowMap, conjugate, velocity, mul_one, smul_smul,
        mul_inv_cancel₀ hd.ne', one_smul, hcoef]

/-- The density circulation divisor is independent of the time slope.
Lambda=Gamma is total vorticity; Lambda=1 is a probability component. -/
theorem exactTransport_density {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} {X : ℝ → Plane → Plane}
    (h : Flow.ExactTransportOn T μ μ₀ X) (Λ : ℝ) :
    Flow.ExactTransportOn (T / slope d Γ)
      (fun s => CanonicalSpatialRescaling.density d Λ (μ (slope d Γ * s)))
      (CanonicalSpatialRescaling.density d Λ μ₀) (flowMap d Γ X) := by
  intro s hs
  have hp := h (slope d Γ * s) (timeMap hd hΓ ⟨s, hs⟩).property
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Plane) hd.ne').ae hp] with x hx
  simp only [CanonicalSpatialRescaling.density, flowMap, conjugate, smul_smul,
    mul_inv_cancel₀ hd.ne', one_smul, hx]

/-- Probability components have divisor ONE, with the SAME source time
slope and conjugated flow. Their original unit mass is not divided by Gamma. -/
theorem exactTransport_component {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} {X : ℝ → Plane → Plane}
    (h : Flow.ExactTransportOn T μ μ₀ X) :
    Flow.ExactTransportOn (T / slope d Γ)
      (fun s => CanonicalSpatialRescaling.density d 1 (μ (slope d Γ * s)))
      (CanonicalSpatialRescaling.density d 1 μ₀) (flowMap d Γ X) :=
  exactTransport_density hd hΓ h 1

/-- Total vorticity and its actual initial density have the SAME scaled
transport, with the source d²/Gamma normalization. -/
theorem exactTransport_vorticity {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} {X : ℝ → Plane → Plane}
    (h : Flow.ExactTransportOn T ω ω₀ X) :
    Flow.ExactTransportOn (T / slope d Γ) (vorticity d Γ ω)
      (CanonicalSpatialRescaling.density d Γ ω₀) (flowMap d Γ X) :=
  exactTransport_density hd hΓ h Γ

/-- The genuine all-point convolution identity includes the original
and transformed singular integrability before the velocity is identified. -/
theorem canonicalVelocity_vorticity {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ)
    {ω : ℝ → Plane → ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (T / slope d Γ)) (x : Plane) :
    Integrable (fun y : Plane => vorticity d Γ ω s y • kernel (x - y)) volume ∧
      canonicalVelocity (vorticity d Γ ω s) x =
        velocity d Γ (fun t => canonicalVelocity (ω t)) s x :=
  CanonicalSpatialRescaling.canonicalVelocity_density hd Γ
    (h1 _ (timeMap hd hΓ ⟨s, hs⟩).property) (h3 _ (timeMap hd hΓ ⟨s, hs⟩).property) x

/-- A genuine canonical original flow is therefore a genuine canonical
normalized flow, not merely a flow for a postulated rescaled velocity. -/
theorem regularLagrangianFlow_canonical {d Γ T : ℝ} (hd : 0 < d) (hΓ : 0 < Γ) (hT : 0 ≤ T)
    {ω : ℝ → Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (h : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (ω t)) X Y)
    (h1 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 1 volume)
    (h3 : ∀ t ∈ Icc (0 : ℝ) T, MemLp (ω t) 3 volume) :
    Flow.IsInvertibleRegularLagrangianFlowOn (T / slope d Γ)
      (fun s => canonicalVelocity (vorticity d Γ ω s)) (flowMap d Γ X) (flowMap d Γ Y) := by
  have hr := regularLagrangianFlow hd hΓ hT h
  refine ⟨hr.measurable, hr.inverse_at, ?_⟩
  filter_upwards [hr.trajectories] with x hx
  refine ⟨hx.1, hx.2.1, ?_⟩
  filter_upwards [hx.2.2, ae_restrict_mem measurableSet_Ioo] with s hs hsm
  rw [(canonicalVelocity_vorticity hd hΓ h1 h3 (Ioo_subset_Icc_self hsm) _).2]
  exact hs

end EulerLean.Euler.CanonicalSpatialFlowScaling
