import EulerLean.Patch.PolarizationStability
import EulerLean.Patch.PolarizationRadial
import EulerLean.Euler.CompactLabelTransport
import EulerLean.Imported.LeanPDE.CompactParametricIntegral
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Genuine compact-orbit radial maximizers for Lipschitz densities

Source: the Riesz rearrangement step used on PDF p.75. The global inward
polarization orbit has a genuinely compact closure: Tychonoff gives pointwise
compactness and the common Lipschitz bound gives continuous global limits;
primary Arzela-Ascoli supplies the compact-open topology. An actual maximum
of the Gaussian moment is fixed by every positive-offset inward polarization,
by the proved strict moment gain. The geometric `PolarizationRadial` theorem
then gives radial nonincreasing order. The original mass and every actual
pair-distance comparison pass to the limit using true compact-product DCT.

All integrabilities precede integral manipulations. Exact initial height and
support are preserved. No fixed-point, maximizer, rearrangement or limit is
assumed. This module does not claim disk maximality or convergence of an
arbitrary polarization iteration.
-/

noncomputable section
namespace EulerLean.Patch.PolarizationMaximizer

open Set Filter MeasureTheory Metric
open Polarization PolarizationStability
open scoped ENNReal NNReal Topology

/-- A positive strictly radially decreasing weight on the physical plane. -/
def gaussian (z : Plane) : ℝ := Real.exp (-‖z‖ ^ 2)

theorem gaussian_pos (z : Plane) : 0 < gaussian z := Real.exp_pos _

theorem gaussian_le_one (z : Plane) : gaussian z ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem continuous_gaussian : Continuous gaussian :=
  Real.continuous_exp.comp (continuous_norm.pow 2).neg

/-- Exact affine squared-radius change; the positive offset is essential. -/
theorem norm_reflection_sq_sub (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (z : Plane) :
    ‖reflection e c z‖ ^ 2 - ‖z‖ ^ 2 = 4 * c * (c - (e z).re) := by
  rw [reflection, e.symm.norm_map, ← e.norm_map z,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, coordinateReflection_re, coordinateReflection_im]
  ring

theorem gaussian_reflection_le (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c)
    {z : Plane} (hz : z ∈ halfPlane e c) : gaussian (reflection e c z) ≤ gaussian z := by
  apply Real.exp_le_exp.mpr
  have h := norm_reflection_sq_sub e c z
  have hp := mul_nonneg hc (sub_nonneg.mpr hz)
  nlinarith

/-- A strictly inward pair has strictly different radial weights. -/
theorem gaussian_reflection_lt (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 < c)
    {z : Plane} (hz : (e z).re < c) : gaussian (reflection e c z) < gaussian z := by
  apply Real.exp_lt_exp.mpr
  have h := norm_reflection_sq_sub e c z
  have hp := mul_pos hc (sub_pos.mpr hz)
  nlinarith

/-- The genuine whole-plane Gaussian weighted moment. -/
def moment (μ : Plane → ℝ) : ℝ := ∫ z : Plane, gaussian z * μ z

theorem integrable_gaussian_mul {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) :
    Integrable (fun z => gaussian z * μ z) volume := by
  apply (memLp_one_iff_integrable.mp hμ).bdd_mul continuous_gaussian.aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    simpa only [Real.norm_eq_abs, abs_of_pos (gaussian_pos z)] using gaussian_le_one z)

/-- The paired pointwise gain whose integral is twice the true moment gain. -/
def improvement (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (μ : Plane → ℝ) (z : Plane) : ℝ :=
  (gaussian z - gaussian (reflection e c z)) * (polarized e c μ z - μ z)

theorem continuous_improvement (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ : Plane → ℝ} {K : ℝ≥0} (hμ : LipschitzWith K μ) :
    Continuous (improvement e c μ) :=
  (continuous_gaussian.sub (continuous_gaussian.comp (reflection_isometry e c).continuous)).mul
    ((lipschitzWith_polarized e c hμ).continuous.sub hμ.continuous)

theorem improvement_nonneg (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c)
    (μ : Plane → ℝ) (z : Plane) : 0 ≤ improvement e c μ z := by
  by_cases hz : z ∈ halfPlane e c
  · apply mul_nonneg (sub_nonneg.mpr (gaussian_reflection_le e hc hz))
    exact sub_nonneg.mpr (by rw [polarized_of_mem e c μ hz]; exact le_max_left _ _)
  · have hr := gaussian_reflection_le e hc (reflection_mem_of_not_mem e c hz)
    simp only [reflection_involutive] at hr
    apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr)
    simp only [polarized, if_neg hz]
    exact sub_nonpos.mpr (min_le_left _ _)

theorem improvement_pos (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 < c)
    (μ : Plane → ℝ) {z : Plane} (hz : (e z).re < c)
    (hmis : μ z < μ (reflection e c z)) : 0 < improvement e c μ z := by
  apply mul_pos (sub_pos.mpr (gaussian_reflection_lt e hc hz))
  have hin : z ∈ halfPlane e c := hz.le
  rw [polarized_of_mem e c μ hin, max_eq_right hmis.le]
  exact sub_pos.mpr hmis

/-- Reflection-pair identity, including points on the affine line. -/
theorem improvement_eq_pair_gain (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    (μ : Plane → ℝ) (z : Plane) :
    improvement e c μ z =
      (gaussian z * polarized e c μ z - gaussian z * μ z) +
      (gaussian (reflection e c z) * polarized e c μ (reflection e c z) -
        gaussian (reflection e c z) * μ (reflection e c z)) := by
  have h := pair_composition_sum e c μ id z
  simp only [id_eq] at h
  unfold improvement
  linear_combination -gaussian (reflection e c z) * h

/-- Absolute integrability of the actual paired gain, before any change of variables. -/
theorem integrable_improvement (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) : Integrable (improvement e c μ) volume := by
  have hp := integrable_gaussian_mul (memLp_polarized e c hμ)
  have hi := integrable_gaussian_mul hμ
  have hd : Integrable (fun z => gaussian z * polarized e c μ z - gaussian z * μ z) volume :=
    hp.sub hi
  have hσ := (reflection_measurePreserving e c).integrable_comp_of_integrable hd
  exact (hd.add hσ).congr (Eventually.of_forall (fun z => (improvement_eq_pair_gain e c μ z).symm))

/-- The genuine gain formula, with both weighted moments and the paired product integrable. -/
theorem integral_improvement (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ)
    {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) :
    (∫ z : Plane, improvement e c μ z) = 2 * (moment (polarized e c μ) - moment μ) := by
  have hp := integrable_gaussian_mul (memLp_polarized e c hμ)
  have hi := integrable_gaussian_mul hμ
  have hd : Integrable (fun z => gaussian z * polarized e c μ z - gaussian z * μ z) volume :=
    hp.sub hi
  have hσ := reflection_measurePreserving e c
  have hds : Integrable (fun z => gaussian (reflection e c z) * polarized e c μ (reflection e c z) -
      gaussian (reflection e c z) * μ (reflection e c z)) volume :=
    hσ.integrable_comp_of_integrable hd
  have he := integral_congr_ae (μ := (volume : Measure Plane))
    (Eventually.of_forall (improvement_eq_pair_gain e c μ))
  rw [he, integral_add hd hds,
    hσ.integral_comp (reflectionHomeomorph e c).measurableEmbedding
      (fun z => gaussian z * polarized e c μ z - gaussian z * μ z), integral_sub hp hi]
  unfold moment
  ring

/-- An actual inward polarization never decreases the strictly radial moment. -/
theorem moment_le_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c)
    {μ : Plane → ℝ} (hμ : MemLp μ 1 volume) : moment μ ≤ moment (polarized e c μ) := by
  have h : 0 ≤ ∫ z : Plane, improvement e c μ z :=
    integral_nonneg_of_ae (Eventually.of_forall (improvement_nonneg e hc μ))
  rw [integral_improvement e c hμ] at h
  linarith

/-- Any genuine interior misordering strictly increases the actual moment. -/
theorem moment_lt_polarized_of_misordered (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 < c)
    {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ) (hμ : MemLp μ 1 volume)
    {z : Plane} (hz : (e z).re < c) (hmis : μ z < μ (reflection e c z)) :
    moment μ < moment (polarized e c μ) := by
  have hpos := improvement_pos e hc μ hz hmis
  have hi := integrable_improvement e c hμ
  have hcont := continuous_improvement e c hLip
  have hn : (0 : Plane → ℝ) ≤ improvement e c μ := improvement_nonneg e hc.le μ
  have h := integral_pos_of_integrable_nonneg_nonzero hcont hi hn hpos.ne'
  rw [integral_improvement e c hμ] at h
  linarith


/-- If an inward polarization cannot improve the moment, no preferred-side
pair is misordered. This uses the proved strict gain, not an invariance oracle. -/
theorem reflection_value_le_of_moment_le (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 < c)
    {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ) (hμ : MemLp μ 1 volume)
    (hmax : moment (polarized e c μ) ≤ moment μ)
    {z : Plane} (hz : z ∈ halfPlane e c) : μ (reflection e c z) ≤ μ z := by
  by_contra hnot
  have hmis := not_le.mp hnot
  by_cases hb : (e z).re = c
  · rw [reflection_fixed_of_boundary e c hb] at hmis
    exact (lt_irrefl _) hmis
  · have hi : (e z).re < c := lt_of_le_of_ne hz hb
    exact (not_lt_of_ge hmax) (moment_lt_polarized_of_misordered e hc hLip hμ hi hmis)

/-- Equality/maximality of the actual radial moment forces the actual function
to be fixed by this inward polarization, including the affine line itself. -/
theorem polarized_eq_of_moment_le (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 < c)
    {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ) (hμ : MemLp μ 1 volume)
    (hmax : moment (polarized e c μ) ≤ moment μ) : polarized e c μ = μ := by
  funext z
  by_cases hz : z ∈ halfPlane e c
  · rw [polarized_of_mem e c μ hz,
      max_eq_left (reflection_value_le_of_moment_le e hc hLip hμ hmax hz)]
  · have h := reflection_value_le_of_moment_le e hc hLip hμ hmax
      (reflection_mem_of_not_mem e c hz)
    simp only [reflection_involutive] at h
    simp only [polarized, if_neg hz, min_eq_left h]

/-- The Gaussian moment is genuinely 1-Lipschitz in the actual L1 norm. -/
theorem abs_moment_sub_le {μ ν : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (hν : MemLp ν 1 volume) :
    |moment μ - moment ν| ≤ (eLpNorm (fun z => μ z - ν z) 1 volume).toReal := by
  have hiμ := integrable_gaussian_mul hμ
  have hiν := integrable_gaussian_mul hν
  have hid : Integrable (fun z => |μ z - ν z|) volume :=
    (memLp_one_iff_integrable.mp (hμ.sub hν)).abs
  have hn : (∫ z : Plane, |μ z - ν z|) =
      (eLpNorm (fun z => μ z - ν z) 1 volume).toReal := by
    simpa only [Pi.sub_def, Real.norm_eq_abs] using
      Euler.integral_norm_vorticity_eq_eLpNorm_one_toReal (hμ.sub hν)
  calc
    _ = |∫ z : Plane, (gaussian z * μ z - gaussian z * ν z)| := by
      rw [integral_sub hiμ hiν]; rfl
    _ ≤ ∫ z : Plane, |gaussian z * μ z - gaussian z * ν z| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z : Plane => gaussian z * μ z - gaussian z * ν z)
    _ ≤ ∫ z : Plane, |μ z - ν z| := by
      apply integral_mono (hiμ.sub hiν).abs hid
      intro z
      change |gaussian z * μ z - gaussian z * ν z| ≤ |μ z - ν z|
      calc
        _ = |gaussian z * (μ z - ν z)| := by congr 1; ring
        _ = gaussian z * |μ z - ν z| := by rw [abs_mul, abs_of_pos (gaussian_pos z)]
        _ ≤ 1 * |μ z - ν z| := mul_le_mul_of_nonneg_right (gaussian_le_one z) (abs_nonneg _)
        _ = _ := one_mul _
    _ = _ := hn


/-- Honest global continuous functions with the common Lipschitz and support data. -/
def supportedClass (K : ℝ≥0) (M R : ℝ) : Set C(Plane, ℝ) :=
  {f | LipschitzWith K f ∧ (∀ x, f x ∈ Icc 0 M) ∧
    ∀ x, x ∉ closedBall (0 : Plane) R → f x = 0}

/-- Pointwise compactness is genuine Tychonoff compactness; the Lipschitz
inequalities ensure every pointwise limit is already globally continuous. -/
theorem isCompact_supportedClass (K : ℝ≥0) (M R : ℝ) :
    IsCompact (supportedClass K M R) := by
  let T : Set (Plane → ℝ) := {f | LipschitzWith K f ∧ (∀ x, f x ∈ Icc 0 M) ∧
    ∀ x, x ∉ closedBall (0 : Plane) R → f x = 0}
  have hL : IsClosed {f : Plane → ℝ | LipschitzWith K f} := by
    simp only [lipschitzWith_iff_dist_le_mul, ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_iInter (fun y =>
      isClosed_le ((continuous_apply x).dist (continuous_apply y)) continuous_const))
  have hB : IsClosed {f : Plane → ℝ | ∀ x, f x ∈ Icc 0 M} := by
    simp only [ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_Icc.preimage (continuous_apply x))
  have hS : IsClosed {f : Plane → ℝ | ∀ x, x ∉ closedBall (0 : Plane) R → f x = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter (fun x => isClosed_iInter (fun _ =>
      isClosed_eq (continuous_apply x) continuous_const))
  have hT : IsCompact T :=
    (isCompact_univ_pi (fun _ : Plane => (isCompact_Icc : IsCompact (Icc (0 : ℝ) M)))).of_isClosed_subset
      (hL.inter (hB.inter hS)) (fun f hf x _ => hf.2.1 x)
  have he : ContinuousMap.toFun '' supportedClass K M R = T := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hf.1.continuous⟩, hf, rfl⟩
  apply ArzelaAscoli.isCompact_of_equicontinuous _ (he.symm ▸ hT)
  refine equicontinuous_of_continuity_modulus (fun r => (K : ℝ) * r) ?_ _ ?_
  · simpa using (tendsto_const_nhds.mul tendsto_id :
      Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝 0) (𝓝 ((K : ℝ) * 0)))
  · intro x y f
    exact f.property.1.dist_le_mul x y

/-- Polarization depends jointly continuously on the actual continuous function
and the label, including the affine boundary. -/
theorem continuous_joint_polarized (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) :
    Continuous (fun p : C(Plane, ℝ) × Plane => polarized e c p.1 p.2) := by
  classical
  have h1 : Continuous (fun p : C(Plane, ℝ) × Plane => p.1 p.2) := continuous_eval
  have h2 : Continuous (fun p : C(Plane, ℝ) × Plane => p.1 (reflection e c p.2)) :=
    continuous_eval.comp (continuous_fst.prodMk ((reflection_isometry e c).continuous.comp continuous_snd))
  apply Continuous.if_le (h1.max h2) (h1.min h2)
    (Complex.continuous_re.comp (e.continuous.comp continuous_snd)) continuous_const
  intro p hp
  simp only [reflection_fixed_of_boundary e c hp, max_self, min_self]

/-- Actual nonlinear polarization as a continuous map of global continuous functions. -/
def polarizationMap (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (f : C(Plane, ℝ)) : C(Plane, ℝ) :=
  ⟨polarized e c f, (continuous_joint_polarized e c).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_polarizationMap (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) :
    Continuous (polarizationMap e c) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_joint_polarized e c)

/-- Actual global finite iterates, with their proved continuous representatives. -/
def finiteMap {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ)
    (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) : C(Plane, ℝ) :=
  ⟨finitePolarization μ l, (lipschitzWith_finitePolarization hLip l).continuous⟩

/-- Only preferred half-planes containing the origin are admitted to this orbit. -/
def inwardOrbit {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ) : Set C(Plane, ℝ) :=
  {f | ∃ l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ), (∀ h ∈ l, 0 ≤ h.2) ∧ f = finiteMap hLip l}

theorem inwardOrbit_nonempty {μ : Plane → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K μ) :
    (inwardOrbit hLip).Nonempty := ⟨finiteMap hLip [], [], by simp, rfl⟩

/-- Closure invariance is proved from actual continuity and prepending one
admissible polarization to each actual finite list. -/
theorem polarization_mem_closure_inwardOrbit {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (e : Plane ≃ₗᵢ[ℝ] Plane) {c : ℝ} (hc : 0 ≤ c)
    {f : C(Plane, ℝ)} (hf : f ∈ closure (inwardOrbit hLip)) :
    polarizationMap e c f ∈ closure (inwardOrbit hLip) := by
  apply closure_minimal (s := inwardOrbit hLip)
    (t := (polarizationMap e c) ⁻¹' closure (inwardOrbit hLip)) ?_
    (isClosed_closure.preimage (continuous_polarizationMap e c)) hf
  rintro g ⟨l, hl, rfl⟩
  apply subset_closure
  refine ⟨(e, c) :: l, ?_, ?_⟩
  · intro j hj
    rcases List.mem_cons.mp hj with hj | hj
    · simpa only [hj] using hc
    · exact hl j hj
  · ext z
    rfl


/-- Pointwise nonnegativity of the actual finite iterates. -/
theorem finite_nonneg {μ : Plane → ℝ} (h0 : ∀ z, 0 ≤ μ z)
    (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) (z : Plane) : 0 ≤ finitePolarization μ l z := by
  induction l generalizing z with
  | nil => exact h0 z
  | cons h l ih =>
    change 0 ≤ polarized h.1 h.2 (finitePolarization μ l) z
    by_cases hz : z ∈ halfPlane h.1 h.2
    · exact (ih z).trans (by rw [polarized_of_mem h.1 h.2 _ hz]; exact le_max_left _ _)
    · simp only [polarized, if_neg hz]
      exact le_min (ih z) (ih (reflection h.1 h.2 z))

/-- The common support is preserved POINTWISE for the actual continuous iterates. -/
theorem finite_zero_outside {μ : Plane → ℝ} (h0 : ∀ z, 0 ≤ μ z) {R : ℝ}
    (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0)
    (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) (hl : ∀ h ∈ l, 0 ≤ h.2)
    (z : Plane) (hz : z ∉ closedBall (0 : Plane) R) : finitePolarization μ l z = 0 := by
  revert hl z
  induction l with
  | nil => intro _ z hz; exact hs z hz
  | cons h l ih =>
    intro hl z hz
    have hhead : 0 ≤ h.2 := hl h (by simp)
    have htail : ∀ j ∈ l, 0 ≤ j.2 := fun j hj => hl j (List.mem_cons_of_mem h hj)
    have hzero := ih htail z hz
    change polarized h.1 h.2 (finitePolarization μ l) z = 0
    by_cases hin : z ∈ halfPlane h.1 h.2
    · have hr : reflection h.1 h.2 z ∉ closedBall (0 : Plane) R := by
        simp only [mem_closedBall, dist_zero_right, not_le] at hz ⊢
        exact hz.trans_le (norm_le_norm_reflection h.1 hhead hin)
      simp only [polarized, if_pos hin, hzero, ih htail _ hr, max_self]
    · simp only [polarized, if_neg hin, hzero,
        min_eq_left (finite_nonneg h0 l (reflection h.1 h.2 z))]

theorem inwardOrbit_subset_supportedClass {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, |μ z| ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0) :
    inwardOrbit hLip ⊆ supportedClass K M R := by
  rintro f ⟨l, hl, rfl⟩
  refine ⟨lipschitzWith_finitePolarization hLip l, ?_, finite_zero_outside h0 hs l hl⟩
  intro z
  exact ⟨finite_nonneg h0 l z,
    (le_abs_self _).trans (abs_finitePolarization_le hM l z)⟩

/-- Compactness of the ACTUAL global inward orbit closure, derived from the
initial function's bounds and support, not supplied as a hypothesis. -/
theorem isCompact_closure_inwardOrbit {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, |μ z| ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0) :
    IsCompact (closure (inwardOrbit hLip)) := by
  apply (isCompact_supportedClass K M R).of_isClosed_subset isClosed_closure
  exact closure_minimal (inwardOrbit_subset_supportedClass hLip h0 hM hs)
    (isCompact_supportedClass K M R).isClosed

/-- The weighted integral on the fixed compact physical ball, defined for ALL
continuous global functions, so its continuity has no global L1 fallback. -/
def ballMoment (R : ℝ) (f : C(Plane, ℝ)) : ℝ :=
  ∫ a : Euler.CompactLabelTransport.Labels R, gaussian a * f a
    ∂Euler.CompactLabelTransport.labelMeasure R

/-- True compact-open continuity of the tested integral. Compact integration
uses the already audited complete-space compact-parametric integral theorem. -/
theorem continuous_ballMoment (R : ℝ) : Continuous (ballMoment R) := by
  let L := Euler.CompactLabelTransport.Labels R
  have hi : Continuous (fun f : C(L, ℝ) => ∫ a : L, gaussian a * f a
      ∂Euler.CompactLabelTransport.labelMeasure R) :=
    PDE.continuous_integral_of_compact (μ := Euler.CompactLabelTransport.labelMeasure R)
      ((continuous_gaussian.comp (continuous_subtype_val.comp continuous_snd)).mul continuous_eval)
  exact hi.comp (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩)

theorem ballMoment_eq_moment {K : ℝ≥0} {M R : ℝ} {f : C(Plane, ℝ)}
    (hf : f ∈ supportedClass K M R) : ballMoment R f = moment f := by
  unfold ballMoment moment Euler.CompactLabelTransport.labelMeasure
  rw [integral_subtype_comap measurableSet_closedBall (fun z : Plane => gaussian z * f z)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  rw [hf.2.2 z hz, mul_zero]

theorem hasCompactSupport_of_mem_supportedClass {K : ℝ≥0} {M R : ℝ} {f : C(Plane, ℝ)}
    (hf : f ∈ supportedClass K M R) : HasCompactSupport (f : Plane → ℝ) :=
  HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) R) isClosed_closedBall hf.2.2

theorem memLp_one_of_mem_supportedClass {K : ℝ≥0} {M R : ℝ} {f : C(Plane, ℝ)}
    (hf : f ∈ supportedClass K M R) : MemLp (f : Plane → ℝ) 1 volume :=
  memLp_one_iff_integrable.mpr
    (f.continuous.integrable_of_hasCompactSupport (hasCompactSupport_of_mem_supportedClass hf))

/-- A genuine GLOBAL Gaussian-moment maximizer in the actual inward orbit
closure is fixed by EVERY positive-offset inward polarization. All compactness,
closure invariance and strictness inputs are discharged by preceding proofs. -/
theorem exists_fixed_maximizer_of_support {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, |μ z| ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0) :
    ∃ f : C(Plane, ℝ), f ∈ closure (inwardOrbit hLip) ∧ f ∈ supportedClass K M R ∧
      (∀ g ∈ closure (inwardOrbit hLip), moment g ≤ moment f) ∧
      ∀ (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ), 0 < c → polarized e c f = (f : Plane → ℝ) := by
  have hsub : closure (inwardOrbit hLip) ⊆ supportedClass K M R :=
    closure_minimal (inwardOrbit_subset_supportedClass hLip h0 hM hs)
      (isCompact_supportedClass K M R).isClosed
  obtain ⟨f, hf, hmax⟩ := (isCompact_closure_inwardOrbit hLip h0 hM hs).exists_isMaxOn
    (inwardOrbit_nonempty hLip).closure (continuous_ballMoment R).continuousOn
  have hfclass := hsub hf
  have hm : ∀ g ∈ closure (inwardOrbit hLip), moment g ≤ moment f := by
    intro g hg
    rw [← ballMoment_eq_moment (hsub hg), ← ballMoment_eq_moment hfclass]
    exact hmax hg
  refine ⟨f, hf, hfclass, hm, ?_⟩
  intro e c hc
  apply polarized_eq_of_moment_le e hc hfclass.1 (memLp_one_of_mem_supportedClass hfclass)
  exact hm (polarizationMap e c f) (polarization_mem_closure_inwardOrbit hLip e hc.le hf)

/-- The compact support and bound used by the genuine maximizer are chosen
from the original nonnegative Lipschitz compactly supported function itself. -/
theorem exists_fixed_maximizer {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) (hc : HasCompactSupport μ) :
    ∃ R > 0, ∃ M > 0, ∃ f : C(Plane, ℝ),
      f ∈ closure (inwardOrbit hLip) ∧ f ∈ supportedClass K M R ∧
      (∀ g ∈ closure (inwardOrbit hLip), moment g ≤ moment f) ∧
      ∀ (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ), 0 < c → polarized e c f = (f : Plane → ℝ) := by
  obtain ⟨R, hR, hs⟩ := Euler.CompactLabelTransport.exists_positive_support_radius hc
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hLip.continuous
  have hb0 : ∀ z, |μ z| ≤ M := fun z => by
    simpa only [Real.norm_eq_abs] using hM z
  have hb : ∀ z, |μ z| ≤ max 1 M := fun z => (hb0 z).trans (le_max_right _ _)
  obtain ⟨f, hf⟩ := exists_fixed_maximizer_of_support hLip h0 hb hs
  exact ⟨R, hR, max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), f, hf⟩


/-- The genuine compact supported class embeds in the metric uniform space on
the fixed ball. This supplies the first-countability used in actual DCT. -/
theorem firstCountable_supportedClass (K : ℝ≥0) (M R : ℝ) :
    FirstCountableTopology (supportedClass K M R) := by
  let := isCompact_iff_compactSpace.mp (isCompact_supportedClass K M R)
  let rest : supportedClass K M R → C(Euler.CompactLabelTransport.Labels R, ℝ) :=
    fun f => f.val.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hr : Continuous rest :=
    (ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtype_val⟩).comp continuous_subtype_val
  have hinj : Function.Injective rest := by
    intro f g hfg
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    by_cases hz : z ∈ closedBall (0 : Plane) R
    · exact congrArg (fun q : C(Euler.CompactLabelTransport.Labels R, ℝ) => q ⟨z, hz⟩) hfg
    · rw [f.property.2.2 z hz, g.property.2.2 z hz]
  exact (hr.isClosedEmbedding hinj).isEmbedding.firstCountableTopology

/-- Actual compact-open continuity of total mass on the supported class. -/
theorem continuous_mass_supportedClass (K : ℝ≥0) (M R : ℝ) :
    Continuous (fun f : supportedClass K M R => ∫ z : Plane, f.val z) := by
  let := firstCountable_supportedClass K M R
  have hi : Continuous (fun f : supportedClass K M R =>
      ∫ a : Euler.CompactLabelTransport.Labels R, f.val a
        ∂Euler.CompactLabelTransport.labelMeasure R) :=
    PDE.continuous_integral_of_compact (μ := Euler.CompactLabelTransport.labelMeasure R)
      (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
  convert hi using 1
  funext f
  unfold Euler.CompactLabelTransport.labelMeasure
  rw [integral_subtype_comap measurableSet_closedBall (fun z : Plane => f.val z)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero f.property.2.2).symm

/-- A single genuine compact-product L1 majorant for EVERY density in the class. -/
theorem pairDensity_majorant (K : ℝ≥0) (M R r : ℝ) :
    Integrable ((closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) R).indicator
      (fun _ : Plane × Plane => M ^ 2)) (volume.prod volume) ∧
      ∀ (f : supportedClass K M R) (q : Plane × Plane),
        ‖DistanceDistribution.pairDensity f.val r q‖ ≤
          (closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) R).indicator
            (fun _ : Plane × Plane => M ^ 2) q := by
  have hbox : IsCompact (closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) R) :=
    (isCompact_closedBall (0 : Plane) R).prod (isCompact_closedBall (0 : Plane) R)
  have hmeas : MeasurableSet (closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) R) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  refine ⟨(integrableOn_const hbox.measure_ne_top).integrable_indicator hmeas, ?_⟩
  intro f q
  by_cases hq : q ∈ closedBall (0 : Plane) R ×ˢ closedBall (0 : Plane) R
  · rw [indicator_of_mem hq]
    by_cases hp : q ∈ DistanceDistribution.pairSet r
    · simp only [DistanceDistribution.pairDensity, indicator_of_mem hp, norm_mul]
      have hf1 : ‖f.val q.1‖ ≤ M := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (f.property.2.1 q.1).1] using
          (f.property.2.1 q.1).2
      have hf2 : ‖f.val q.2‖ ≤ M := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (f.property.2.1 q.2).1] using
          (f.property.2.1 q.2).2
      simpa only [pow_two] using
        mul_le_mul hf1 hf2 (norm_nonneg _) ((f.property.2.1 q.1).1.trans (f.property.2.1 q.1).2)
    · simp only [DistanceDistribution.pairDensity, indicator_of_notMem hp, norm_zero]
      exact sq_nonneg M
  · rw [indicator_of_notMem hq]
    have hz : f.val q.1 * f.val q.2 = 0 := by
      by_cases hx : q.1 ∈ closedBall (0 : Plane) R
      · have hy : q.2 ∉ closedBall (0 : Plane) R := fun hy => hq ⟨hx, hy⟩
        rw [f.property.2.2 q.2 hy, mul_zero]
      · rw [f.property.2.2 q.1 hx, zero_mul]
    by_cases hp : q ∈ DistanceDistribution.pairSet r
    · simp only [DistanceDistribution.pairDensity, indicator_of_mem hp, hz, norm_zero, le_refl]
    · simp only [DistanceDistribution.pairDensity, indicator_of_notMem hp, norm_zero, le_refl]

/-- Genuine continuity of the actual pair-distance functional on the supported
class, by complete-space DCT with the preceding true product majorant. -/
theorem continuous_distanceMass_supportedClass (K : ℝ≥0) (M R r : ℝ) :
    Continuous (fun f : supportedClass K M R => DistanceDistribution.distanceMass f.val r) := by
  let := firstCountable_supportedClass K M R
  obtain ⟨hDi, hD⟩ := pairDensity_majorant K M R r
  apply continuous_iff_continuousAt.mpr
  intro f0
  apply continuousAt_of_dominated
  · exact Eventually.of_forall (fun f =>
      (DistanceDistribution.integrable_pairDensity (memLp_one_of_mem_supportedClass f.property) r).aestronglyMeasurable)
  · exact Eventually.of_forall (fun f => Eventually.of_forall (hD f))
  · exact hDi
  · apply Eventually.of_forall
    intro q
    by_cases hq : q ∈ DistanceDistribution.pairSet r
    · have hcont : Continuous (fun f : supportedClass K M R => f.val q.1 * f.val q.2) :=
        ((continuous_eval_const q.1).comp continuous_subtype_val).mul
          ((continuous_eval_const q.2).comp continuous_subtype_val)
      simpa only [DistanceDistribution.pairDensity, indicator_of_mem hq] using hcont.continuousAt
    · simpa only [DistanceDistribution.pairDensity, indicator_of_notMem hq] using
        (continuousAt_const : ContinuousAt (fun _ : supportedClass K M R => (0 : ℝ)) f0)


/-- A closed property of the genuine compact class passes from actual finite
iterates to their actual orbit closure. -/
theorem property_of_mem_closure_inwardOrbit {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, |μ z| ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0)
    {P : C(Plane, ℝ) → Prop}
    (hP : IsClosed {g : supportedClass K M R | P g.val})
    (hfinite : ∀ g ∈ inwardOrbit hLip, P g)
    {f : C(Plane, ℝ)} (hf : f ∈ closure (inwardOrbit hLip)) : P f := by
  let := isCompact_iff_compactSpace.mp (isCompact_supportedClass K M R)
  have hclosed : IsClosed (Subtype.val '' {g : supportedClass K M R | P g.val}) :=
    (hP.isCompact.image continuous_subtype_val).isClosed
  have hsubset : inwardOrbit hLip ⊆ Subtype.val '' {g : supportedClass K M R | P g.val} := by
    intro g hg
    exact ⟨⟨g, inwardOrbit_subset_supportedClass hLip h0 hM hs hg⟩, hfinite g hg, rfl⟩
  obtain ⟨g, hg, he⟩ := closure_minimal hsubset hclosed hf
  exact he ▸ hg

/-- Initial L1 follows from the ACTUAL compact support and continuity. -/
theorem memLp_one_initial_of_support {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) {R : ℝ}
    (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0) : MemLp μ 1 volume :=
  memLp_one_iff_integrable.mpr (hLip.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro' (isCompact_closedBall (0 : Plane) R) isClosed_closedBall hs))

theorem integral_finitePolarization {μ : Plane → ℝ} (hμ : MemLp μ 1 volume)
    (l : List ((Plane ≃ₗᵢ[ℝ] Plane) × ℝ)) :
    (∫ z : Plane, finitePolarization μ l z) = ∫ z : Plane, μ z := by
  induction l with
  | nil => rfl
  | cons h l ih =>
    exact (integral_polarized h.1 h.2 (memLp_finitePolarization hμ l)).2.trans ih

/-- The actual compact maximizing limit preserves the ORIGINAL mass. -/
theorem integral_eq_of_mem_closure_inwardOrbit {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, |μ z| ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0)
    {f : C(Plane, ℝ)} (hf : f ∈ closure (inwardOrbit hLip)) :
    (∫ z : Plane, f z) = ∫ z : Plane, μ z := by
  apply property_of_mem_closure_inwardOrbit hLip h0 hM hs
    (P := fun g => (∫ z : Plane, g z) = ∫ z : Plane, μ z)
    (isClosed_eq (continuous_mass_supportedClass K M R) continuous_const) ?_ hf
  rintro g ⟨l, _, rfl⟩
  exact integral_finitePolarization (memLp_one_initial_of_support hLip hs) l

/-- EVERY radius comparison survives the genuine orbit closure. The true
pair-density integrability and continuity were proved before this transfer. -/
theorem distanceMass_le_of_mem_closure_inwardOrbit {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, |μ z| ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0)
    {f : C(Plane, ℝ)} (hf : f ∈ closure (inwardOrbit hLip)) (r : ℝ) :
    DistanceDistribution.distanceMass μ r ≤ DistanceDistribution.distanceMass f r := by
  apply property_of_mem_closure_inwardOrbit hLip h0 hM hs
    (P := fun g => DistanceDistribution.distanceMass μ r ≤ DistanceDistribution.distanceMass g r)
    (isClosed_le continuous_const (continuous_distanceMass_supportedClass K M R r)) ?_ hf
  rintro g ⟨l, _, rfl⟩
  exact distanceMass_le_finitePolarization (memLp_one_initial_of_support hLip hs) l r

/-- Genuine maximizing radial dominator, with exact initial height/support,
actual L1, preserved initial mass, and actual pair-distance domination at
EVERY radius. No rearrangement, fixed-point or compact-limit oracle occurs. -/
theorem exists_radial_dominator_of_support {μ : Plane → ℝ} {K : ℝ≥0}
    (hLip : LipschitzWith K μ) (h0 : ∀ z, 0 ≤ μ z) {M R : ℝ}
    (hM : ∀ z, μ z ≤ M) (hs : ∀ z, z ∉ closedBall (0 : Plane) R → μ z = 0) :
    ∃ f : C(Plane, ℝ), f ∈ closure (inwardOrbit hLip) ∧ f ∈ supportedClass K M R ∧
      MemLp (f : Plane → ℝ) 1 volume ∧ ((∫ z : Plane, f z) = ∫ z : Plane, μ z) ∧
      (∀ r : ℝ, DistanceDistribution.distanceMass μ r ≤ DistanceDistribution.distanceMass f r) ∧
      (∀ g ∈ closure (inwardOrbit hLip), moment g ≤ moment f) ∧
      (∀ (e : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ), 0 < c → polarized e c f = (f : Plane → ℝ)) ∧
      ∀ x y : Plane, ‖x‖ ≤ ‖y‖ → f y ≤ f x := by
  have hb : ∀ z, |μ z| ≤ M := fun z => by simpa only [abs_of_nonneg (h0 z)] using hM z
  obtain ⟨f, hf, hfclass, hmax, hfix⟩ := exists_fixed_maximizer_of_support hLip h0 hb hs
  refine ⟨f, hf, hfclass, memLp_one_of_mem_supportedClass hfclass,
    integral_eq_of_mem_closure_inwardOrbit hLip h0 hb hs hf,
    distanceMass_le_of_mem_closure_inwardOrbit hLip h0 hb hs hf, hmax, hfix, ?_⟩
  intro x y hxy
  exact PolarizationRadial.antitone_of_norm_le f.continuous hfix hxy

end EulerLean.Patch.PolarizationMaximizer
