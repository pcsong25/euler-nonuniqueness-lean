import EulerLean.Euler.TensorMomentumTests
import EulerLean.Euler.SpatialTestMollificationLimit

/-!
# Actual integration of translated tensor tests

Compact spatial support of one genuine spacetime test supplies a fixed
finite compact parameter set. Actual compact-parameter differentiation
therefore differentiates the reflected-kernel integral, including its
negative spatial derivative. Local Euler integrability and the compact
kernel give absolute integrability before any spacetime/center Fubini.
No momentum equation or tested integral identity is assumed.
-/

noncomputable section

namespace EulerLean.Euler.TensorTestIntegration

open Set Filter MeasureTheory WeakEquation TensorMomentumTests
open scoped Topology

abbrev SpaceTime := ℝ × Plane

def spatialSupport (φ : SpaceTime → Plane) : Set Plane := Prod.snd '' tsupport φ

def centerTest (φ : SpaceTime → Plane) (ρ : Plane → ℝ) (x : Plane) (p : SpaceTime) : Plane :=
  ρ (x - p.2) • φ (p.1, x)

def integratedTest (φ : SpaceTime → Plane) (ρ : Plane → ℝ) (p : SpaceTime) : Plane :=
  ∫ x : Plane, centerTest φ ρ x p

def centerDerivative (φ : SpaceTime → Plane) (ρ : Plane → ℝ) (p : SpaceTime) (x : Plane) :
    SpaceTime →L[ℝ] Plane :=
  (fderiv ℝ (fun q : SpaceTime × Plane => centerTest φ ρ q.2 q.1) (p, x)).comp
    (ContinuousLinearMap.inl ℝ SpaceTime Plane)

theorem contDiff_center_family {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : SpaceTime × Plane => centerTest φ ρ q.2 q.1) := by
  exact (hρ.comp (contDiff_snd.sub contDiff_fst.snd)).smul
    (hφ.comp (contDiff_fst.fst.prodMk contDiff_snd))

theorem continuous_centerDerivative {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    Continuous (Function.uncurry (centerDerivative φ ρ)) :=
  ((contDiff_center_family hφ hρ).continuous_fderiv (by simp)).clm_comp continuous_const

theorem hasFDerivAt_centerTest {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) (x : Plane) :
    HasFDerivAt (centerTest φ ρ x) (centerDerivative φ ρ p x) p := by
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun q : SpaceTime => (q, x))
      (ContinuousLinearMap.inl ℝ SpaceTime Plane) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const x p)
  exact (((contDiff_center_family hφ hρ).differentiable (by simp)) (p, x)).hasFDerivAt.comp p hinj

theorem fderiv_centerTest {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) (x : Plane) :
    fderiv ℝ (centerTest φ ρ x) p = centerDerivative φ ρ p x :=
  (hasFDerivAt_centerTest hφ hρ p x).fderiv

theorem centerTest_eq_zero_off_spatialSupport (φ : SpaceTime → Plane) (ρ : Plane → ℝ)
    {x : Plane} (hx : x ∉ spatialSupport φ) (p : SpaceTime) : centerTest φ ρ x p = 0 := by
  have hz : φ (p.1, x) = 0 := by
    by_contra h
    exact hx ⟨(p.1, x), subset_tsupport φ h, rfl⟩
  simp only [centerTest, hz, smul_zero]

theorem centerDerivative_eq_zero_off_spatialSupport {φ : SpaceTime → Plane}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    {x : Plane} (hx : x ∉ spatialSupport φ) (p : SpaceTime) : centerDerivative φ ρ p x = 0 := by
  rw [← (hasFDerivAt_centerTest hφ hρ p x).fderiv]
  have heq : centerTest φ ρ x = fun _ => 0 := funext (centerTest_eq_zero_off_spatialSupport φ ρ hx)
  rw [heq, fderiv_const_apply]

theorem integrable_centerTest {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) :
    Integrable (fun x => centerTest φ ρ x p) volume := by
  have hS : IsCompact (spatialSupport φ) := hφ.compactSupport.image continuous_snd
  have hc : Continuous (fun x => centerTest φ ρ x p) :=
    (contDiff_center_family hφ.smooth hρ).continuous.comp (continuous_const.prodMk continuous_id)
  exact (hc.continuousOn.integrableOn_compact hS).integrable_of_forall_notMem_eq_zero
    (fun x hx => centerTest_eq_zero_off_spatialSupport φ ρ hx p)

theorem integrable_centerDerivative {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) :
    Integrable (centerDerivative φ ρ p) volume := by
  have hS : IsCompact (spatialSupport φ) := hφ.compactSupport.image continuous_snd
  have hc : Continuous (centerDerivative φ ρ p) :=
    (continuous_centerDerivative hφ.smooth hρ).comp ((continuous_const (y := p)).prodMk continuous_id)
  exact (hc.continuousOn.integrableOn_compact hS).integrable_of_forall_notMem_eq_zero
    (fun x hx => centerDerivative_eq_zero_off_spatialSupport hφ.smooth hρ hx p)

theorem hasFDerivAt_integratedTest {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) :
    HasFDerivAt (integratedTest φ ρ) (∫ x : Plane, centerDerivative φ ρ p x) p := by
  let S := spatialSupport φ
  have hS : IsCompact S := hφ.compactSupport.image continuous_snd
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have := IsFiniteMeasureOnCompacts.comap' (volume : Measure Plane)
    (continuous_subtype_val : Continuous (Subtype.val : S → Plane))
    (MeasurableEmbedding.subtype_coe hS.measurableSet)
  have hmain := PDE.hasFDerivAt_integral_of_compact
    (μ := (volume : Measure Plane).comap (Subtype.val : S → Plane))
    (f := fun q (x : S) => centerTest φ ρ x q)
    (D := fun q (x : S) => centerDerivative φ ρ q x)
    ((contDiff_center_family hφ.smooth hρ).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    ((continuous_centerDerivative hφ.smooth hρ).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    (fun q x => hasFDerivAt_centerTest hφ.smooth hρ q x) p
  have hg (q : SpaceTime) :
      (∫ x : S, centerTest φ ρ x q ∂((volume : Measure Plane).comap Subtype.val)) = integratedTest φ ρ q := by
    calc
      _ = ∫ x : Plane in S, centerTest φ ρ x q :=
        integral_subtype_comap (μ := (volume : Measure Plane)) hS.measurableSet (fun x => centerTest φ ρ x q)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => centerTest_eq_zero_off_spatialSupport φ ρ hx q)
  have hD : (∫ x : S, centerDerivative φ ρ p x ∂((volume : Measure Plane).comap Subtype.val)) =
      ∫ x : Plane, centerDerivative φ ρ p x := by
    calc
      _ = ∫ x : Plane in S, centerDerivative φ ρ p x :=
        integral_subtype_comap (μ := (volume : Measure Plane)) hS.measurableSet (centerDerivative φ ρ p)
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => centerDerivative_eq_zero_off_spatialSupport hφ.smooth hρ hx p)
  rw [funext hg, hD] at hmain
  exact hmain

theorem centerDerivative_time {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) (x : Plane) :
    centerDerivative φ ρ p x (1, 0) = ρ (x - p.2) • fderiv ℝ φ (p.1, x) (1, 0) := by
  have hd : HasDerivAt (fun t : ℝ => centerTest φ ρ x (t, p.2))
      (centerDerivative φ ρ p x (1, 0)) p.1 :=
    (hasFDerivAt_centerTest hφ hρ p x).comp_hasDerivAt_of_eq p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) (by cases p; rfl)
  have hv : HasDerivAt (fun t : ℝ => φ (t, x)) (fderiv ℝ φ (p.1, x) (1, 0)) p.1 :=
    ((hφ.differentiable (by simp) (p.1, x)).hasFDerivAt).comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 x))
  exact hd.unique (hv.const_smul (ρ (x - p.2)))

theorem centerDerivative_space {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) (x v : Plane) :
    centerDerivative φ ρ p x (0, v) = -(fderiv ℝ ρ (x - p.2) v) • φ (p.1, x) := by
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun y : Plane => (p.1, y))
      ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hd := (hasFDerivAt_centerTest hφ hρ p x).comp p.2 hinj
  have hv := (TensorMomentumTests.hasFDerivAt_reflectedKernel hρ x p.2).smul_const (φ (p.1, x))
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) (hd.unique hv)

/-- At a fixed physical point, weak momentum is a genuine real linear
functional of the actual derivative of its test. -/
def momentumOperator (a : Plane) (P : ℝ) : (SpaceTime →L[ℝ] Plane) →L[ℝ] ℝ :=
  (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ Plane ((1, 0) : SpaceTime)) +
    (innerSL ℝ a).comp (ContinuousLinearMap.apply ℝ Plane ((0, a) : SpaceTime)) +
    P • (Complex.reCLM.comp (ContinuousLinearMap.apply ℝ Plane ((0, 1) : SpaceTime)) +
      Complex.imCLM.comp (ContinuousLinearMap.apply ℝ Plane ((0, Complex.I) : SpaceTime)))

theorem momentumDensity_eq_operator (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    (φ : SpaceTime → Plane) (p : SpaceTime) :
    momentumDensity u P φ p = momentumOperator (u p.1 p.2) (P p.1 p.2) (fderiv ℝ φ p) := rfl

def centerDensity (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    (φ : SpaceTime → Plane) (ρ : Plane → ℝ) (q : Plane × SpaceTime) : ℝ :=
  momentumDensity u P (centerTest φ ρ q.1) q.2

/-- Actual derivative integration and a bounded linear functional give
the pointwise pairing formula; its spatial integral is genuine first. -/
theorem momentumDensity_integratedTest (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (p : SpaceTime) :
    Integrable (fun x => centerDensity u P φ ρ (x, p)) volume ∧
      momentumDensity u P (integratedTest φ ρ) p = ∫ x : Plane, centerDensity u P φ ρ (x, p) := by
  let L := momentumOperator (u p.1 p.2) (P p.1 p.2)
  have hD := integrable_centerDerivative hφ hρ p
  have heq : (fun x => centerDensity u P φ ρ (x, p)) = fun x => L (centerDerivative φ ρ p x) := by
    funext x
    rw [centerDensity, momentumDensity_eq_operator, fderiv_centerTest hφ.smooth hρ]
  refine ⟨heq.symm ▸ L.integrable_comp hD, ?_⟩
  rw [momentumDensity_eq_operator, (hasFDerivAt_integratedTest hφ hρ p).fderiv, heq]
  exact (L.integral_comp_comm hD).symm

def familySupport (φ : SpaceTime → Plane) (ρ : Plane → ℝ) : Set (SpaceTime × Plane) :=
  (fun q : SpaceTime × Plane => ((q.1.1, q.1.2 - q.2), q.1.2)) '' (tsupport φ ×ˢ tsupport ρ)

theorem familySupport_isCompact {φ : SpaceTime → Plane} (hφ : HasCompactSupport φ)
    {ρ : Plane → ℝ} (hc : HasCompactSupport ρ) : IsCompact (familySupport φ ρ) :=
  (hφ.prod hc).image (by fun_prop)

theorem familySupport_time_subset {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ) (ρ : Plane → ℝ) :
    Prod.fst '' familySupport φ ρ ⊆ spacetimeSlab := by
  rintro p ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨(hφ.support_subset hq.1).1, mem_univ _⟩

theorem tsupport_center_family_subset (φ : SpaceTime → Plane) (ρ : Plane → ℝ)
    (hφ : HasCompactSupport φ) (hc : HasCompactSupport ρ) :
    tsupport (fun q : SpaceTime × Plane => centerTest φ ρ q.2 q.1) ⊆ familySupport φ ρ := by
  apply closure_minimal _ (familySupport_isCompact hφ hc).isClosed
  intro q hq
  have hr : ρ (q.2 - q.1.2) ≠ 0 := fun hz => hq (by simp only [centerTest, hz, zero_smul])
  have hf : φ (q.1.1, q.2) ≠ 0 := fun hz => hq (by simp only [centerTest, hz, smul_zero])
  refine ⟨((q.1.1, q.2), q.2 - q.1.2), ⟨subset_tsupport φ hf, subset_tsupport ρ hr⟩, ?_⟩
  ext <;> simp

theorem hasCompactSupport_center_family {φ : SpaceTime → Plane} (hφ : HasCompactSupport φ)
    {ρ : Plane → ℝ} (hc : HasCompactSupport ρ) :
    HasCompactSupport (fun q : SpaceTime × Plane => centerTest φ ρ q.2 q.1) :=
  (familySupport_isCompact hφ hc).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_center_family_subset φ ρ hφ hc)

theorem aestronglyMeasurable_centerDensity {μ : Measure Plane} {ν : Measure SpaceTime}
    {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hu : AEStronglyMeasurable (Function.uncurry u) ν)
    (hP : AEStronglyMeasurable (Function.uncurry P) ν)
    {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) :
    AEStronglyMeasurable (centerDensity u P φ ρ) (μ.prod ν) := by
  have hD : AEStronglyMeasurable (fun q : Plane × SpaceTime => centerDerivative φ ρ q.2 q.1)
      (μ.prod ν) := ((continuous_centerDerivative hφ hρ).comp continuous_swap).aestronglyMeasurable
  have hU := hu.comp_snd (μ := μ)
  have hdir : AEStronglyMeasurable (fun q : Plane × SpaceTime => ((0 : ℝ), u q.2.1 q.2.2))
      (μ.prod ν) := aestronglyMeasurable_const.prodMk hU
  have hV := (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hD.prodMk hdir)
  have h := ((hU.inner (hD.apply_continuousLinearMap (1, 0))).add (hU.inner hV)).add
    ((hP.comp_snd (μ := μ)).mul
      ((hD.apply_continuousLinearMap (0, 1)).re.add (hD.apply_continuousLinearMap (0, Complex.I)).im))
  convert h using 1
  funext q
  simp only [centerDensity, momentumDensity, timeTestDerivative, spatialTestDerivative,
    spatialTestDivergence, fderiv_centerTest hφ hρ, Pi.add_apply, Pi.mul_apply]
  rfl

/-- The genuine triple absolute-integrability statement. Compactness
localizes the fields to one compact subset of the physical slab. -/
theorem integrable_centerDensity {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hlocal : LocalEulerIntegrability u P) {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Integrable (centerDensity u P φ ρ) ((volume : Measure Plane).prod spacetimeVolume) := by
  let L := familySupport φ ρ
  let S := Prod.snd '' L
  let K := Prod.fst '' L
  have hL : IsCompact L := familySupport_isCompact hφ.compactSupport hc
  have hS : IsCompact S := hL.image continuous_snd
  have hK : IsCompact K := hL.image continuous_fst
  have hKsub : K ⊆ spacetimeSlab := familySupport_time_subset hφ ρ
  have hu := hlocal.velocity.integrableOn_compact_subset hKsub hK
  have hu2 := hlocal.velocity_sq.integrableOn_compact_subset hKsub hK
  have hP := hlocal.pressure.integrableOn_compact_subset hKsub hK
  have : IsFiniteMeasure ((volume : Measure Plane).restrict S) := isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hDc : HasCompactSupport (Function.uncurry (centerDerivative φ ρ)) :=
    ((hasCompactSupport_center_family hφ.compactSupport hc).fderiv ℝ).comp_left
      (g := fun D : (SpaceTime × Plane) →L[ℝ] Plane => D.comp (ContinuousLinearMap.inl ℝ SpaceTime Plane)) (by simp)
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous (continuous_centerDerivative hφ.smooth hρ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC ((0, 0), 0))
  let B : SpaceTime → ℝ := fun p => C * (‖u p.1 p.2‖ + ‖u p.1 p.2‖ ^ 2 + 2 * ‖P p.1 p.2‖)
  have hB : IntegrableOn B K volume := ((hu.norm.add hu2).add (hP.norm.const_mul 2)).const_mul C
  have hbound (q : Plane × SpaceTime) : ‖centerDensity u P φ ρ q‖ ≤ B q.2 := by
    apply SpatialTestMollificationLimit.norm_momentumDensity_le hC0
    rw [fderiv_centerTest hφ.smooth hρ]
    exact hC (q.2, q.1)
  have hi : IntegrableOn (centerDensity u P φ ρ) (S ×ˢ K)
      ((volume : Measure Plane).prod (volume : Measure SpaceTime)) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hB.comp_snd _).mono'
      (aestronglyMeasurable_centerDensity hu.aestronglyMeasurable hP.aestronglyMeasurable hφ.smooth hρ)
      (Eventually.of_forall hbound)
  have hzero (q : Plane × SpaceTime) (hq : q ∉ S ×ˢ K) : centerDensity u P φ ρ q = 0 := by
    have hn : (q.2, q.1) ∉ tsupport (fun z : SpaceTime × Plane => centerTest φ ρ z.2 z.1) := by
      intro hs
      have hmem : (q.2, q.1) ∈ L := tsupport_center_family_subset φ ρ hφ.compactSupport hc hs
      exact hq ⟨⟨(q.2, q.1), hmem, rfl⟩, ⟨(q.2, q.1), hmem, rfl⟩⟩
    have hD : centerDerivative φ ρ q.2 q.1 = 0 := by
      simp only [centerDerivative, fderiv_of_notMem_tsupport ℝ hn, ContinuousLinearMap.zero_comp]
    simp only [centerDensity, momentumDensity, timeTestDerivative, spatialTestDerivative,
      spatialTestDivergence, fderiv_centerTest hφ.smooth hρ, hD, zero_apply, inner_zero_right,
      Complex.zero_re, Complex.zero_im, add_zero, mul_zero]
  exact (hi.integrable_of_forall_notMem_eq_zero hzero).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)

theorem centerTest_eq_coordinate_sum (φ : SpaceTime → Plane) (ρ : Plane → ℝ) (x : Plane) :
    centerTest φ ρ x = fun p =>
      vectorTest (InteriorTensorTests.timeProfile φ Complex.reCLM x) ρ x 1 p +
      vectorTest (InteriorTensorTests.timeProfile φ Complex.imCLM x) ρ x Complex.I p := by
  funext p
  apply Complex.ext <;>
    simp [centerTest, vectorTest, InteriorTensorTests.tensor, InteriorTensorTests.timeProfile,
      spatialVector, reflectedKernel, Complex.real_smul] <;> ring

/-- The two real coordinate profiles reconstruct the actual vector test,
and the genuine derivative of their sum reconstructs its momentum density. -/
theorem centerDensity_eq_coordinate_sum (u : ℝ → Plane → Plane) (P : ℝ → Plane → ℝ)
    {φ : SpaceTime → Plane} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (x : Plane) (p : SpaceTime) :
    centerDensity u P φ ρ (x, p) =
      momentumDensity u P (vectorTest (InteriorTensorTests.timeProfile φ Complex.reCLM x) ρ x 1) p +
      momentumDensity u P (vectorTest (InteriorTensorTests.timeProfile φ Complex.imCLM x) ρ x Complex.I) p := by
  have hr := InteriorTensorTests.contDiff_tensor (InteriorTensorTests.contDiff_timeProfile hφ Complex.reCLM x)
    (contDiff_spatialVector hρ x 1)
  have hi := InteriorTensorTests.contDiff_tensor (InteriorTensorTests.contDiff_timeProfile hφ Complex.imCLM x)
    (contDiff_spatialVector hρ x Complex.I)
  have hD : fderiv ℝ (centerTest φ ρ x) p =
      fderiv ℝ (vectorTest (InteriorTensorTests.timeProfile φ Complex.reCLM x) ρ x 1) p +
      fderiv ℝ (vectorTest (InteriorTensorTests.timeProfile φ Complex.imCLM x) ρ x Complex.I) p := by
    rw [centerTest_eq_coordinate_sum]
    exact fderiv_fun_add (hr.differentiable (by simp) p) (hi.differentiable (by simp) p)
  rw [centerDensity, momentumDensity_eq_operator, hD, map_add]
  rfl

/-- Fubini is applied only after genuine absolute triple integrability. -/
theorem momentum_pairing_integratedTest {u : ℝ → Plane → Plane} {P : ℝ → Plane → ℝ}
    (hlocal : LocalEulerIntegrability u P) {φ : SpaceTime → Plane} (hφ : IsInteriorTest φ)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) :
    Integrable (momentumDensity u P (integratedTest φ ρ)) spacetimeVolume ∧
      (∫ p, momentumDensity u P (integratedTest φ ρ) p ∂spacetimeVolume) =
        ∫ x : Plane, ∫ p, centerDensity u P φ ρ (x, p) ∂spacetimeVolume := by
  have : SFinite spacetimeVolume := by unfold spacetimeVolume; infer_instance
  have hi := integrable_centerDensity hlocal hφ hρ hc
  have heq : momentumDensity u P (integratedTest φ ρ) =
      fun p => ∫ x : Plane, centerDensity u P φ ρ (x, p) :=
    funext fun p => (momentumDensity_integratedTest u P hφ hρ p).2
  refine ⟨heq.symm ▸ hi.integral_prod_right, ?_⟩
  rw [heq]
  exact (integral_integral_swap (f := fun x p => centerDensity u P φ ρ (x, p)) hi).symm

/-- The reflected integral is the actual spatial mollification, using the
proved evenness of the genuine normalized mollifier. -/
theorem integratedTest_mollifier_eq (φ : SpaceTime → Plane) (n : ℕ) :
    integratedTest φ (MollifierApproximation.mollifier n) = SpatialTestMollification.mollify φ n := by
  funext p
  exact (SpatialTestMollification.mollify_eq_reflected_integral φ n p.1 p.2).symm

end EulerLean.Euler.TensorTestIntegration
