import EulerLean.Euler.NeutralCanonicalL2
import EulerLean.Euler.CanonicalStability
import EulerLean.Euler.CanonicalContinuity

/-!
# Homogeneous global L2 stability for actual neutral canonical velocities

Source PDF pp.86–87, equal-circulation relative kinetic energy. The existing
actual square-integral bound is exactly quadratic in the genuine source
L1+Lq norm sum. Its square root yields a HOMOGENEOUS global L2 bound with
coefficient depending only on q and the common compact carrier radius.
There is no additive one in the bound and no normalization or division by
the source norm. The explicit zero-sum case uses true finite L1/Lq guards
to prove source AE zero and actual canonical velocity zero at EVERY point.

Equal circulation and compact carriers then give an actual homogeneous
L2 difference estimate. Genuine strong density classes imply true strong
global L2 classes of a neutral canonical path, including the closed-time
endpoints; the relative version keeps both original canonical velocities.
Membership is proved before every real velocity norm or quotient is used.

No individual nonneutral velocity is assumed globally L2. The path inputs
are actual vorticity L1/Lq continuity, actual circulation and common carrier,
not a velocity continuity or projected PDE hypothesis. Derivation of those
density properties from the prescribed-exterior patch flows, and genuine
joint/time correction integrability, remain subsequent application steps.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.NeutralCanonicalL2Stability
open Set Filter MeasureTheory NeutralCanonicalL2
open scoped ENNReal Topology

/-- This coefficient is fixed before the actual source. -/
def normConstant (q R : ℝ) : ℝ := Real.sqrt (secondMomentBound q 1 R)

theorem normConstant_nonneg (q R : ℝ) : 0 ≤ normConstant q R := Real.sqrt_nonneg _

/-- Exact quadratic homogeneity of the already proved physical square bound. -/
theorem secondMomentBound_homogeneous (q M R : ℝ) :
    secondMomentBound q M R = secondMomentBound q 1 R * M ^ 2 := by
  unfold secondMomentBound
  ring

/-- The zero norm case is actual AE-zero data, with finite guards before real conversion. -/
theorem canonical_zero_of_norm_sum_zero {q : ℝ} {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    (hz : (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal = 0) :
    ∀ x, canonicalVelocity ω x = 0 := by
  have hreal : (eLpNorm ω 1 volume).toReal = 0 := by
    have ha := (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm ω 1 volume).toReal)
    have hb := (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm ω (ENNReal.ofReal q) volume).toReal)
    linarith
  have hn : eLpNorm ω 1 volume = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hreal).resolve_right h1.eLpNorm_ne_top
  have he : ω =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hqq.aestronglyMeasurable one_ne_zero).mp hn
  intro x
  apply integral_eq_zero_of_ae
  filter_upwards [he] with y hy
  simp only [hy,Pi.zero_apply,zero_smul]

/-- True L2 membership precedes the homogeneous norm bound, including zero source norm. -/
theorem homogeneous_bound {q : ℝ} (hq : 2 < q) {ω : Plane → ℝ}
    (h1 : MemLp ω 1 volume) (hqq : MemLp ω (ENNReal.ofReal q) volume)
    (hzero : (∫ x, ω x) = 0) {R : ℝ}
    (hs : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω x = 0) :
    MemLp (canonicalVelocity ω) 2 volume ∧
      (eLpNorm (canonicalVelocity ω) 2 volume).toReal ≤ normConstant q R *
        ((eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal) := by
  let M : ℝ := (eLpNorm ω 1 volume).toReal + (eLpNorm ω (ENNReal.ofReal q) volume).toReal
  have hM : 0 ≤ M := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hu := memLp_two_canonicalVelocity hq h1 hqq hzero hs
  have hi := integral_norm_canonicalVelocity_sq_le hq h1 hqq hzero (M := M) le_rfl hs
  have he := eLpNorm_toReal_eq_integral_rpow (s := (2 : ℝ)) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hu)
  norm_num only [ENNReal.ofReal_ofNat, Real.rpow_ofNat] at he
  refine ⟨hu, ?_⟩
  rw [he, ← Real.sqrt_eq_rpow]
  calc
    _ ≤ Real.sqrt (secondMomentBound q M R) := Real.sqrt_le_sqrt hi.2
    _ = normConstant q R * M := by
      rw [secondMomentBound_homogeneous, Real.sqrt_mul (secondMomentBound_nonneg q 1 R),
        Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
      rfl

/-- Singular row linearity is used only after its genuine source integrabilities. -/
theorem difference_bound {q : ℝ} (hq : 2 < q) {ω ν : Plane → ℝ}
    (hω1 : MemLp ω 1 volume) (hωq : MemLp ω (ENNReal.ofReal q) volume)
    (hν1 : MemLp ν 1 volume) (hνq : MemLp ν (ENNReal.ofReal q) volume)
    (hmass : (∫ x, ω x) = ∫ x, ν x) {R : ℝ}
    (hsω : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ω x = 0)
    (hsν : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → ν x = 0) :
    MemLp (fun x => canonicalVelocity ω x - canonicalVelocity ν x) 2 volume ∧
      (eLpNorm (fun x => canonicalVelocity ω x - canonicalVelocity ν x) 2 volume).toReal ≤
        normConstant q R * ((eLpNorm (ω - ν) 1 volume).toReal +
          (eLpNorm (ω - ν) (ENNReal.ofReal q) volume).toReal) := by
  have hz : (∫ x, (ω - ν) x) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (memLp_one_iff_integrable.mp hω1) (memLp_one_iff_integrable.mp hν1), hmass, sub_self]
  have hs : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : Plane) R → (ω - ν) x = 0 := by
    filter_upwards [hsω,hsν] with x hx hy hout
    simp only [Pi.sub_apply,hx hout,hy hout,sub_self]
  have hh := homogeneous_bound hq (hω1.sub hν1) (hωq.sub hνq) hz hs
  have he : canonicalVelocity (ω - ν) = fun x => canonicalVelocity ω x - canonicalVelocity ν x :=
    funext (canonicalVelocity_sub hq hω1 hωq hν1 hνq)
  rw [he] at hh
  exact hh


/-- Homogeneous stability supplies actual global L2 continuity through both endpoints. -/
theorem strongLp_two {q : ℝ} (hq : 2 < q) {ω : ℝ → Plane → ℝ}
    (h1 : StrongLpPath ω 1 le_rfl volume)
    (hqq : StrongLpPath ω (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_two.trans hq)) volume)
    (hzero : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x, ω t x) = 0) {R : ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0) :
    StrongLpPath (fun t => canonicalVelocity (ω t)) 2 (by norm_num) volume := by
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_of_one_lt (one_lt_two.trans hq)⟩
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (canonicalVelocity (ω t)) 2 volume :=
    (homogeneous_bound hq (h1.memLp t ht) (hqq.memLp t ht) (hzero t ht) (hs t ht)).1
  refine ⟨hm, ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  change Tendsto _ (𝓝 t) (𝓝 _)
  rw [tendsto_iff_dist_tendsto_zero]
  have hE1 : Tendsto (fun s : Icc (0 : ℝ) 1 => (eLpNorm (ω s - ω t) 1 volume).toReal)
      (𝓝 t) (𝓝 0) := h1.tendsto_eLpNorm_sub_toReal t
  have hEq : Tendsto (fun s : Icc (0 : ℝ) 1 => (eLpNorm (ω s - ω t) (ENNReal.ofReal q) volume).toReal)
      (𝓝 t) (𝓝 0) := hqq.tendsto_eLpNorm_sub_toReal t
  have hvel (s : Icc (0 : ℝ) 1) :
      dist ((hm s s.2).toLp (canonicalVelocity (ω s)))
        ((hm t t.2).toLp (canonicalVelocity (ω t))) ≤
        normConstant q R * ((eLpNorm (ω s - ω t) 1 volume).toReal +
          (eLpNorm (ω s - ω t) (ENNReal.ofReal q) volume).toReal) := by
    rw [Lp.dist_edist,Lp.edist_toLp_toLp]
    exact (difference_bound hq (h1.memLp s s.2) (hqq.memLp s s.2)
      (h1.memLp t t.2) (hqq.memLp t t.2) ((hzero s s.2).trans (hzero t t.2).symm)
      (hs s s.2) (hs t t.2)).2
  exact squeeze_zero (fun _ => dist_nonneg) hvel (by
    simpa only [add_zero,mul_zero] using (hE1.add hEq).const_mul (normConstant q R))


/-- Actual subtraction of quotient-valued density paths. -/
theorem sub_path {f g : ℝ → Plane → ℝ} {p : ℝ≥0∞} {hp : 1 ≤ p}
    (hf : StrongLpPath f p hp volume) (hg : StrongLpPath g p hp volume) :
    StrongLpPath (fun t x => f t x - g t x) p hp volume := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  refine ⟨fun t ht => (hf.memLp t ht).sub (hg.memLp t ht), ?_⟩
  simpa only [← MemLp.toLp_sub,Pi.sub_def] using hf.continuous.sub hg.continuous

/-- Equal circulation retains the SAME two canonical fields in the actual relative path. -/
theorem relative_strongLp_two {q : ℝ} (hq : 2 < q) {ω ν : ℝ → Plane → ℝ}
    (hω1 : StrongLpPath ω 1 le_rfl volume)
    (hωq : StrongLpPath ω (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_two.trans hq)) volume)
    (hν1 : StrongLpPath ν 1 le_rfl volume)
    (hνq : StrongLpPath ν (ENNReal.ofReal q)
      (one_le_ofReal_of_one_lt (one_lt_two.trans hq)) volume)
    (hmass : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x, ω t x) = ∫ x, ν t x) {R : ℝ}
    (hsω : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0)
    (hsν : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) R → ν t x = 0) :
    StrongLpPath (fun t x => canonicalVelocity (ω t) x - canonicalVelocity (ν t) x)
      2 (by norm_num) volume := by
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ x, ω t x - ν t x) = 0 := by
    rw [integral_sub (memLp_one_iff_integrable.mp (hω1.memLp t ht))
      (memLp_one_iff_integrable.mp (hν1.memLp t ht)),hmass t ht,sub_self]
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ᵐ x ∂volume,
      x ∉ Metric.closedBall (0 : Plane) R → ω t x - ν t x = 0 := by
    filter_upwards [hsω t ht,hsν t ht] with x hx hy hout
    rw [hx hout,hy hout,sub_self]
  exact (strongLp_two hq (sub_path hω1 hν1) (sub_path hωq hνq) hz hs).congr_ae
    (fun t ht => Eventually.of_forall fun x => canonicalVelocity_sub hq
      (hω1.memLp t ht) (hωq.memLp t ht) (hν1.memLp t ht) (hνq.memLp t ht) x)

end EulerLean.Euler.NeutralCanonicalL2Stability
