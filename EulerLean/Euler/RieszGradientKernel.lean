import EulerLean.Euler.RieszGradientL2
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Compactness.Lindelof

/-!
# Actual off-source kernel representation of the real L2 operator

The full physical operator is `RieszGradientL2.operator`, already identified
with the actual canonical derivative for smooth compact sources. Here its
kernel representation is proved for arbitrary real L2 sources off a closed
AE source carrier. The representative identity is a.e.; absolute operator
integrability at EVERY off-source observation point is proved separately.
No compactness or global L1 hypothesis on the carrier/source is needed.

The exterior gradient kernel is genuinely L2 by the actual inverse-fourth
polar integral. Primary smooth L2 density, multiplied by a genuine smooth
hole cutoff, gives actual smooth compact approximants vanishing near the
observation ball. Multiplication by the cutoff contracts the true L2 error.
Hölder gives absolute kernel pairing and its continuity under actual L2
convergence. The bounded real operator converges in L2; a genuine subsequence
converges a.e. Its smooth off-support formula identifies the limit locally.
A countable open subcover then yields ONE conull set on the whole source-free
open region, without an uncountable intersection of conull sets.

The final formula uses the ACTUAL real fderiv of K, only away from its pole
at every nonzero weighted source label. Zero source labels are handled before
using that derivative. The origin contribution in the full L2 operator is
retained by its previously proved smooth physical identification. No
principal-value, rough canonical differentiability, weak-type (1,1),
general-q or pressure estimate is asserted here.
-/

noncomputable section
namespace EulerLean.Euler.RieszGradientKernel
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

def offPoleKernel (d : ℝ) (z : Plane) : Plane →L[ℝ] Plane :=
  {z : Plane | d < ‖z‖}.indicator KernelGradient.gradient z

theorem memLp_offPoleKernel {d : ℝ} (hd : 0 < d) : MemLp (offPoleKernel d) 2 volume := by
  have hset : MeasurableSet {z : Plane | d < ‖z‖} := measurable_norm measurableSet_Ioi
  have hm := KernelGradientCancellation.measurable_gradient.indicator hset
  apply (memLp_two_iff_integrable_sq_norm (f := offPoleKernel d) hm.aestronglyMeasurable).mpr
  have hi := (CanonicalFarIntegrability.integral_norm_inv_four_exterior hd).1.integrable_indicator hset
  apply hi.congr
  filter_upwards [] with z
  by_cases hz : d < ‖z‖
  · have hz' : z ∈ {z : Plane | d < ‖z‖} := hz
    simp only [offPoleKernel, indicator_of_mem hz', KernelGradient.norm_gradient,
      ← pow_mul, ← inv_pow, Nat.reduceMul]
  · have hz' : z ∉ {z : Plane | d < ‖z‖} := hz
    simp only [offPoleKernel, indicator_of_notMem hz', norm_zero, zero_pow (by norm_num : 2 ≠ 0)]

def holeBump (x : Plane) {d : ℝ} (hd : 0 < d) : ContDiffBump x where
  rIn := d / 2
  rOut := d
  rIn_pos := half_pos hd
  rIn_lt_rOut := half_lt_self hd

def holeCutoff (x : Plane) {d : ℝ} (hd : 0 < d) (y : Plane) : ℝ := 1 - holeBump x hd y

theorem contDiff_holeCutoff (x : Plane) {d : ℝ} (hd : 0 < d) :
    ContDiff ℝ (⊤ : ℕ∞) (holeCutoff x hd) := contDiff_const.sub (holeBump x hd).contDiff

theorem holeCutoff_bounds (x : Plane) {d : ℝ} (hd : 0 < d) (y : Plane) :
    0 ≤ holeCutoff x hd y ∧ holeCutoff x hd y ≤ 1 := by
  constructor
  · exact sub_nonneg.mpr (holeBump x hd).le_one
  · exact sub_le_self _ (holeBump x hd).nonneg

theorem holeCutoff_zero (x : Plane) {d : ℝ} (hd : 0 < d) {y : Plane}
    (hy : y ∈ closedBall x (d / 2)) : holeCutoff x hd y = 0 := by
  rw [holeCutoff, (holeBump x hd).one_of_mem_closedBall hy, sub_self]

theorem holeCutoff_mul_ae {f : Plane → ℝ} {x : Plane} {d : ℝ} (hd : 0 < d)
    (hz : ∀ᵐ y ∂volume, y ∈ ball x d → f y = 0) :
    (fun y => holeCutoff x hd y * f y) =ᵐ[volume] f := by
  filter_upwards [hz] with y hy
  by_cases hm : y ∈ ball x d
  · rw [hy hm, mul_zero]
  · have he : holeBump x hd y = 0 := (holeBump x hd).zero_of_le_dist (le_of_not_gt hm)
    simp only [holeCutoff, he, sub_zero, one_mul]

theorem exists_smooth_sequence_vanishing_ball {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {x : Plane} {d : ℝ} (hd : 0 < d)
    (hz : ∀ᵐ y ∂volume, y ∈ ball x d → f y = 0) :
    ∃ (g : ℕ → Plane → ℝ) (hg : ∀ n, MemLp (g n) 2 volume),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n y, y ∈ closedBall x (d / 2) → g n y = 0) ∧
      Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
  have ha (n : ℕ) := hf.exist_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose a hca hsa hea using ha
  let g : ℕ → Plane → ℝ := fun n y => holeCutoff x hd y * a n y
  have hgs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (g n) := (contDiff_holeCutoff x hd).mul (hsa n)
  have hgc (n : ℕ) : HasCompactSupport (g n) := (hca n).mul_left
  have hg (n : ℕ) : MemLp (g n) 2 volume := (hgs n).continuous.memLp_of_hasCompactSupport (hgc n)
  refine ⟨g, hg, hgs, hgc, ?_, ?_⟩
  · intro n y hy
    dsimp only [g]
    rw [holeCutoff_zero x hd hy, zero_mul]
  · apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n
    have hm : eLpNorm (g n - f) 2 volume ≤ eLpNorm (f - a n) 2 volume := by
      apply eLpNorm_mono_ae
      filter_upwards [holeCutoff_mul_ae hd hz] with y hy
      change ‖holeCutoff x hd y * a n y - f y‖ ≤ ‖f y - a n y‖
      have he : holeCutoff x hd y * a n y - f y =
          holeCutoff x hd y * (a n y - f y) := by rw [mul_sub, hy]
      rw [he, norm_mul, Real.norm_of_nonneg (holeCutoff_bounds x hd y).1]
      exact (mul_le_mul_of_nonneg_right (holeCutoff_bounds x hd y).2 (norm_nonneg _)).trans_eq
        (by rw [one_mul, norm_sub_rev])
    rw [Lp.dist_edist, Lp.edist_toLp_toLp]
    exact (ENNReal.toReal_mono (by finiteness) (hm.trans (hea n))).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

theorem integrable_and_norm_offPole_convolution {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {d : ℝ} (hd : 0 < d) (x : Plane) :
    Integrable (fun y : Plane => f y • offPoleKernel d (x - y)) volume ∧
      ‖∫ y : Plane, f y • offPoleKernel d (x - y)‖ ≤
        (eLpNorm f 2 volume).toReal * (eLpNorm (offPoleKernel d) 2 volume).toReal :=
  CompactConvolutionLp.integrable_and_norm_le_of_holder (memLp_offPoleKernel hd) hf x

theorem tendsto_offPole_convolution {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {g : ℕ → Plane → ℝ} (hg : ∀ n, MemLp (g n) 2 volume)
    (hlim : Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)))
    {d : ℝ} (hd : 0 < d) (x : Plane) :
    Tendsto (fun n => ∫ y : Plane, g n y • offPoleKernel d (x - y)) atTop
      (𝓝 (∫ y : Plane, f y • offPoleKernel d (x - y))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hnorm := (hlim.sub (tendsto_const_nhds (x := hf.toLp f))).norm.mul_const
    ((eLpNorm (offPoleKernel d) 2 volume).toReal)
  simp only [sub_self, norm_zero, zero_mul] at hnorm
  apply squeeze_zero (fun _ => dist_nonneg) ?_ hnorm
  intro n
  have hi := integrable_and_norm_offPole_convolution ((hg n).sub hf) hd x
  have he : (eLpNorm (g n - f) 2 volume).toReal = ‖(hg n).toLp (g n) - hf.toLp f‖ := by
    rw [← MemLp.toLp_sub]
    exact (Lp.norm_toLp _ _).symm
  rw [he] at hi
  have hi₁ := (integrable_and_norm_offPole_convolution (hg n) hd x).1
  have hi₂ := (integrable_and_norm_offPole_convolution hf hd x).1
  rw [dist_eq_norm, ← integral_sub hi₁ hi₂]
  have heq : (fun y : Plane => g n y • offPoleKernel d (x - y) - f y • offPoleKernel d (x - y)) =
      (fun y : Plane => (g n y - f y) • offPoleKernel d (x - y)) := by
    funext y
    ext v
    simp only [sub_apply, smul_apply, sub_smul]
  rw [heq]
  exact hi.2

theorem kernel_integrand_eq_offPole {f : Plane → ℝ} {x z : Plane} {d : ℝ}
    (hd : 0 < d) (hz : z ∈ ball x (d / 4))
    (hf : ∀ y ∈ closedBall x (d / 2), f y = 0) :
    (fun y : Plane => f y • KernelGradient.gradient (z - y)) =
      (fun y : Plane => f y • offPoleKernel (d / 8) (z - y)) := by
  funext y
  by_cases hy : y ∈ closedBall x (d / 2)
  · simp only [hf y hy, zero_smul ℝ (KernelGradient.gradient (z - y)),
      zero_smul ℝ (offPoleKernel (d / 8) (z - y))]
  · have hy' : d / 2 < ‖x - y‖ := by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] using hy
    have hz' : ‖x - z‖ < d / 4 := by
      simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    have ht := norm_sub_le_norm_sub_add_norm_sub x z y
    have he : z - y ∈ {v : Plane | d / 8 < ‖v‖} := by dsimp; linarith
    rw [offPoleKernel, indicator_of_mem he]

theorem notMem_tsupport_of_hole {f : Plane → ℝ} {x z : Plane} {d : ℝ} (hd : 0 < d)
    (hz : z ∈ ball x (d / 4)) (hf : ∀ y ∈ closedBall x (d / 2), f y = 0) :
    z ∉ tsupport f := by
  have hs : Function.support f ⊆ (ball x (d / 2))ᶜ := by
    intro y hy hyB
    exact hy (hf y (ball_subset_closedBall hyB))
  have ht : tsupport f ⊆ (ball x (d / 2))ᶜ := closure_minimal hs isOpen_ball.isClosed_compl
  intro hzS
  exact ht hzS (ball_subset_ball (by linarith : d / 4 ≤ d / 2) hz)

theorem smooth_eq_offPole {f : Plane → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) {x z : Plane} {d : ℝ} (hd : 0 < d)
    (hz : z ∈ ball x (d / 4)) (hfz : ∀ y ∈ closedBall x (d / 2), f y = 0) :
    fderiv ℝ (canonicalVelocity f) z = ∫ y : Plane, f y • offPoleKernel (d / 8) (z - y) := by
  have h := SmoothCanonicalL2Kernel.fderiv_eq_integral_off_support hf hc (notMem_tsupport_of_hole hd hz hfz)
  have he : (fun y : Plane => f y • fderiv ℝ kernel (z - y)) =
      (fun y : Plane => f y • KernelGradient.gradient (z - y)) := by
    funext y
    by_cases hy : f y = 0
    · simp only [hy, zero_smul ℝ (fderiv ℝ kernel (z - y)),
        zero_smul ℝ (KernelGradient.gradient (z - y))]
    · have hyz : z - y ≠ 0 := by
        intro he
        have hzy : z = y := sub_eq_zero.mp he
        subst y
        exact hy (hfz z (ball_subset_closedBall (ball_subset_ball (by linarith : d / 4 ≤ d / 2) hz)))
      rw [KernelGradient.fderiv_kernel hyz]
  rw [h.2, he, kernel_integrand_eq_offPole hd hz hfz]

theorem kernel_integrand_ae_eq_offPole {f : Plane → ℝ} {x z : Plane} {d : ℝ}
    (hd : 0 < d) (hz : z ∈ ball x (d / 4))
    (hf : ∀ᵐ y ∂volume, y ∈ ball x d → f y = 0) :
    (fun y : Plane => f y • KernelGradient.gradient (z - y)) =ᵐ[volume]
      (fun y : Plane => f y • offPoleKernel (d / 8) (z - y)) := by
  filter_upwards [hf] with y hy
  by_cases hfy : f y = 0
  · simp only [hfy, zero_smul ℝ (KernelGradient.gradient (z - y)),
      zero_smul ℝ (offPoleKernel (d / 8) (z - y))]
  · have hy' : d ≤ ‖x - y‖ := by
      by_contra h
      apply hfy
      apply hy
      simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using lt_of_not_ge h
    have hz' : ‖x - z‖ < d / 4 := by
      simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hz
    have ht := norm_sub_le_norm_sub_add_norm_sub x z y
    have he : z - y ∈ {v : Plane | d / 8 < ‖v‖} := by dsimp; linarith
    rw [offPoleKernel, indicator_of_mem he]

theorem ae_eq_kernel_on_ball {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {x : Plane} {d : ℝ} (hd : 0 < d)
    (hz : ∀ᵐ y ∂volume, y ∈ ball x d → f y = 0) :
    ∀ᵐ z ∂volume, z ∈ ball x (d / 4) →
      (RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) z =
        ∫ y : Plane, f y • KernelGradient.gradient (z - y) := by
  obtain ⟨g, hg, hgs, hgc, hgz, hlim⟩ := exists_smooth_sequence_vanishing_ball hf hd hz
  have hlimT := (RieszGradientL2.operator.continuous.tendsto (hf.toLp f)).comp hlim
  obtain ⟨ns, hns, hnsAE⟩ := (tendstoInMeasure_of_tendsto_Lp hlimT).exists_seq_tendsto_ae
  have he (n : ℕ) :
      (RieszGradientL2.operator ((hg n).toLp (g n)) : Plane → Plane →L[ℝ] Plane) =ᵐ[volume]
        fderiv ℝ (canonicalVelocity (g n)) :=
    RieszGradientL2.applyFunction_smooth_ae (hgs n) (hgc n)
  filter_upwards [hnsAE, ae_all_iff.mpr he] with z hzlim hez
  intro hzB
  have hconv := (tendsto_offPole_convolution hf hg hlim (by positivity : 0 < d / 8) z).comp hns.tendsto_atTop
  have heq (n : ℕ) : (RieszGradientL2.operator ((hg (ns n)).toLp (g (ns n))) :
      Plane → Plane →L[ℝ] Plane) z =
        ∫ y : Plane, g (ns n) y • offPoleKernel (d / 8) (z - y) :=
    (hez (ns n)).trans (smooth_eq_offPole (hgs (ns n)) (hgc (ns n)) hd hzB (hgz (ns n)))
  have hl := tendsto_nhds_unique hzlim (hconv.congr (fun n => (heq n).symm))
  change (RieszGradientL2.operator (hf.toLp f) : Plane → Plane →L[ℝ] Plane) z = _
  exact hl.trans (integral_congr_ae (kernel_integrand_ae_eq_offPole hd hzB hz).symm)

theorem integrable_kernel_on_ball {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {x z : Plane} {d : ℝ} (hd : 0 < d) (hz : z ∈ ball x (d / 4))
    (hfz : ∀ᵐ y ∂volume, y ∈ ball x d → f y = 0) :
    Integrable (fun y : Plane => f y • KernelGradient.gradient (z - y)) volume :=
  (integrable_and_norm_offPole_convolution hf (by positivity : 0 < d / 8) z).1.congr
    (kernel_integrand_ae_eq_offPole hd hz hfz).symm

theorem ae_eq_gradient_kernel_on_open {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {O : Set Plane} (hO : IsOpen O) (hfz : ∀ᵐ y ∂volume, y ∈ O → f y = 0) :
    ∀ᵐ z ∂volume, z ∈ O →
      (RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) z =
        ∫ y : Plane, f y • KernelGradient.gradient (z - y) := by
  have he (z : O) : ∃ d : ℝ, 0 < d ∧ ball (z : Plane) d ⊆ O :=
    Metric.mem_nhds_iff.mp (hO.mem_nhds z.property)
  choose d hd hsub using he
  have hcover : O ⊆ ⋃ z : O, ball (z : Plane) (d z / 4) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (div_pos (hd ⟨z, hz⟩) (by norm_num))⟩
  have hL : IsLindelof O := HereditarilyLindelofSpace.isLindelof O
  obtain ⟨c, hc, hcov⟩ := hL.elim_countable_subcover
    (fun z : O => ball (z : Plane) (d z / 4)) (fun _ => isOpen_ball) hcover
  have hlocal (z : O) : ∀ᵐ y ∂volume, y ∈ ball (z : Plane) (d z / 4) →
      (RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) y =
        ∫ w : Plane, f w • KernelGradient.gradient (y - w) := by
    apply ae_eq_kernel_on_ball hf (hd z)
    filter_upwards [hfz] with y hy
    exact fun hyB => hy (hsub z hyB)
  have hcommon := (ae_ball_iff hc).mpr (fun z _ => hlocal z)
  filter_upwards [hcommon] with y hy
  intro hyO
  obtain ⟨z, hzc, hyB⟩ := mem_iUnion₂.mp (hcov hyO)
  exact hy z hzc hyB

theorem integrable_gradient_kernel_on_open {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {O : Set Plane} (hO : IsOpen O) (hfz : ∀ᵐ y ∂volume, y ∈ O → f y = 0)
    {x : Plane} (hx : x ∈ O) :
    Integrable (fun y : Plane => f y • KernelGradient.gradient (x - y)) volume := by
  obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  apply integrable_kernel_on_ball hf hd (mem_ball_self (by positivity : 0 < d / 4))
  filter_upwards [hfz] with y hy
  exact fun hyB => hy (hsub hyB)

theorem gradient_integrand_ae_eq_fderiv {f : Plane → ℝ} {O : Set Plane}
    (hfz : ∀ᵐ y ∂volume, y ∈ O → f y = 0) {x : Plane} (hx : x ∈ O) :
    (fun y : Plane => f y • KernelGradient.gradient (x - y)) =ᵐ[volume]
      (fun y : Plane => f y • fderiv ℝ kernel (x - y)) := by
  filter_upwards [hfz] with y hy
  by_cases hxy : x - y = 0
  · have he : y = x := (sub_eq_zero.mp hxy).symm
    subst y
    simp only [hy hx, zero_smul ℝ (KernelGradient.gradient (x - x)),
      zero_smul ℝ (fderiv ℝ kernel (x - x))]
  · rw [KernelGradient.fderiv_kernel hxy]

theorem integrable_and_ae_eq_fderiv_kernel_on_open {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {O : Set Plane} (hO : IsOpen O) (hfz : ∀ᵐ y ∂volume, y ∈ O → f y = 0) :
    (∀ x ∈ O, Integrable (fun y : Plane => f y • fderiv ℝ kernel (x - y)) volume) ∧
      ∀ᵐ x ∂volume, x ∈ O →
        (RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) x =
          ∫ y : Plane, f y • fderiv ℝ kernel (x - y) := by
  refine ⟨fun x hx => (integrable_gradient_kernel_on_open hf hO hfz hx).congr
    (gradient_integrand_ae_eq_fderiv hfz hx), ?_⟩
  filter_upwards [ae_eq_gradient_kernel_on_open hf hO hfz] with x hx
  intro hxO
  exact (hx hxO).trans (integral_congr_ae (gradient_integrand_ae_eq_fderiv hfz hxO))

theorem integrable_and_ae_eq_off_closed_source {f : Plane → ℝ} (hf : MemLp f 2 volume)
    {K : Set Plane} (hK : IsClosed K) (hfz : ∀ᵐ y ∂volume, y ∉ K → f y = 0) :
    (∀ x ∉ K, Integrable (fun y : Plane => f y • fderiv ℝ kernel (x - y)) volume) ∧
      ∀ᵐ x ∂volume, x ∉ K →
        (RieszGradientL2.applyFunction hf : Plane → Plane →L[ℝ] Plane) x =
          ∫ y : Plane, f y • fderiv ℝ kernel (x - y) :=
  integrable_and_ae_eq_fderiv_kernel_on_open hf hK.isOpen_compl hfz

end EulerLean.Euler.RieszGradientKernel
