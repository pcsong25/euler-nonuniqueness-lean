import EulerLean.Euler.MollifierStrongLp
import EulerLean.Euler.MollifiedWeakGradient

/-!
# Actual smooth approximation of a weak Jacobian and divergence-free velocity

Source PDF86–87, preparing the genuine rough spatial work identity. The
actual derivative of each fixed normalized convolution is the convolution
of the supplied GENUINE weak Jacobian. The already proved strong mollifier
convergence therefore gives true derivative convergence in every finite
Lq, with membership established first. The velocity needs only one actual
Lp certificate, which may be L-infinity; no global L2 velocity is required.

For a continuous velocity, true compact-tested weak divergence gives zero
trace of the actual smooth derivative at every point, using the retained
reflected-kernel identity. Uniform continuity and actual L-infinity give
true strong-L-infinity convergence of this SAME mollifier sequence. All
pointwise integrals and RAW essential bounds precede real norm estimates.
The last theorem preserves an actual original pointwise speed bound.
No smoothness, derivative-convergence or divergence of an approximate field
is assumed, and no energy or relative uniqueness conclusion is asserted.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.WeakGradientMollification
open Set Filter MeasureTheory CompactConvolutionLp
open scoped Topology ENNReal

theorem gradient_convergence {u : Plane → Plane} {J : Plane → Plane →L[ℝ] Plane}
    (hweak : CanonicalWeakGradient.IsWeakJacobian u J) {p : ℝ≥0∞} (hp : 1≤p)
    (hu : MemLp u p volume) {q : ℝ} (hq : 1≤q) (hJ : MemLp J (ENNReal.ofReal q) volume) :
    (∀n,ContDiff ℝ (⊤ : ℕ∞) (convolve (MollifierApproximation.mollifier n) u)) ∧
    (∀n,MemLp (fderiv ℝ (convolve (MollifierApproximation.mollifier n) u)) (ENNReal.ofReal q) volume) ∧
    Tendsto (fun n=>(eLpNorm (fun x=>fderiv ℝ (convolve (MollifierApproximation.mollifier n) u) x-J x)
      (ENNReal.ofReal q) volume).toReal) atTop (𝓝 0) := by
  have hq' : 1≤ENNReal.ofReal q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have he (n : ℕ) : fderiv ℝ (convolve (MollifierApproximation.mollifier n) u)=
      convolve (MollifierApproximation.mollifier n) J := funext fun x=>
    MollifiedWeakGradient.fderiv_convolve_eq hweak hp hu hq' hJ
      (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n) x
  have hh := MollifierStrongLp.mollifier_convergence hq hJ
  refine ⟨fun n=>contDiff_convolve hp hu (MollifierApproximation.contDiff_mollifier n)
    (MollifierApproximation.hasCompactSupport_mollifier n),fun n=>?_,?_⟩
  · rw [he]
    exact hh.1 n
  · simpa only [he] using hh.2

theorem trace_fderiv_convolve_eq_zero {u : Plane → Plane} (hu : Continuous u)
    (hdiv : ∀ψ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun x=>fderiv ℝ ψ x (u x)) volume ∧ (∫x,fderiv ℝ ψ x (u x))=0)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    LinearMap.trace ℝ Plane (fderiv ℝ (convolve ρ u) x).toLinearMap=0 := by
  have hv : ContinuousOn (Function.uncurry (fun _ : ℝ => u)) (Icc (0:ℝ) 1 ×ˢ univ) :=
    (hu.comp continuous_snd).continuousOn
  have ht : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hd := VelocityMollification.hasFDerivAt_velocity hρ hc hv ht x
  have hz := VelocityMollification.trace_derivative_eq_zero hρ hc hv ht hdiv x
  change HasFDerivAt (convolve ρ u) (VelocityMollification.derivative ρ (fun _ : ℝ=>u) 0 x) x at hd
  rw [hd.fderiv]
  exact hz

theorem uniform_mollifier_convergence {u : Plane → Plane} (hu : UniformContinuous u)
    (huT : MemLp u ⊤ volume) :
    (∀n,MemLp (convolve (MollifierApproximation.mollifier n) u) ⊤ volume) ∧
    Tendsto (fun n=>(eLpNorm (fun x=>convolve (MollifierApproximation.mollifier n) u x-u x)
      ⊤ volume).toReal) atTop (𝓝 0) := by
  have hconv (n : ℕ) : MemLp (convolve (MollifierApproximation.mollifier n) u) ⊤ volume := by
    have hρ1 : MemLp (MollifierApproximation.mollifier n) 1 volume :=
      memLp_one_iff_integrable.mpr (MollifierApproximation.integrable_mollifier n)
    have hI (x : Plane) := (integrable_and_norm_le_of_holder huT hρ1 x).2
    exact memLp_top_of_bound
      (contDiff_convolve le_top huT (MollifierApproximation.contDiff_mollifier n)
        (MollifierApproximation.hasCompactSupport_mollifier n)).continuous.aestronglyMeasurable
      _ (Eventually.of_forall hI)
  refine ⟨hconv,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := MollifierApproximation.supports_shrink hδ
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpoint (x : Plane) : ‖convolve (MollifierApproximation.mollifier n) u x-u x‖≤ε/2 := by
    let ρ := MollifierApproximation.mollifier n
    have hI := integrable_integrand le_top huT (MollifierApproximation.contDiff_mollifier n)
      (MollifierApproximation.hasCompactSupport_mollifier n) x
    have hconst := (MollifierApproximation.integrable_mollifier n).smul_const (u x)
    have he : convolve ρ u x-u x=∫y,ρ y • (u (x-y)-u x) := by
      simp only [smul_sub]
      rw [integral_sub hI hconst,integral_smul_const,MollifierApproximation.integral_mollifier,one_smul]
      rfl
    rw [he]
    calc
      _ ≤ ∫y,ρ y*(ε/2) := by
        apply norm_integral_le_of_norm_le ((MollifierApproximation.integrable_mollifier n).mul_const (ε/2))
        filter_upwards [] with y
        change ‖ρ y • (u (x-y)-u x)‖≤ρ y*(ε/2)
        rw [norm_smul,Real.norm_of_nonneg (MollifierApproximation.mollifier_nonneg n y)]
        change ρ y*‖u (x-y)-u x‖≤ρ y*(ε/2)
        by_cases hy : ρ y=0
        · simp only [hy,zero_mul,le_rfl]
        · have hym : ‖y‖<δ := by
            have hm := hN n hn (subset_tsupport _ (Function.mem_support.mpr hy))
            simpa only [Metric.mem_ball,dist_zero_right] using hm
          have hd := hclose (show dist (x-y) x<δ by simpa only [dist_eq_norm,sub_sub_cancel_left,norm_neg] using hym)
          exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa only [dist_eq_norm] using hd))
            (MollifierApproximation.mollifier_nonneg n y)
      _ = ε/2 := by rw [integral_mul_const,MollifierApproximation.integral_mollifier,one_mul]
  have hraw : eLpNorm (fun x=>convolve (MollifierApproximation.mollifier n) u x-u x) ⊤ volume≤ENNReal.ofReal (ε/2) := by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hpoint)
  have hre := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le hraw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  exact hre.trans_lt (half_lt_self hε)

theorem norm_mollifier_le {u : Plane → Plane} {U : ℝ} (hU : ∀x,‖u x‖≤U)
    (n : ℕ) (x : Plane) : ‖convolve (MollifierApproximation.mollifier n) u x‖≤U := by
  exact MollifierApproximation.norm_velocity_le (v:=fun _ : ℝ=>u) (a:=0) (b:=1)
    (fun _ _ y=>hU y) (by norm_num : (0:ℝ)∈Icc (0:ℝ) 1) n x

end EulerLean.Euler.WeakGradientMollification
