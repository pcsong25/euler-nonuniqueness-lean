import EulerLean.Euler.BilinearWorkContinuity
import EulerLean.Euler.WeakGradientMollification
import EulerLean.Euler.MollifiedCurl

/-!
# Genuine rough relative curl-work integration by parts

Source PDF86–87, the spatial identity needed for relative kinetic energy.
Two actual uniformly continuous bounded vector fields have genuine L2 weak
Jacobians; ONLY the relative field w is required to be globally L2. Actual
compact-tested divergence identities are supplied for both fields, and the
true physical curl of w is 2*pi*c in the compact-tested sense, with c in L2.
These are genuine spatial differential identities, not a work/PDE oracle.

The SAME fixed normalized kernels produce C-infinity divergence-free
fields. Actual derivative L2, velocity L2/Top and scalar-density L2 limits
are DERIVED from the original weak derivatives and true mollifier theorems.
Reflected compact curl tests identify curl(w_n)=2*pi*(rho_n*c) pointwise.
The genuine classical global identity then passes through actual Holder
classes and complete Hilbert pairings, with all work products integrable.

Thus 2*pi*integral c*inner(J*w,a) equals -integral inner(w,Da[w]). No smooth
approximation sequence, desired integration-by-parts formula, individual
global L2 advector, time PDE or energy law is assumed. Application of the
spatial hypotheses to actual canonical fields is a separate adapter.
No private proof is imported or adapted.
-/

noncomputable section
namespace EulerLean.Euler.RoughRelativeWork
open Set Filter MeasureTheory CompactConvolutionLp CanonicalWeakGradient PlanarConvection
open scoped Topology ENNReal Convolution

theorem curl_convolve {w : Plane → Plane} (hw : Continuous w) {c : Plane → ℝ}
    (hcurl : ∀ψ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun x=>fderiv ℝ ψ x (perp (w x))) volume ∧
      Integrable (fun x=>c x*ψ x) volume ∧
      (∫x,fderiv ℝ ψ x (perp (w x)))=2*Real.pi*∫x,c x*ψ x)
    {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ) (x : Plane) :
    curlMap (fderiv ℝ (convolve ρ w) x)=2*Real.pi*convolve ρ c x := by
  have hv : ContinuousOn (Function.uncurry (fun _ : ℝ=>w)) (Icc (0:ℝ) 1 ×ˢ univ) :=
    (hw.comp continuous_snd).continuousOn
  have ht : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hd := VelocityMollification.hasFDerivAt_velocity hρ hc hv ht x
  change HasFDerivAt (convolve ρ w) (VelocityMollification.derivative ρ (fun _ : ℝ=>w) 0 x) x at hd
  rw [hd.fderiv,(MollifiedCurl.curl_derivative_eq_vorticity_integral hρ hc hv ht hcurl x).2]
  congr 1
  simp only [convolve,convolution_eq_swap,ContinuousLinearMap.lsmul_apply,smul_eq_mul,mul_comm]

theorem rotate_memLp {p : ℝ≥0∞} {w : Plane → Plane} (hw : MemLp w p volume) :
    MemLp (fun x=>perp (w x)) p volume :=
  (ContinuousLinearMap.mul ℝ Plane Complex.I).comp_memLp' hw

theorem rotated_difference_norm {p : ℝ≥0∞} (v w : Plane → Plane) :
    eLpNorm ((fun x=>perp (v x))-(fun x=>perp (w x))) p volume=eLpNorm (v-w) p volume := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [] with x
  simp only [Pi.sub_apply,perp,←mul_sub,norm_mul,Complex.norm_I,one_mul]

theorem curl_work {a w : Plane → Plane} {Ja Jw : Plane → Plane →L[ℝ] Plane} {c : Plane → ℝ}
    (ha : UniformContinuous a) (hw : UniformContinuous w)
    (hw2 : MemLp w 2 volume) (hc2 : MemLp c 2 volume)
    (hJa2 : MemLp Ja 2 volume) (hJw2 : MemLp Jw 2 volume)
    (hweakA : IsWeakJacobian a Ja) (hweakW : IsWeakJacobian w Jw)
    {A W : ℝ} (hA : ∀x,‖a x‖≤A) (hW : ∀x,‖w x‖≤W)
    (hdivA : ∀ψ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun x=>fderiv ℝ ψ x (a x)) volume ∧ (∫x,fderiv ℝ ψ x (a x))=0)
    (hdivW : ∀ψ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun x=>fderiv ℝ ψ x (w x)) volume ∧ (∫x,fderiv ℝ ψ x (w x))=0)
    (hcurl : ∀ψ : Plane → ℝ,ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      Integrable (fun x=>fderiv ℝ ψ x (perp (w x))) volume ∧
      Integrable (fun x=>c x*ψ x) volume ∧
      (∫x,fderiv ℝ ψ x (perp (w x)))=2*Real.pi*∫x,c x*ψ x) :
    Integrable (fun x=>c x*inner ℝ (perp (w x)) (a x)) volume ∧
    Integrable (fun x=>inner ℝ (w x) (Ja x (w x))) volume ∧
    (2*Real.pi)*(∫x,c x*inner ℝ (perp (w x)) (a x))=
      -(∫x,inner ℝ (w x) (Ja x (w x))) := by
  let an (n : ℕ) := convolve (MollifierApproximation.mollifier n) a
  let wn (n : ℕ) := convolve (MollifierApproximation.mollifier n) w
  let cn (n : ℕ) := convolve (MollifierApproximation.mollifier n) c
  have haT : MemLp a ⊤ volume := memLp_top_of_bound ha.continuous.aestronglyMeasurable A (Eventually.of_forall hA)
  have hwT : MemLp w ⊤ volume := memLp_top_of_bound hw.continuous.aestronglyMeasurable W (Eventually.of_forall hW)
  have hga := WeakGradientMollification.gradient_convergence hweakA le_top haT (q:=2) (by norm_num) (by simpa using hJa2)
  have hgw := WeakGradientMollification.gradient_convergence hweakW le_top hwT (q:=2) (by norm_num) (by simpa using hJw2)
  have hwc := MollifierStrongLp.mollifier_convergence (p:=2) (by norm_num) (by simpa using hw2)
  have hcc := MollifierStrongLp.mollifier_convergence (p:=2) (by norm_num) (by simpa using hc2)
  simp only [ENNReal.ofReal_ofNat] at hga hgw hwc hcc
  have hat := WeakGradientMollification.uniform_mollifier_convergence ha haT
  have hwt := WeakGradientMollification.uniform_mollifier_convergence hw hwT
  have hiL := BilinearWorkContinuity.integral_eq_inner
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane) hc2 haT (rotate_memLp hw2)
  have hiR := BilinearWorkContinuity.integral_eq_inner
    (ContinuousLinearMap.apply ℝ Plane : Plane →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ] Plane) hwT hJa2 hw2
  have hleftI : Integrable (fun x=>c x*inner ℝ (perp (w x)) (a x)) volume := by
    simpa only [ContinuousLinearMap.lsmul_apply,real_inner_smul_right] using hiL.1
  have hrightI : Integrable (fun x=>inner ℝ (w x) (Ja x (w x))) volume := hiR.1
  have hrotconv : Tendsto (fun n=>(eLpNorm ((fun x=>perp (wn n x))-(fun x=>perp (w x))) 2 volume).toReal) atTop (𝓝 0) := by
    simp only [rotated_difference_norm]
    have heq (n : ℕ) : wn n-w=(fun x=>convolve (MollifierApproximation.mollifier n) w x-w x) := rfl
    simpa only [heq] using hwc.2
  have hleft := BilinearWorkContinuity.tendsto_integral
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Plane →L[ℝ] Plane)
    hcc.1 hc2 hat.1 haT (fun n=>rotate_memLp (hwc.1 n)) (rotate_memLp hw2) hcc.2 hat.2 hrotconv
  simp only [ContinuousLinearMap.lsmul_apply,real_inner_smul_right] at hleft
  have hright := BilinearWorkContinuity.tendsto_integral
    (ContinuousLinearMap.apply ℝ Plane : Plane →L[ℝ] (Plane →L[ℝ] Plane) →L[ℝ] Plane)
    hwt.1 hwT hga.2.1 hJa2 hwc.1 hw2 hwt.2 hga.2.2 hwc.2
  have he (n : ℕ) : (2*Real.pi)*(∫x,cn n x*inner ℝ (perp (wn n x)) (an n x))=
      -(∫x,inner ℝ (wn n x) (fderiv ℝ (an n) x (wn n x))) := by
    have hc := ClassicalRelativeWork.curl_work ((hga.1 n).of_le (by simp)) ((hgw.1 n).of_le (by simp))
      (hwc.1 n) (hgw.2.1 n) (hga.2.1 n)
      (WeakGradientMollification.norm_mollifier_le hA n) (WeakGradientMollification.norm_mollifier_le hW n)
      (WeakGradientMollification.trace_fderiv_convolve_eq_zero ha.continuous hdivA
        (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n))
      (WeakGradientMollification.trace_fderiv_convolve_eq_zero hw.continuous hdivW
        (MollifierApproximation.contDiff_mollifier n) (MollifierApproximation.hasCompactSupport_mollifier n))
    have hcurlN (x : Plane) : curlMap (fderiv ℝ (wn n) x)=2*Real.pi*cn n x :=
      curl_convolve hw.continuous hcurl (MollifierApproximation.contDiff_mollifier n)
        (MollifierApproximation.hasCompactSupport_mollifier n) x
    have hd (x : Plane) : inner ℝ (fderiv ℝ (an n) x (wn n x)) (wn n x)=
        inner ℝ (wn n x) (fderiv ℝ (an n) x (wn n x)) := real_inner_comm _ _
    have hidentity := hc.2.2
    change (∫x,curlMap (fderiv ℝ (wn n) x)*inner ℝ (perp (wn n x)) (an n x))=
      -(∫x,inner ℝ (fderiv ℝ (an n) x (wn n x)) (wn n x)) at hidentity
    simp_rw [hcurlN,hd] at hidentity
    have hs (x : Plane) : (2*Real.pi*cn n x)*inner ℝ (perp (wn n x)) (an n x)=
        (2*Real.pi)*(cn n x*inner ℝ (perp (wn n x)) (an n x)) := by ring
    simp_rw [hs] at hidentity
    rw [integral_const_mul] at hidentity
    exact hidentity
  refine ⟨hleftI,hrightI,?_⟩
  have hlim1 := hleft.const_mul (2*Real.pi)
  have hlim2 := hright.neg
  simp only [ContinuousLinearMap.apply_apply] at hlim2
  have hh := hlim1.congr' (Eventually.of_forall he)
  exact tendsto_nhds_unique hh hlim2

end EulerLean.Euler.RoughRelativeWork
