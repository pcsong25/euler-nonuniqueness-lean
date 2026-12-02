import EulerLean.Euler.WeakHarmonicL2
import EulerLean.Euler.ConvectionIntegration

/-!
# Actual whole-plane L2 div-curl rigidity

A genuine planar L2 field with zero weak divergence and curl is AE zero.
Two real directional derivatives of each actual smooth compact scalar
test give the tested Laplacians of BOTH coordinate functions. Genuine
mixed-derivative symmetry cancels the cross terms. All directional
pairings are integrable by actual L2 Holder BEFORE integral addition or
subtraction. The already proved weak harmonic L2 rigidity then applies
to each actual real component.

The equality corollary compares two genuine L2 fields with matching
distributional div and curl. This analytic leaf is useful for recovering
the source PDF86 relative-velocity time primitive from scalar transport;
it supplies no transport, projected PDE, assigned time derivative or
energy identity. Individual self velocities are never assumed L2.
No primary/private Sobolev or Lions-Magenes graph is ported.
-/

noncomputable section
namespace EulerLean.Euler.L2DivCurlRigidity
open Set Filter MeasureTheory ConvolutionDirectionalDerivative SmoothedResidualDifferentiation
open scoped ENNReal Topology

theorem laplacian_pair_re {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x v : Plane) :
    v.re * Laplacian.laplacian ψ x =
      fderiv ℝ (directionalKernel ψ 1) x v +
        fderiv ℝ (directionalKernel ψ Complex.I) x (perp v) := by
  have hm := congrFun (directionalKernel_comm hψ 1 Complex.I) x
  change fderiv ℝ (directionalKernel ψ 1) x Complex.I =
    fderiv ℝ (directionalKernel ψ Complex.I) x 1 at hm
  rw [WeakHarmonicL2.laplacian_eq_directionalKernels hψ]
  change v.re * (fderiv ℝ (directionalKernel ψ 1) x 1 +
    fderiv ℝ (directionalKernel ψ Complex.I) x Complex.I) = _
  rw [ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ 1) x v,
    ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ Complex.I) x (perp v)]
  simp only [perp_re,perp_im]
  rw [hm]
  ring

theorem laplacian_pair_im {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x v : Plane) :
    v.im * Laplacian.laplacian ψ x =
      fderiv ℝ (directionalKernel ψ Complex.I) x v -
        fderiv ℝ (directionalKernel ψ 1) x (perp v) := by
  have hm := congrFun (directionalKernel_comm hψ 1 Complex.I) x
  change fderiv ℝ (directionalKernel ψ 1) x Complex.I =
    fderiv ℝ (directionalKernel ψ Complex.I) x 1 at hm
  rw [WeakHarmonicL2.laplacian_eq_directionalKernels hψ]
  change v.im * (fderiv ℝ (directionalKernel ψ 1) x 1 +
    fderiv ℝ (directionalKernel ψ Complex.I) x Complex.I) = _
  rw [ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ Complex.I) x v,
    ConvectionIntegration.fderiv_apply_coordinates (directionalKernel ψ 1) x (perp v)]
  simp only [perp_re,perp_im]
  rw [hm]
  ring

theorem integrable_test {f : Plane → Plane} (hf : MemLp f 2 volume)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hc : HasCompactSupport ψ) :
    Integrable (fun x => fderiv ℝ ψ x (f x)) volume ∧
      Integrable (fun x => fderiv ℝ ψ x (perp (f x))) volume := by
  have hD : MemLp (fderiv ℝ ψ) 2 volume :=
    (hψ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hc.fderiv ℝ)
  have hr : MemLp (fun x => perp (f x)) 2 volume :=
    (ContinuousLinearMap.mul ℝ Plane Complex.I).comp_memLp' hf
  exact ⟨memLp_one_iff_integrable.mp ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin 1 hD hf),
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.id ℝ (Plane →L[ℝ] ℝ)).memLp_of_bilin 1 hD hr)⟩

theorem ae_eq_zero {f : Plane → Plane} (hf : MemLp f 2 volume)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (f x)) = 0)
    (hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (perp (f x))) = 0) : f =ᵐ[volume] 0 := by
  have hre : (fun x => (f x).re) =ᵐ[volume] 0 := by
    apply WeakHarmonicL2.ae_eq_zero (Complex.reCLM.comp_memLp' hf)
    intro ψ hψ hc
    have h₁ := integrable_test hf (contDiff_directionalKernel hψ 1) (hasCompactSupport_directionalKernel hc 1)
    have hI := integrable_test hf (contDiff_directionalKernel hψ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I)
    change (∫ x, (f x).re * Laplacian.laplacian ψ x) = 0
    simp_rw [laplacian_pair_re hψ]
    rw [integral_add h₁.1 hI.2,
      hdiv _ (contDiff_directionalKernel hψ 1) (hasCompactSupport_directionalKernel hc 1),
      hcurl _ (contDiff_directionalKernel hψ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I),add_zero]
  have him : (fun x => (f x).im) =ᵐ[volume] 0 := by
    apply WeakHarmonicL2.ae_eq_zero (Complex.imCLM.comp_memLp' hf)
    intro ψ hψ hc
    have h₁ := integrable_test hf (contDiff_directionalKernel hψ 1) (hasCompactSupport_directionalKernel hc 1)
    have hI := integrable_test hf (contDiff_directionalKernel hψ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I)
    change (∫ x, (f x).im * Laplacian.laplacian ψ x) = 0
    simp_rw [laplacian_pair_im hψ]
    rw [integral_sub hI.1 h₁.2,
      hdiv _ (contDiff_directionalKernel hψ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I),
      hcurl _ (contDiff_directionalKernel hψ 1) (hasCompactSupport_directionalKernel hc 1),sub_self]
  filter_upwards [hre,him] with x hr hi
  exact Complex.ext hr hi

theorem ae_eq_of_tests {f g : Plane → Plane} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (f x)) = ∫ x, fderiv ℝ ψ x (g x))
    (hcurl : ∀ ψ : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, fderiv ℝ ψ x (perp (f x))) = ∫ x, fderiv ℝ ψ x (perp (g x))) :
    f =ᵐ[volume] g := by
  have hperp (a b : Plane) : perp (a-b) = perp a-perp b := by simp only [perp,mul_sub]
  have hz := ae_eq_zero (hf.sub hg) (fun ψ hψ hc => by
    simp only [Pi.sub_apply,map_sub]
    rw [integral_sub (integrable_test hf hψ hc).1 (integrable_test hg hψ hc).1,
      hdiv ψ hψ hc,sub_self]) (fun ψ hψ hc => by
    simp only [Pi.sub_apply,hperp,map_sub]
    rw [integral_sub (integrable_test hf hψ hc).2 (integrable_test hg hψ hc).2,
      hcurl ψ hψ hc,sub_self])
  exact hz.mono fun x hx => sub_eq_zero.mp hx

end EulerLean.Euler.L2DivCurlRigidity
