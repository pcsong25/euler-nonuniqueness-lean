import EulerLean.Euler.CompactConvolutionLp
import EulerLean.Euler.PlanarDivCurl

/-!
# Actual smooth convolution residuals with L6 plus L2 decay

The compact scalar kernel and its actual directional derivatives are
convolved with genuine L6/L2 data. All smoothness, boundedness and Lp-sum
properties of the resulting field follow from the actual convolutions.
The classical div-curl rigidity conclusion still requires genuine zero
divergence and curl; neither is assumed for an Euler residual here.
-/

noncomputable section

namespace EulerLean.Euler.SmoothedResidual

open Set Filter MeasureTheory CompactConvolutionLp
open scoped Topology ENNReal

def directionalKernel (ρ : Plane → ℝ) (v x : Plane) : ℝ := fderiv ℝ ρ x v

theorem contDiff_directionalKernel {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ)
    (v : Plane) : ContDiff ℝ (⊤ : ℕ∞) (directionalKernel ρ v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    (hρ.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

theorem hasCompactSupport_directionalKernel {ρ : Plane → ℝ} (hc : HasCompactSupport ρ)
    (v : Plane) : HasCompactSupport (directionalKernel ρ v) :=
  (hc.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L v) (by simp)

/-- The actual first-derivative convolution combination, in the genuine
orthonormal planar directions 1,i. -/
def residual (ρ : Plane → ℝ) (A B₁ Bᵢ : Plane → Plane) (x : Plane) : Plane :=
  convolve ρ A x - convolve (directionalKernel ρ 1) B₁ x -
    convolve (directionalKernel ρ Complex.I) Bᵢ x

theorem properties {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {A B₁ Bᵢ : Plane → Plane} (hA : MemLp A 6 volume)
    (hB₁ : MemLp B₁ 2 volume) (hBᵢ : MemLp Bᵢ 2 volume) :
    ContDiff ℝ (⊤ : ℕ∞) (residual ρ A B₁ Bᵢ) ∧
      Bornology.IsBounded (range (residual ρ A B₁ Bᵢ)) ∧
      MemLp (convolve ρ A) 6 volume ∧
      MemLp (fun x => -convolve (directionalKernel ρ 1) B₁ x -
        convolve (directionalKernel ρ Complex.I) Bᵢ x) 2 volume ∧
      ∀ x : Plane, residual ρ A B₁ Bᵢ x = convolve ρ A x +
        (-convolve (directionalKernel ρ 1) B₁ x - convolve (directionalKernel ρ Complex.I) Bᵢ x) := by
  have hA' : MemLp A (ENNReal.ofReal 6) volume := by simpa using hA
  have hB₁' : MemLp B₁ (ENNReal.ofReal 2) volume := by simpa using hB₁
  have hBᵢ' : MemLp Bᵢ (ENNReal.ofReal 2) volume := by simpa using hBᵢ
  have ha := smooth_bounded_Lp (by norm_num : (1 : ℝ) ≤ 6) hA' hρ hc
  have hb := smooth_bounded_Lp (by norm_num : (1 : ℝ) ≤ 2) hB₁'
    (contDiff_directionalKernel hρ 1) (hasCompactSupport_directionalKernel hc 1)
  have hi := smooth_bounded_Lp (by norm_num : (1 : ℝ) ≤ 2) hBᵢ'
    (contDiff_directionalKernel hρ Complex.I) (hasCompactSupport_directionalKernel hc Complex.I)
  have hbound : Bornology.IsBounded (range (residual ρ A B₁ Bᵢ)) := by
    obtain ⟨a, hna⟩ := ha.2.2.2.2.exists_norm_le
    obtain ⟨b, hnb⟩ := hb.2.2.2.2.exists_norm_le
    obtain ⟨c, hnc⟩ := hi.2.2.2.2.exists_norm_le
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨a + b + c, ?_⟩
    rintro _ ⟨x, rfl⟩
    unfold residual
    exact ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
      (by linarith [hna _ (mem_range_self x), hnb _ (mem_range_self x), hnc _ (mem_range_self x)])
  refine ⟨(ha.2.1.sub hb.2.1).sub hi.2.1, hbound, ?_, ?_, ?_⟩
  · simpa only [ENNReal.ofReal_ofNat] using ha.2.2.1
  · change MemLp (-convolve (directionalKernel ρ 1) B₁ -
      convolve (directionalKernel ρ Complex.I) Bᵢ) 2 volume
    simpa only [ENNReal.ofReal_ofNat] using hb.2.2.1.neg.sub hi.2.2.1
  · intro x
    unfold residual
    abel

/-- The smoothing and decay hypotheses needed by classical rigidity are
derived from the actual Lp data. Actual div/curl identities remain explicit. -/
theorem eq_zero_of_div_curl {ρ : Plane → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hc : HasCompactSupport ρ)
    {A B₁ Bᵢ : Plane → Plane} (hA : MemLp A 6 volume)
    (hB₁ : MemLp B₁ 2 volume) (hBᵢ : MemLp Bᵢ 2 volume)
    (hdiv : ∀ x, LinearMap.trace ℝ Plane (fderiv ℝ (residual ρ A B₁ Bᵢ) x).toLinearMap = 0)
    (hcurl : ∀ x, PlanarConvection.curlMap (fderiv ℝ (residual ρ A B₁ Bᵢ) x) = 0) :
    residual ρ A B₁ Bᵢ = 0 := by
  obtain ⟨hsmooth, hbounded, h6, h2, heq⟩ := properties hρ hc hA hB₁ hBᵢ
  exact PlanarDivCurl.eq_zero_of_bounded_lp_sum
    (hsmooth.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))) hdiv hcurl hbounded
    (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num) h6 h2 (Eventually.of_forall heq)

end EulerLean.Euler.SmoothedResidual
