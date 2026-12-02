import EulerLean.Patch.HierarchyExteriorGradient

/-!
# Actual component speeds away from a source

Source: PDF pages 31--32, the nonself velocity split in (4.3).
The original canonical row is integrable before its norm is bounded.
An active-source gap and actual nonnegative unit mass give 1/d, with no
peak-density norm. The finite component corollary retains arbitrary
subsets of the four signed patches, as required for companion pairs.
These are spatial ingredients; stage geometry and material time
differentiation are separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.SeparatedCanonicalSpeed
open Set MeasureTheory Euler

theorem bound {μ:Plane→ℝ} (hμ:Integrable μ volume)
    (hpos:∀ᵐy ∂(volume:Measure Plane),0≤μ y) (hmass:(∫y:Plane,μ y)=1)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),μ y≠0→d≤‖x-y‖):
    Integrable (fun y:Plane=>μ y • kernel (x-y)) volume ∧
      ‖canonicalVelocity μ x‖≤d⁻¹:=by
  have hI:=(HierarchyExteriorGradient.canonical_gradient_bound hμ hpos hmass hd hgap).1
  have hmajor:=hμ.mul_const d⁻¹
  have hb:∀ᵐy ∂(volume:Measure Plane),‖μ y • kernel (x-y)‖≤μ y*d⁻¹:=by
    filter_upwards [hpos,hgap] with y hypos hygap
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hypos,norm_kernel]
    by_cases hz:μ y=0
    · simp only [hz,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left
        ((inv_le_inv₀ (hd.trans_le (hygap hz)) hd).mpr (hygap hz)) hypos
  refine ⟨hI,?_⟩
  calc
    ‖canonicalVelocity μ x‖≤∫y:Plane,‖μ y • kernel (x-y)‖:=norm_integral_le_integral_norm _
    _≤∫y:Plane,μ y*d⁻¹:=integral_mono_ae hI.norm hmajor hb
    _=d⁻¹:=by rw [integral_mul_const,hmass,one_mul]

theorem four_component_bound (s:Finset (Fin 4)) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:Fin 4→Plane→ℝ) {Γ d:ℝ} (hΓ:0≤Γ) (hd:0<d) (x:Plane)
    (hμ:∀j∈s,Integrable (μ j) volume)
    (hpos:∀j∈s,∀ᵐy ∂(volume:Measure Plane),0≤μ j y)
    (hmass:∀j∈s,(∫y:Plane,μ j y)=1)
    (hgap:∀j∈s,∀ᵐy ∂(volume:Measure Plane),μ j y≠0→d≤‖x-y‖):
    (∀j∈s,Integrable (fun y:Plane=>μ j y • kernel (x-y)) volume) ∧
      ‖∑j∈s,(Γ*ε j) • canonicalVelocity (μ j) x‖≤4*Γ/d:=by
  have hp (j:Fin 4) (hj:j∈s):=bound (hμ j hj) (hpos j hj) (hmass j hj) hd (hgap j hj)
  have hc:s.card≤4:=by simpa using Finset.card_le_card (Finset.subset_univ s)
  refine ⟨fun j hj=>(hp j hj).1,?_⟩
  calc
    _≤∑j∈s,‖(Γ*ε j) • canonicalVelocity (μ j) x‖:=norm_sum_le _ _
    _≤∑_j∈s,Γ*d⁻¹:=by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hΓ,hε j,mul_one]
      exact mul_le_mul_of_nonneg_left (hp j hj).2 hΓ
    _=(s.card:ℝ)*(Γ*d⁻¹):=by simp only [Finset.sum_const,nsmul_eq_mul]
    _≤4*(Γ*d⁻¹):=mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg hΓ (inv_nonneg.mpr hd.le))
    _=4*Γ/d:=by rw [div_eq_mul_inv];ring

end EulerLean.Patch.SeparatedCanonicalSpeed
