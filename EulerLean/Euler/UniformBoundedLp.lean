import EulerLean.Euler.RelativeWorkBound
import EulerLean.Euler.CanonicalWeakGradient
import EulerLean.Euler.RegularFlowStrongTransport
noncomputable section
namespace EulerLean.Euler.UniformBoundedLp
open Set Filter MeasureTheory
open scoped Topology ENNReal

def bound (f:Plane→ℝ):ℝ:=1+(eLpNorm f 1 volume).toReal+(eLpNorm f ⊤ volume).toReal

lemma bound_pos (f:Plane→ℝ):0<bound f:=by unfold bound;positivity

theorem norm_le {f:Plane→ℝ} (h1:MemLp f 1 volume) (hT:MemLp f ⊤ volume)
    {q:ℝ} (hq:1≤q):
    MemLp f (ENNReal.ofReal q) volume ∧ (eLpNorm f (ENNReal.ofReal q) volume).toReal≤bound f:=by
  let M:=bound f
  have hM:0<M:=bound_pos f
  have hq0:0<q:=lt_of_lt_of_le zero_lt_one hq
  have hm:=Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hT hq
  have hp:Integrable (fun x:Plane=>‖f x‖^q) volume:=by
    have hh:=hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hq0.le] using hh
  have hMajor:=((memLp_one_iff_integrable.mp h1).norm).const_mul (M^(q-1))
  have hN:(eLpNorm f 1 volume).toReal≤M:=by dsimp only [M,bound];linarith [ENNReal.toReal_nonneg (a:=eLpNorm f ⊤ volume)]
  have hT':(eLpNorm f ⊤ volume).toReal≤M:=by dsimp only [M,bound];linarith [ENNReal.toReal_nonneg (a:=eLpNorm f 1 volume)]
  have hpoint:∀ᵐx∂(volume:Measure Plane),‖f x‖^q≤M^(q-1)*‖f x‖:=by
    filter_upwards [norm_ae_le_eLpNorm_top_toReal hT] with x hx
    by_cases hz:‖f x‖=0
    · rw [hz,Real.zero_rpow hq0.ne',mul_zero]
    · have hpos:0<‖f x‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      calc
        _ = ‖f x‖^(q-1)*‖f x‖:=by rw [←Real.rpow_add_one hpos.ne'];congr 1;ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) (hx.trans hT') (sub_nonneg.mpr hq)) (norm_nonneg _)
  have hInt:(∫x:Plane,‖f x‖^q)≤M^q:=by
    have hh:=integral_mono_ae hp hMajor hpoint
    rw [integral_const_mul,integral_norm_vorticity_eq_eLpNorm_one_toReal h1] at hh
    calc
      _ ≤ M^(q-1)*(eLpNorm f 1 volume).toReal:=hh
      _ ≤ M^(q-1)*M:=mul_le_mul_of_nonneg_left hN (Real.rpow_nonneg hM.le _)
      _ = M^q:=by rw [←Real.rpow_add_one hM.ne'];congr 1;ring
  refine ⟨hm,?_⟩
  have he:=MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hm
  rw [he,ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun x=>Real.rpow_nonneg (norm_nonneg _) _)) _)]
  simp only [ENNReal.toReal_ofReal hq0.le]
  have hh:=Real.rpow_le_rpow (integral_nonneg (fun x:Plane=>Real.rpow_nonneg (norm_nonneg (f x)) q)) hInt (inv_nonneg.mpr hq0.le)
  rw [←Real.rpow_mul hM.le,mul_inv_cancel₀ hq0.ne',Real.rpow_one] at hh
  exact hh


theorem norm_le_general {E:Type*} [NormedAddCommGroup E] {f:Plane→E}
    (h1:MemLp f 1 volume) (hT:MemLp f ⊤ volume) {q:ℝ} (hq:1≤q):
    MemLp f (ENNReal.ofReal q) volume ∧
      (eLpNorm f (ENNReal.ofReal q) volume).toReal≤bound (fun x=>‖f x‖):=by
  have hh:=norm_le h1.norm hT.norm hq
  exact ⟨(memLp_norm_iff h1.aestronglyMeasurable).mp hh.1,by simpa only [eLpNorm_norm] using hh.2⟩

theorem canonical_gradient_bound {ω:Plane→ℝ} (h1:MemLp ω 1 volume) (hT:MemLp ω ⊤ volume):
    let h2 : MemLp ω 2 volume := by simpa only [ENNReal.ofReal_ofNat] using Flow.RegularFlowStrongTransport.memLp_of_one_top h1 hT (by norm_num : (1:ℝ)≤2)
    ∀q:ℝ,3≤q→
      MemLp (RieszGradientL2.applyFunction h2:Plane→Plane→L[ℝ]Plane) (ENNReal.ofReal q) volume ∧
      (eLpNorm (RieszGradientL2.applyFunction h2:Plane→Plane→L[ℝ]Plane) (ENNReal.ofReal q) volume).toReal≤
        (RieszLpBounds.largeQConstant*bound ω)*q:=by
  dsimp only
  intro q hq
  have hω:=norm_le h1 hT (by linarith : 1≤q)
  have hJ:=CanonicalWeakGradient.canonical_weak_jacobian_linear_bound hq h1 hω.1
  refine ⟨hJ.2.1,?_⟩
  calc
    _ ≤ RieszLpBounds.largeQConstant*q*(eLpNorm ω (ENNReal.ofReal q) volume).toReal:=hJ.2.2
    _ ≤ RieszLpBounds.largeQConstant*q*bound ω:=
      mul_le_mul_of_nonneg_left hω.2 (mul_nonneg RieszLpBounds.largeQConstant_pos.le (by linarith))
    _ = _:=by ring

end EulerLean.Euler.UniformBoundedLp
