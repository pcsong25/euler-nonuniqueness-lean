import EulerLean.Patch.ExteriorMaterialAnalytic
import EulerLean.Euler.OffSourceKernelSecondDerivative
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Genuine affine correction of a frozen material-integral direction

Source PDF p.32, replacing the nonself point velocity by the actual
centroid velocity in (4.5). Integrable omega and its ACTUAL weighted
velocity give genuine original D2K material rows for both frozen spatial
directions. Dominated off-source differentiation and bounded evaluation
identify the correction row with the ACTUAL canonical Hessian. Only
then is the integral split into the old direction plus that correction.

A primary all-order calculus estimate bounds the spatial m-th derivative
of Hessian(f)[delta] by |delta| times the actual (m+2)-th derivative of f.
Neither a tensor jet nor any derivative norm is an input to this calculus.
The direction values are constant in SPACE. This generic leaf leaves its
weighted integrability to actual finite-source Fubini in the consumer;
it does not assert a centroid ODE, material-time identity or full (4.5).
-/

noncomputable section
namespace EulerLean.Patch.MaterialDirectionCorrection
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open ExteriorMaterialRate

theorem integrable_material {ω:Plane→ℝ} {u:Plane→Plane}
    (hω:Integrable ω volume) (hωu:Integrable (fun y=>ω y • u y) volume)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖) (v:Plane):
    Integrable (materialDensity ω x v u) volume:=by
  have hZ:Integrable (fun y=>ω y • (v-u y)) volume:=by
    apply ((hω.smul_const v).sub hωu).congr
    exact Eventually.of_forall (fun y=>(smul_sub (ω y) v (u y)).symm)
  have hOp:AEStronglyMeasurable (fun y:Plane=>secondOperator (x-y)) volume:=
    (measurable_secondOperator.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hApply:Continuous (fun p:(Plane→L[ℝ](Plane→L[ℝ]Plane))×Plane=>p.1 p.2):=
    continuous_fst.clm_apply continuous_snd
  have hMeas:=hApply.comp_aestronglyMeasurable (hOp.prodMk hZ.aestronglyMeasurable)
  have hBound:∀ᵐy ∂(volume:Measure Plane),
      ‖secondOperator (x-y) (ω y • (v-u y))‖≤(2/d^3)*‖ω y • (v-u y)‖:=by
    filter_upwards [hgap] with y hy
    by_cases hz:ω y=0
    · simp only [hz,zero_smul,map_zero,norm_zero,mul_zero,le_refl]
    · exact ((secondOperator (x-y)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((norm_secondOperator_le _).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hd.le (hy hz) 3))) (norm_nonneg _))
  have hi:=((hZ.norm).const_mul (2/d^3)).mono' hMeas hBound
  apply hi.congr
  filter_upwards [hgap] with y hy
  by_cases hz:ω y=0
  · ext a
    simp [materialDensity,hz]
  · rw [materialDensity,KernelSecondDifference.fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz))),map_smul]

theorem direction_row {ω:Plane→ℝ} (hω:Integrable ω volume) {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖) (v:Plane):
    Integrable (fun y:Plane=>ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) v) volume ∧
      (∫y:Plane,ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) v)=
        fderiv ℝ (fderiv ℝ (canonicalVelocity ω)) x v:=by
  have hh:=OffSourceKernelSecondDerivative.hasFDerivAt_fderiv hω aemeasurable_id hd hgap
  simp only [id_eq] at hh
  let L:(Plane→L[ℝ]Plane)→L[ℝ](Plane→L[ℝ]Plane):=
    antiLinearMap.comp (ContinuousLinearMap.apply ℝ Plane v)
  have hRow:(fun y:Plane=>L (ω y • antiLinear (2*Complex.I/(star (x-y))^3)))=ᵐ[volume]
      fun y:Plane=>ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) v:=by
    filter_upwards [hgap] with y hy
    by_cases hz:ω y=0
    · ext a
      simp [hz,L]
    · rw [KernelSecondDifference.fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz))),map_smul]
      rfl
  have hi:=(L.integrable_comp hh.1).congr hRow
  refine ⟨hi,?_⟩
  rw [←integral_congr_ae hRow,L.integral_comp_comm hh.1]
  have hD:fderiv ℝ (fderiv ℝ (canonicalVelocity ω)) x=
      antiLinearMap.comp (∫y:Plane,ω y • antiLinear (2*Complex.I/(star (x-y))^3)):=hh.2.fderiv
  rw [hD]
  rfl

theorem material_change {ω:Plane→ℝ} {u:Plane→Plane}
    (hω:Integrable ω volume) (hωu:Integrable (fun y=>ω y • u y) volume)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖) (v w:Plane):
    Integrable (materialDensity ω x v u) volume ∧
      Integrable (materialDensity ω x w u) volume ∧
      Integrable (fun y:Plane=>ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-w)) volume ∧
      ExteriorMaterialAnalytic.field ω v u x=ExteriorMaterialAnalytic.field ω w u x+
        fderiv ℝ (fderiv ℝ (canonicalVelocity ω)) x (v-w):=by
  have hv:=integrable_material hω hωu hd hgap v
  have hw:=integrable_material hω hωu hd hgap w
  have hDir:=direction_row hω hd hgap (v-w)
  have hEq:materialDensity ω x v u=fun y=>materialDensity ω x w u y+
      ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-w):=by
    funext y
    ext a
    simp only [materialDensity,add_apply,smul_apply]
    rw [show v-u y=(w-u y)+(v-w) by abel,map_add,add_apply,smul_add]
  refine ⟨hv,hw,hDir.1,?_⟩
  change (∫y,materialDensity ω x v u y)=(∫y,materialDensity ω x w u y)+_
  rw [hEq,integral_add hw hDir.1,hDir.2]

theorem smooth_material {ω:Plane→ℝ} {u:Plane→Plane}
    (hω:Integrable ω volume) (hωu:Integrable (fun y=>ω y • u y) volume)
    {x:Plane} {d:ℝ} (hd:0<d)
    (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖) (v:Plane):
    Integrable (materialDensity ω x v u) volume ∧
      ContDiffAt ℝ (⊤:ℕ∞) (ExteriorMaterialAnalytic.field ω v u) x:=by
  have hZ:Integrable (fun y=>ω y • (v-u y)) volume:=by
    apply ((hω.smul_const v).sub hωu).congr
    exact Eventually.of_forall (fun y=>(smul_sub (ω y) v (u y)).symm)
  let f (y:Plane):=(-2*Complex.I)*(ω y • (v-u y))
  have hf:Integrable f volume:=hZ.const_mul _
  have hfgap:∀ᵐy ∂(volume:Measure Plane),f y≠0→d≤‖x-y‖:=
    hgap.mono (fun y hy hn=>hy (fun hh=>hn (by simp [f,hh])))
  have hAnalytic:=ReciprocalCubeIntegral.analyticOnNhd_ball hf aemeasurable_id hd hfgap
  have hRep (z:Plane) (hz:z∈Metric.ball x (d/2)):
      ExteriorMaterialAnalytic.field ω v u z=
        ExteriorMaterialAnalytic.conjugateOperator (ExteriorMaterialAnalytic.coefficient ω v u z):=by
    have hz':‖x-z‖<d/2:=by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
    have hNear:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d/2≤‖z-y‖:=by
      filter_upwards [hgap] with y hy hn
      linarith [norm_sub_le_norm_sub_add_norm_sub x z y,hy hn]
    have hProxy:∀ᵐy ∂(volume:Measure Plane),f y≠0→d/2≤‖z-y‖:=
      hNear.mono (fun y hy hn=>hy (fun hh=>hn (by simp [f,hh])))
    have hi:=(ReciprocalCubeIntegral.hasDerivAt_integral hf aemeasurable_id (half_pos hd) hProxy).1
    change Integrable (fun y:Plane=>f y/(z-y)^3) volume at hi
    have hRow:(fun y:Plane=>ExteriorMaterialAnalytic.conjugateOperator (f y/(z-y)^3))=ᵐ[volume]
        materialDensity ω z v u:=by
      filter_upwards [hNear] with y hy
      by_cases he:ω y=0
      · ext a
        simp [f,he,materialDensity]
      · rw [materialDensity,KernelSecondDifference.fderiv_fderiv_kernel (norm_pos_iff.mp ((half_pos hd).trans_le (hy he)))]
        ext a
        simp [ExteriorMaterialAnalytic.conjugateOperator,f,secondOperator_apply,antiLinear_apply,Complex.real_smul]
        norm_num only [map_ofNat]
        ring
    rw [ExteriorMaterialAnalytic.field,←integral_congr_ae hRow,
      ExteriorMaterialAnalytic.conjugateOperator.integral_comp_comm hi]
    rfl
  have hself:x∈Metric.ball x (d/2):=Metric.mem_ball_self (half_pos hd)
  have hCoeff:ContDiffAt ℝ (⊤:ℕ∞) (ExteriorMaterialAnalytic.coefficient ω v u) x:=
    ((hAnalytic x hself).contDiffAt).restrict_scalars ℝ
  refine ⟨integrable_material hω hωu hd hgap v,?_⟩
  exact (ExteriorMaterialAnalytic.conjugateOperator.contDiff.contDiffAt.comp x hCoeff).congr_of_eventuallyEq
    ((Metric.eventually_nhds_iff_ball).mpr ⟨d/2,half_pos hd,fun z hz=>hRep z hz⟩)

theorem hessian_direction_bound {f:Plane→Plane} {x:Plane}
    (hf:ContDiffAt ℝ (⊤:ℕ∞) f x) (v:Plane) (m:ℕ):
    ContDiffAt ℝ (⊤:ℕ∞) (fun z=>fderiv ℝ (fderiv ℝ f) z v) x ∧
      ‖iteratedFDeriv ℝ m (fun z=>fderiv ℝ (fderiv ℝ f) z v) x‖≤
        ‖v‖*‖iteratedFDeriv ℝ (m+2) f x‖:=by
  have hD:=hf.fderiv_right (m:=(⊤:ℕ∞)) (by simp)
  have hDD:=hD.fderiv_right (m:=(⊤:ℕ∞)) (by simp)
  have hm:(m:WithTop ℕ∞)≤(⊤:ℕ∞):=by exact_mod_cast (show (m:ℕ∞)≤⊤ from le_top)
  refine ⟨hDD.clm_apply contDiffAt_const,?_⟩
  have hh:=norm_iteratedFDeriv_clm_apply_const (c:=v) hDD hm
  rw [norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv] at hh
  exact hh

end EulerLean.Patch.MaterialDirectionCorrection
