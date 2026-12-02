import EulerLean.Patch.ExteriorMaterialRate

/-!
# A genuine distance-weighted exterior material row

Source PDF p.32, the same-index companion prerequisite of (4.5).
The nonself difference is bounded by B+A*|x-y| on active source labels.
Before any integral identity, actual D2K decay supplies genuine L1 and
2*B*TV/d^3+2*A*TV/d^2. The source shear term therefore loses only two
powers of the pole gap; it is not replaced by a coarse configuration
diameter or an assumed core-speed bound.

The actual full material row is then split into this exterior row MINUS
the proved singular self integral. Its antisymmetrized cost is 3*TV^2/d^4.
The direction v is fixed in space; signs and the ORIGINAL physical kernel
normalization are retained. The density-height value is absent.

This is a generic fixed-time integral lemma. Its active relative bound
and decomposition remain honest intermediate hypotheses, to be derived
from actual companion geometry in the source application. It is not a
material time derivative, all-order bound or complete (4.5) producer.
-/

noncomputable section
namespace EulerLean.Patch.DistanceWeightedMaterialRate
open Set Filter MeasureTheory Euler KernelSecondOperator KernelSecondDifference
open ExteriorMaterialRate
open scoped ENNReal

theorem exterior_bound {ω:Plane→ℝ} {x v:Plane} {w:Plane→Plane} {d B A:ℝ}
    (h1:MemLp ω 1 volume) (hw:AEStronglyMeasurable w volume) (hd:0<d)
    (hB:0≤B) (hA:0≤A)
    (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖)
    (hrel:∀ᵐy ∂(volume:Measure Plane),ω y≠0→‖v-w y‖≤B+A*‖x-y‖):
    Integrable (exteriorDensity ω x v w) volume ∧
      ‖∫y,exteriorDensity ω x v w y‖≤(2*B/d^3+2*A/d^2)*(∫y,‖ω y‖):=by
  have hmeas:AEStronglyMeasurable (exteriorDensity ω x v w) volume:=by
    have hOp:AEStronglyMeasurable (fun y:Plane=>secondOperator (x-y)) volume:=
      (measurable_secondOperator.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    have hApply:Continuous (fun p:(Plane→L[ℝ](Plane→L[ℝ]Plane))×Plane=>p.1 p.2):=
      continuous_fst.clm_apply continuous_snd
    exact h1.aestronglyMeasurable.smul
      (hApply.comp_aestronglyMeasurable (hOp.prodMk (aestronglyMeasurable_const.sub hw)))
  have hbound:∀ᵐy ∂(volume:Measure Plane),
      ‖exteriorDensity ω x v w y‖≤(2*B/d^3+2*A/d^2)*‖ω y‖:=by
    filter_upwards [hgap,hrel] with y hy hb
    by_cases hz:ω y=0
    · have hzero:exteriorDensity ω x v w y=0:=by
        ext a
        simp [exteriorDensity,hz]
      simp only [hzero,hz,norm_zero,mul_zero,le_refl]
    have hr:0<‖x-y‖:=hd.trans_le (hy hz)
    have hB':2*B/‖x-y‖^3≤2*B/d^3:=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hd.le (hy hz) 3)
    have hA':2*A/‖x-y‖^2≤2*A/d^2:=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hd.le (hy hz) 2)
    calc
      _=‖ω y‖*‖secondOperator (x-y) (v-w y)‖:=norm_smul _ _
      _≤‖ω y‖*(‖secondOperator (x-y)‖*‖v-w y‖):=
        mul_le_mul_of_nonneg_left ((secondOperator (x-y)).le_opNorm _) (norm_nonneg _)
      _≤‖ω y‖*((2/‖x-y‖^3)*(B+A*‖x-y‖)):=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (norm_secondOperator_le _) (hb hz) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _=‖ω y‖*(2*B/‖x-y‖^3+2*A/‖x-y‖^2):=by field_simp
      _≤‖ω y‖*(2*B/d^3+2*A/d^2):=mul_le_mul_of_nonneg_left (add_le_add hB' hA') (norm_nonneg _)
      _=_:=mul_comm _ _
  have hmajor:=((memLp_one_iff_integrable.mp h1).norm).const_mul (2*B/d^3+2*A/d^2)
  have hi:=hmajor.mono' hmeas hbound
  refine ⟨hi,(norm_integral_le_integral_norm _).trans ?_⟩
  exact (integral_mono_ae hi.norm hmajor hbound).trans_eq (integral_const_mul _ _)

theorem material_split_bound {ω:Plane→ℝ} {x v:Plane} {u w:Plane→Plane} {d B A:ℝ}
    (h1:MemLp ω 1 volume) (hTop:MemLp ω ⊤ volume)
    (hw:AEStronglyMeasurable w volume) (hd:0<d) (hB:0≤B) (hA:0≤A)
    (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖)
    (hrel:∀ᵐy ∂(volume:Measure Plane),ω y≠0→‖v-w y‖≤B+A*‖x-y‖)
    (hfield:∀ᵐy ∂(volume:Measure Plane),ω y≠0→u y=canonicalVelocity ω y+w y):
    Integrable (materialDensity ω x v u) volume ∧
      (∫y,materialDensity ω x v u y)=(∫y,exteriorDensity ω x v w y)-
        ∫y,ExteriorGradientSelfInteraction.selfDensity ω x y ∧
      ‖∫y,materialDensity ω x v u y‖≤
        2*B*(∫y,‖ω y‖)/d^3+2*A*(∫y,‖ω y‖)/d^2+3*(∫y,‖ω y‖)^2/d^4:=by
  have he:=exterior_bound h1 hw hd hB hA hgap hrel
  have hs:=ExteriorGradientSelfInteraction.norm_integral_self_le h1 hTop hd hgap
  have hsplit:materialDensity ω x v u=ᵐ[volume]
      (fun y=>exteriorDensity ω x v w y-ExteriorGradientSelfInteraction.selfDensity ω x y):=by
    filter_upwards [hgap,hfield] with y hy hu
    by_cases hz:ω y=0
    · ext a
      simp [materialDensity,exteriorDensity,ExteriorGradientSelfInteraction.selfDensity,hz]
    · change ω y • ((fderiv ℝ (fderiv ℝ kernel) (x-y)) (v-u y))=
        ω y • (secondOperator (x-y) (v-w y))-ω y • (secondOperator (x-y) (canonicalVelocity ω y))
      rw [fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz))),hu hz,
        show v-(canonicalVelocity ω y+w y)=(v-w y)-canonicalVelocity ω y by abel,map_sub,smul_sub]
  have hi:Integrable (materialDensity ω x v u) volume:=(he.1.sub' hs.1).congr hsplit.symm
  have hEq:(∫y,materialDensity ω x v u y)=(∫y,exteriorDensity ω x v w y)-
      ∫y,ExteriorGradientSelfInteraction.selfDensity ω x y:=by
    rw [integral_congr_ae hsplit,integral_sub he.1 hs.1]
  refine ⟨hi,hEq,?_⟩
  rw [hEq]
  exact (norm_sub_le _ _).trans ((add_le_add he.2 hs.2).trans_eq (by ring))

end EulerLean.Patch.DistanceWeightedMaterialRate
