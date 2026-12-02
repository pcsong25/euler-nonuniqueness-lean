import EulerLean.Patch.ExteriorGradientSelfInteraction

/-!
# Genuine off-source material-gradient rate bounds

Source: Lemma 4.2, PDF pp.31--32, before the hierarchy summation (4.3).
The original physical velocity is decomposed on ACTIVE source labels as
u=K*omega+w. Only the nonself difference |b-w| is bounded. Genuine
integrability of its full operator row follows from the source pole gap
and L1 density, before the integral is split. The singular self row uses
the proved antisymmetric double-kernel cancellation and its genuine L1.

The actual original material row uses fderiv(fderiv K), with the source
sign b-u. Its integral is the nonself integral MINUS the self integral.
The full operator bound is 2*B*TV/d^3+3*TV^2/d^4. Bounded real-linear
evaluation then gives the same bound times |L|*|v| for every scalar test;
its row is proved integrable before moving evaluation through integration.

The density may be signed. Its L-infinity VALUE, physical patch radius
and boundary self speed never enter the estimate. The supplied velocity
decomposition and active nonself speed difference are spatial data, not
an assumed material derivative or budget. This is a fixed-time estimate;
actual temporal FTC is provided separately by OffSourceGradientTransport.
No joint spacetime smoothness, time derivative or PDE producer is claimed.
-/

noncomputable section
namespace EulerLean.Patch.ExteriorMaterialRate
open Set Filter MeasureTheory Euler KernelSecondOperator KernelSecondDifference
open scoped ENNReal

/-- The source-nonself part, before integrating. -/
def exteriorDensity (ω : Plane → ℝ) (x b : Plane) (w : Plane → Plane) (y : Plane) : Plane →L[ℝ] Plane :=
  ω y • secondOperator (x-y) (b-w y)

/-- The original physical material-gradient row. -/
def materialDensity (ω : Plane → ℝ) (x b : Plane) (u : Plane → Plane) (y : Plane) : Plane →L[ℝ] Plane :=
  ω y • (fderiv ℝ (fderiv ℝ kernel) (x-y)) (b-u y)

/-- An arbitrary real scalar test of the original material row. -/
def scalarDensity (L : Plane →L[ℝ] ℝ) (v : Plane) (ω : Plane → ℝ)
    (x b : Plane) (u : Plane → Plane) (y : Plane) : ℝ :=
  ω y * L ((fderiv ℝ (fderiv ℝ kernel) (x-y)) (b-u y) v)

theorem exterior_bound {ω : Plane → ℝ} {x b : Plane} {w : Plane → Plane} {d B : ℝ}
    (h1 : MemLp ω 1 volume) (hw : AEStronglyMeasurable w volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖b-w y‖ ≤ B) :
    Integrable (exteriorDensity ω x b w) volume ∧
      ‖∫ y, exteriorDensity ω x b w y‖ ≤ (2*B/d^3)*(∫ y, ‖ω y‖) := by
  have hA : AEStronglyMeasurable (fun y : Plane => secondOperator (x-y)) volume :=
    (measurable_secondOperator.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hApply : Continuous (fun p : (Plane →L[ℝ] (Plane →L[ℝ] Plane)) × Plane => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hmeas : AEStronglyMeasurable (exteriorDensity ω x b w) volume :=
    h1.aestronglyMeasurable.smul
      (hApply.comp_aestronglyMeasurable (hA.prodMk (aestronglyMeasurable_const.sub hw)))
  have hbound : ∀ᵐ y ∂(volume : Measure Plane),
      ‖exteriorDensity ω x b w y‖ ≤ (2*B/d^3)*‖ω y‖ := by
    filter_upwards [hgap,hrel] with y hy hb
    by_cases hz : ω y = 0
    · have hzero : exteriorDensity ω x b w y = 0 := by
        ext v
        simp [exteriorDensity,hz]
      simp only [hzero,hz,norm_zero,mul_zero,le_refl]
    · have hD : ‖secondOperator (x-y)‖ ≤ 2/d^3 :=
        (norm_secondOperator_le _).trans (by gcongr; exact hy hz)
      calc
        _ = ‖ω y‖*‖secondOperator (x-y) (b-w y)‖ := norm_smul _ _
        _ ≤ ‖ω y‖*(‖secondOperator (x-y)‖*‖b-w y‖) := by
          exact mul_le_mul_of_nonneg_left ((secondOperator (x-y)).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖ω y‖*((2/d^3)*B) := mul_le_mul_of_nonneg_left
          (mul_le_mul hD (hb hz) (norm_nonneg _) (by positivity)) (norm_nonneg _)
        _ = _ := by ring
  have hmajor := (memLp_one_iff_integrable.mp h1).norm.const_mul (2*B/d^3)
  have hi := hmajor.mono' hmeas hbound
  refine ⟨hi, (norm_integral_le_integral_norm _).trans ?_⟩
  exact (integral_mono_ae hi.norm hmajor hbound).trans_eq (integral_const_mul _ _)

theorem material_split_bound {ω : Plane → ℝ} {x b : Plane} {u w : Plane → Plane} {d B : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    (hw : AEStronglyMeasurable w volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖b-w y‖ ≤ B)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → u y = canonicalVelocity ω y+w y) :
    Integrable (materialDensity ω x b u) volume ∧
      (∫ y, materialDensity ω x b u y) = (∫ y, exteriorDensity ω x b w y)-
        ∫ y, ExteriorGradientSelfInteraction.selfDensity ω x y ∧
      ‖∫ y, materialDensity ω x b u y‖ ≤
        2*B*(∫ y, ‖ω y‖)/d^3+3*(∫ y, ‖ω y‖)^2/d^4 := by
  have he := exterior_bound h1 hw hd hgap hrel
  have hs := ExteriorGradientSelfInteraction.norm_integral_self_le h1 hTop hd hgap
  have hsplit : materialDensity ω x b u =ᵐ[volume]
      (fun y => exteriorDensity ω x b w y-ExteriorGradientSelfInteraction.selfDensity ω x y) := by
    filter_upwards [hgap,hfield] with y hy hu
    by_cases hz : ω y = 0
    · ext v
      simp [materialDensity,exteriorDensity,ExteriorGradientSelfInteraction.selfDensity,hz]
    · change ω y • ((fderiv ℝ (fderiv ℝ kernel) (x-y)) (b-u y)) =
        ω y • (secondOperator (x-y) (b-w y))-ω y • (secondOperator (x-y) (canonicalVelocity ω y))
      rw [fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz))),hu hz,
        show b-(canonicalVelocity ω y+w y)=(b-w y)-canonicalVelocity ω y by abel,
        map_sub,smul_sub]
  have hi : Integrable (materialDensity ω x b u) volume := (he.1.sub' hs.1).congr hsplit.symm
  have hEq : (∫ y, materialDensity ω x b u y) = (∫ y, exteriorDensity ω x b w y)-
      ∫ y, ExteriorGradientSelfInteraction.selfDensity ω x y := by
    rw [integral_congr_ae hsplit,integral_sub he.1 hs.1]
  refine ⟨hi,hEq, ?_⟩
  rw [hEq]
  exact (norm_sub_le _ _).trans ((add_le_add he.2 hs.2).trans_eq (by ring))

theorem scalar_material_bound (L : Plane →L[ℝ] ℝ) (v : Plane)
    {ω : Plane → ℝ} {x b : Plane} {u w : Plane → Plane} {d B : ℝ}
    (h1 : MemLp ω 1 volume) (hTop : MemLp ω ⊤ volume)
    (hw : AEStronglyMeasurable w volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hrel : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖b-w y‖ ≤ B)
    (hfield : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → u y = canonicalVelocity ω y+w y) :
    Integrable (scalarDensity L v ω x b u) volume ∧
      (∫ y, scalarDensity L v ω x b u y) = L ((∫ y, materialDensity ω x b u y) v) ∧
      ‖∫ y, scalarDensity L v ω x b u y‖ ≤ ‖L‖*‖v‖*
        (2*B*(∫ y, ‖ω y‖)/d^3+3*(∫ y, ‖ω y‖)^2/d^4) := by
  have hm := material_split_bound h1 hTop hw hd hgap hrel hfield
  let ev : (Plane →L[ℝ] Plane) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.apply ℝ Plane v)
  have he : (fun y => ev (materialDensity ω x b u y)) = scalarDensity L v ω x b u := by
    funext y
    simp only [ev,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply,
      materialDensity,scalarDensity,map_smul,smul_eq_mul]
  have hi : Integrable (scalarDensity L v ω x b u) volume := by
    rw [← he]
    exact ev.integrable_comp hm.1
  have hEq : (∫ y, scalarDensity L v ω x b u y) = L ((∫ y, materialDensity ω x b u y) v) := by
    rw [← he,ev.integral_comp_comm hm.1]
    rfl
  refine ⟨hi,hEq, ?_⟩
  rw [hEq]
  calc
    _ ≤ ‖L‖*‖(∫ y, materialDensity ω x b u y) v‖ := L.le_opNorm _
    _ ≤ ‖L‖*(‖∫ y, materialDensity ω x b u y‖*‖v‖) :=
      mul_le_mul_of_nonneg_left ((∫ y, materialDensity ω x b u y).le_opNorm v) (norm_nonneg _)
    _ ≤ ‖L‖*((2*B*(∫ y, ‖ω y‖)/d^3+3*(∫ y, ‖ω y‖)^2/d^4)*‖v‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm.2.2 (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end EulerLean.Patch.ExteriorMaterialRate
