import EulerLean.Patch.OffSourceGradientTransport
import EulerLean.Patch.ExteriorMaterialRate
import EulerLean.Euler.OffSourceKernelIntegral

/-!
# Concrete plane-operator coordinates and genuine material rows

Source: the operator-valued exact-transport formula on PDF p.31.
The actual real plane operator is recovered from its two complex columns
using a bounded real-linear map. A compact active off-pole tube gives a
TRUE uniform positive pole gap, including the empty-tube case.

For an integrable signed density and an actually measurable bounded
velocity, the ORIGINAL D^2K material row is genuinely integrable. Only a
finite qualitative speed is used here; the sharper source bound is proved
separately by antisymmetrization. Bounded scalar evaluation commutes with
an operator integral only after its genuine integrability is supplied.
These helpers do not assume or assert operator time derivatives.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceGradientOperatorRows
open Set Filter MeasureTheory Euler KernelSecondOperator KernelSecondDifference

/-- The actual real operator with the two specified complex columns. -/
def columns : (Plane × Plane) →L[ℝ] (Plane →L[ℝ] Plane) :=
  (ContinuousLinearMap.smulRightL ℝ Plane Plane Complex.reCLM).coprod
    (ContinuousLinearMap.smulRightL ℝ Plane Plane Complex.imCLM)

theorem columns_apply (p : Plane × Plane) (z : Plane) :
    columns p z = z.re • p.1+z.im • p.2 := rfl

theorem columns_reconstruct (T : Plane →L[ℝ] Plane) : columns (T 1,T Complex.I)=T := by
  ext z
  rw [columns_apply]
  have hz : z.re • (1:Plane)+z.im • Complex.I=z := by
    simpa only [Complex.real_smul,mul_one] using Complex.re_add_im z
  calc
    _ = T (z.re • (1:Plane)+z.im • Complex.I) := by rw [map_add,map_smul,map_smul]
    _ = T z := congrArg T hz

theorem exists_uniform_gap {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal) :
    ∃ d > 0, ∀ p ∈ K, d ≤ ‖p.1-p.2‖ := by
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne
      (continuous_norm.comp (continuous_fst.sub continuous_snd)).continuousOn
    exact ⟨‖p.1-p.2‖,norm_pos_iff.mpr (hgap hp), fun q hq => hmin hq⟩
  · refine ⟨1,one_pos, ?_⟩
    intro p hp
    exact (hne ⟨p,hp⟩).elim

theorem integrable_materialRow {ω : Plane → ℝ} (hω : Integrable ω volume)
    {x b : Plane} {u : Plane → Plane} (hu : AEStronglyMeasurable u volume)
    {d U : ℝ} (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → d ≤ ‖x-y‖)
    (hspeed : ∀ y : Plane, ‖u y‖ ≤ U) :
    Integrable (ExteriorMaterialRate.materialDensity ω x b u) volume := by
  have hb : ∀ᵐ y ∂(volume : Measure Plane), ω y ≠ 0 → ‖b-u y‖ ≤ ‖b‖+U :=
    Eventually.of_forall fun y _ => (norm_sub_le _ _).trans (add_le_add le_rfl (hspeed y))
  have hi := (ExteriorMaterialRate.exterior_bound (memLp_one_iff_integrable.mpr hω)
    hu hd hgap hb).1
  apply hi.congr
  filter_upwards [hgap] with y hy
  by_cases hz : ω y=0
  · ext v
    simp [ExteriorMaterialRate.exteriorDensity,ExteriorMaterialRate.materialDensity,hz]
  · dsimp only [ExteriorMaterialRate.exteriorDensity,ExteriorMaterialRate.materialDensity]
    rw [fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz)))]

theorem test_integral {f : Plane → (Plane →L[ℝ] Plane)} (hf : Integrable f volume)
    (L : Plane →L[ℝ] ℝ) (v : Plane) :
    L ((∫ y, f y) v) = ∫ y, L (f y v) := by
  let ev : (Plane →L[ℝ] Plane) →L[ℝ] ℝ := L.comp (ContinuousLinearMap.apply ℝ Plane v)
  exact (ev.integral_comp_comm hf).symm

end EulerLean.Patch.OffSourceGradientOperatorRows
