import EulerLean.Patch.OffSourceMaterialContinuity
import EulerLean.Patch.ExteriorMaterialAnalytic
import EulerLean.Foundation.HolomorphicFamilyContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Joint continuity of ALL actual spatial material-integral derivatives

Source PDF pp.31--32, the regularity prerequisite for (4.5). Actual strong
L1 classes, joint C0 velocity, C0 SPACE-constant direction and ONE compact
active off-pole pair tube first derive true weighted velocity L1 and
ORIGINAL material-row integrability/C0 on a COMMON open spatial domain.
Genuine reciprocal-cube dominated differentiation proves each literal
coefficient holomorphic. Its fixed real operator image equals the ORIGINAL
material integral only AFTER row integrability. Actual coefficient joint
C0, per-parameter real spatial C-infinity and ALL actual spatial derivative
joint C0 then follow by primary holomorphic-family and finite real-linear
calculus. No Top/height, relative norm, incoming rate/analytic/mixed jet,
time derivative or higher joint temporal regularity is assumed.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceMaterialSpatialContinuity
open Set Filter MeasureTheory Euler ExteriorMaterialAnalytic
open scoped Topology

variable {A : Type*} [TopologicalSpace A]

theorem continuous_spatial_derivatives {U : Set Plane} (hU : IsOpen U)
    {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    (μ : A → Plane → ℝ) (hμ : ∀ a, MemLp (μ a) 1 volume)
    (hμc : Continuous (fun a => (hμ a).toLp (μ a)))
    (v : A → Plane) (hv : Continuous v) (u : A → Plane → Plane)
    (hu : Continuous (Function.uncurry u))
    (hTube : ∀ a, ∀ x ∈ U, ∀ᵐ y ∂(volume : Measure Plane), μ a y ≠ 0 → (x,y) ∈ K) :
    (∀ a, ∀ x ∈ U,
      Integrable (fun y : Plane => μ a y • (v a-u a y)) volume ∧
      Integrable (ExteriorMaterialRate.materialDensity (μ a) x (v a) (u a)) volume ∧
      Integrable (fun y : Plane => (-2*Complex.I)*(μ a y • (v a-u a y))/(x-y)^3) volume ∧
      field (μ a) (v a) (u a) x=conjugateOperator (coefficient (μ a) (v a) (u a) x)) ∧
      (∀ a, DifferentiableOn ℂ (coefficient (μ a) (v a) (u a)) U) ∧
      ContinuousOn (fun p : A × Plane => field (μ p.1) (v p.1) (u p.1) p.2) (univ ×ˢ U) ∧
      ContinuousOn (fun p : A × Plane => coefficient (μ p.1) (v p.1) (u p.1) p.2) (univ ×ˢ U) ∧
      (∀ a, ContDiffOn ℝ (⊤ : ℕ∞) (field (μ a) (v a) (u a)) U) ∧
      ∀ n : ℕ, ContinuousOn (fun p : A × Plane =>
        iteratedFDeriv ℝ n (field (μ p.1) (v p.1) (u p.1)) p.2) (univ ×ˢ U) := by
  let P := A × U
  let D : Set Plane := Prod.snd '' K
  have hD : IsCompact D := hK.image continuous_snd
  have hs (p : P) : ∀ᵐ y ∂(volume : Measure Plane), y ∉ D → μ p.1 y=0 := by
    filter_upwards [hTube p.1 p.2 p.2.property] with y hy hn
    by_contra hz
    exact hn ⟨(p.2,y),hy hz,rfl⟩
  have hup : Continuous (fun p : P × Plane => u p.1.1 p.2) :=
    hu.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hVelocity := MovingL1CarrierIntegral.continuous_weighted hD
    (fun p : P => μ p.1) (fun p => hμ p.1) (hμc.comp continuous_fst) hs
    (fun p y => v p.1-u p.1 y) ((hv.comp (continuous_fst.comp continuous_fst)).sub hup)
  have hRows := OffSourceMaterialContinuity.continuous_material_rate hK hgap
    (fun p : P => μ p.1) (fun p => hμ p.1) (hμc.comp continuous_fst)
    (fun p => p.2) (fun p => v p.1) (continuous_subtype_val.comp continuous_snd)
    (hv.comp continuous_fst) (fun p => u p.1) hup (fun p => hTube p.1 p.2 p.2.property)
  have hRC : ContinuousOn (fun p : A × Plane => field (μ p.1) (v p.1) (u p.1) p.2) (univ ×ˢ U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hRows.2.comp (show Continuous (fun p : univ ×ˢ U => ((p.1.1,(⟨p.1.2,p.2.2⟩ : U)) : P)) from
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  have hOriginal (a : A) (x : Plane) (hx : x ∈ U) :
      Integrable (fun y : Plane => (-2*Complex.I)*(μ a y • (v a-u a y))/(x-y)^3) volume ∧
      HasDerivAt (coefficient (μ a) (v a) (u a))
        (∫ y : Plane, (-3 : Plane)*((-2*Complex.I)*(μ a y • (v a-u a y)))/(x-y)^4) x ∧
      field (μ a) (v a) (u a) x=conjugateOperator (coefficient (μ a) (v a) (u a) x) := by
    let f (y : Plane) := (-2*Complex.I)*(μ a y • (v a-u a y))
    have hf : Integrable f volume := (hVelocity.1 (a,⟨x,hx⟩)).const_mul _
    have hsep : ∀ᵐ y ∂(volume : Measure Plane), f y ≠ 0 → d ≤ ‖x-y‖ := by
      filter_upwards [hTube a x hx] with y hy hn
      have hactive : μ a y ≠ 0 := by
        intro hz
        exact hn (by simp [f,hz])
      exact hKd (x,y) (hy hactive)
    have hCoef := ReciprocalCubeIntegral.hasDerivAt_integral hf aemeasurable_id hd hsep
    simp only [id_eq] at hCoef
    have hRow : (fun y : Plane => conjugateOperator (f y/(x-y)^3)) =ᵐ[volume]
        ExteriorMaterialRate.materialDensity (μ a) x (v a) (u a) := by
      filter_upwards [hTube a x hx] with y hy
      by_cases he : μ a y=0
      · ext w
        simp [f,he,ExteriorMaterialRate.materialDensity]
      · rw [ExteriorMaterialRate.materialDensity,KernelSecondDifference.fderiv_fderiv_kernel (hgap (hy he))]
        ext w
        simp [conjugateOperator,f,KernelSecondOperator.secondOperator_apply,
          KernelGradient.antiLinear_apply,Complex.real_smul]
        norm_num only [map_ofNat]
        ring
    refine ⟨hCoef.1,hCoef.2.2,?_⟩
    rw [field,←integral_congr_ae hRow,conjugateOperator.integral_comp_comm hCoef.1]
    rfl
  have hHol (a : A) : DifferentiableOn ℂ (coefficient (μ a) (v a) (u a)) U :=
    fun x hx => (hOriginal a x hx).2.1.differentiableAt.differentiableWithinAt
  have hInverse (z : Plane) : star (conjugateOperator z (1 : Plane))=z := by
    simp [conjugateOperator,KernelSecondOperator.antiLinearMap_apply,KernelGradient.antiLinear_apply]
  have hPhiC : ContinuousOn (fun p : A × Plane => coefficient (μ p.1) (v p.1) (u p.1) p.2)
      (univ ×ˢ U) := by
    have hh : ContinuousOn (fun p : A × Plane =>
        star (field (μ p.1) (v p.1) (u p.1) p.2 (1 : Plane))) (univ ×ˢ U) :=
      (hRC.clm_apply continuousOn_const).star
    apply hh.congr
    intro p hp
    change coefficient (μ p.1) (v p.1) (u p.1) p.2=
      star (field (μ p.1) (v p.1) (u p.1) p.2 (1 : Plane))
    rw [(hOriginal p.1 p.2 hp.2).2.2,hInverse]
  have hSmoothPhi (a : A) : ContDiffOn ℝ (⊤ : ℕ∞) (coefficient (μ a) (v a) (u a)) U :=
    ((hHol a).contDiffOn hU).restrict_scalars ℝ
  have hSmooth (a : A) : ContDiffOn ℝ (⊤ : ℕ∞) (field (μ a) (v a) (u a)) U :=
    (conjugateOperator.contDiff.comp_contDiffOn (hSmoothPhi a)).congr
      (fun x hx => (hOriginal a x hx).2.2)
  refine ⟨fun a x hx => ⟨hVelocity.1 (a,⟨x,hx⟩),hRows.1 (a,⟨x,hx⟩),
    (hOriginal a x hx).1,(hOriginal a x hx).2.2⟩,hHol,hRC,hPhiC,hSmooth,?_⟩
  intro n
  have hh := HolomorphicFamilyContinuity.continuousOn_iteratedFDeriv_real hU hPhiC hHol n
  have hPost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin n => Plane)
    Plane (Plane →L[ℝ] Plane)) conjugateOperator).continuous.comp_continuousOn hh
  apply hPost.congr
  intro p hp
  have hEq : field (μ p.1) (v p.1) (u p.1) =ᶠ[𝓝 p.2]
      conjugateOperator ∘ coefficient (μ p.1) (v p.1) (u p.1) := by
    filter_upwards [hU.mem_nhds hp.2] with z hz
    exact (hOriginal p.1 z hz).2.2
  change iteratedFDeriv ℝ n (field (μ p.1) (v p.1) (u p.1)) p.2=
    conjugateOperator.compContinuousMultilinearMap
      (iteratedFDeriv ℝ n (coefficient (μ p.1) (v p.1) (u p.1)) p.2)
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact conjugateOperator.iteratedFDeriv_comp_left ((hSmoothPhi p.1).contDiffAt (hU.mem_nhds hp.2))
    (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))

end EulerLean.Patch.OffSourceMaterialSpatialContinuity
