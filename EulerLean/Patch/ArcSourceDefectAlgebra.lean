import EulerLean.Patch.SourceDefectMeanError
import EulerLean.Vortex.SourceCenteredPointError
import EulerLean.Vortex.NeighborComparison

/-!
# Finite source defect on a separated bounded arc

Source PDF pp.35--36: Omega=0, actual mean derivative retained.
Three genuine unit-strength kernel rows and the actual arithmetic mean
bound the centered internal field by 3/c under gaps at least 2*c.
The existing diameter-based external remainder theorem, used with ZERO
component error, gives 2*C*A from diameter at most 2*C on ONE convex
region. No radius-C assumption or copied MVT proof is introduced.

Actual component jets derive the true mean derivative via the existing
source mean-error identity. Its averaging error enters EXACTLY ONCE.
This is finite selected-jet algebra; original transport derives the jets
and quantitative error in the actual hierarchy consumer. No future
concentration, source allowance, phase or crossing is assumed or proved.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ArcSourceDefectAlgebra
open Set Vortex ConfigurationField ClusterCorrectedTransport
open scoped NNReal

theorem centered_field_norm_le {c : ℝ} (hc : 0<c) (y : Configuration)
    (hsep : ∀ i j, j≠i → 2*c≤‖y i-y j‖) :
    ‖SourceArcFieldLipschitz.centeredField y‖≤3/c := by
  have hField : ‖field y‖≤3/(2*c) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [field_eq_sum_erase]
    calc
      _≤∑ j∈Finset.univ.erase i,‖strength j • kernel (y i-y j)‖:=norm_sum_le _ _
      _≤∑ _j∈Finset.univ.erase i,1/(2*c):=by
        apply Finset.sum_le_sum
        intro j hj
        have hStrength : ‖strength j‖=1:=by fin_cases j <;> norm_num [strength]
        rw [norm_smul,hStrength,one_mul]
        exact NeighborComparison.kernel_norm_le (by positivity) (hsep i j (Finset.mem_erase.mp hj).1)
      _=3/(2*c):=by simp [Finset.card_erase_of_mem];ring
  have hMean : ‖SourceRigidResidual.mean (field y)‖≤3/(2*c):=by
    have hh:=SourceArcFieldLipschitz.mean_difference_bound (field y) 0
    have hZero : SourceRigidResidual.mean (0:Configuration)=0:=by
      simp only [SourceRigidResidual.mean,Vortex.centroid,Pi.zero_apply,zero_add,zero_div]
    rw [hZero,sub_zero,sub_zero] at hh
    exact hh.trans hField
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  exact (norm_sub_le (field y i) (SourceRigidResidual.mean (field y))).trans
    ((add_le_add ((norm_le_pi_norm (field y) i).trans hField) hMean).trans_eq (by ring))

private theorem mean_eq (y : Configuration) :
    (Fintype.card (Fin 4):ℝ)⁻¹ • ∑ j,y j=SourceRigidResidual.mean y := by
  norm_num only [Fintype.card_fin]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
    SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul]
  change ((1/4:ℝ):Plane)*(y 0+(y 1+(y 2+y 3)))=(y 0+y 1+y 2+y 3)/4
  push_cast
  ring

theorem defect_le {c C A E t : ℝ} (hc : 0<c) (hC : 0≤C) (hA : 0≤A)
    (μ : Fin 4→ℝ→Plane→ℝ) (V : ℝ→Plane→Plane) (e : Configuration)
    (hJets : ∀ i, HasDerivAt (centers μ i)
      (PrescribedExteriorTransport.sourcePointVelocity strength (centers μ) V t i+e i) t)
    (hsep : ∀ i j, j≠i → 2*c≤‖centers μ i t-centers μ j t‖)
    (hdiam : ∀ i j, ‖centers μ i t-centers μ j t‖≤2*C)
    {U : Set Plane} (hU : Convex ℝ U) (hmem : ∀ i,centers μ i t∈U)
    (hV : ∀ x∈U, DifferentiableAt ℝ (V t) x)
    (hDV : ∀ x∈U, ‖fderiv ℝ (V t) x‖≤A) (he : ∀ i,‖e i‖≤E) :
    (PrescribedExteriorTransport.sourceDefect strength μ V (SourceMeanCenter.center μ)
      (deriv (SourceMeanCenter.center μ)) 0 t:ℝ)≤3/c+2*C*A+E := by
  let y : Configuration:=fun i=>centers μ i t
  have hF:=centered_field_norm_le hc y hsep
  have hRemote:=SourceCenteredPointError.remainder_bound hA (by positivity : 0≤2*C) (le_refl 0)
    (V t) y 0 hU hmem hV hDV hdiam (by intro i;simp only [Pi.zero_apply,norm_zero,le_refl])
  simp only [mul_zero,add_zero] at hRemote
  have hPoint (i : Fin 4) : PrescribedExteriorTransport.sourcePointVelocity strength (centers μ) V t i=
      field y i+V t (y i) := by
    simp only [PrescribedExteriorTransport.sourcePointVelocity,field_eq_sum_erase,y]
  have hMean : SourceDefectMeanError.pointMean strength μ V t=
      SourceRigidResidual.mean (fun i=>field y i+V t (y i)) := by
    change (Fintype.card (Fin 4):ℝ)⁻¹ • ∑ i,
      PrescribedExteriorTransport.sourcePointVelocity strength (centers μ) V t i=_
    simp_rw [hPoint]
    exact mean_eq _
  have hRel (i : Fin 4) : PrescribedExteriorTransport.sourceRelativeVelocity strength μ V
      (SourceMeanCenter.center μ) (SourceDefectMeanError.pointMean strength μ V) 0 t i=
      SourceArcFieldLipschitz.centeredField y i+SourceCenteredPointError.remainder (V t) y 0 i := by
    simp only [PrescribedExteriorTransport.sourceRelativeVelocity,Pi.zero_apply,zero_smul,sub_zero,hPoint,hMean,
      SourceArcFieldLipschitz.centeredField,SourceCenteredPointError.remainder,add_zero,SourceRigidResidual.mean,
      Vortex.centroid]
    ring
  have hBound0 : 0≤3/c+2*C*A:=by positivity
  have hPointBound : (PrescribedExteriorTransport.sourceDefect strength μ V (SourceMeanCenter.center μ)
      (SourceDefectMeanError.pointMean strength μ V) 0 t:ℝ)≤3/c+2*C*A := by
    have hh : PrescribedExteriorTransport.sourceDefect strength μ V (SourceMeanCenter.center μ)
        (SourceDefectMeanError.pointMean strength μ V) 0 t≤Real.toNNReal (3/c+2*C*A) := by
      apply Finset.sup_le
      intro i _
      apply NNReal.coe_le_coe.mp
      rw [coe_nnnorm,Real.coe_toNNReal _ hBound0,hRel]
      exact (norm_add_le _ _).trans
        ((add_le_add ((norm_le_pi_norm _ i).trans hF) ((norm_le_pi_norm _ i).trans hRemote)).trans_eq (by ring))
    simpa only [Real.coe_toNNReal _ hBound0] using NNReal.coe_le_coe.mpr hh
  have hAvg : (Fintype.card (Fin 4):ℝ)⁻¹*∑ i,‖e i‖≤E:=by
    have hh:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>he i)
    norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh ⊢
    linarith
  exact (SourceDefectMeanError.defect_le strength μ V 0 e hJets).trans (add_le_add hPointBound hAvg)

end EulerLean.Patch.ArcSourceDefectAlgebra
