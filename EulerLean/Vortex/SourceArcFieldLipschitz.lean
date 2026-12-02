import EulerLean.Vortex.SourceArcSetGeometry
import EulerLean.Vortex.SourceRigidResidual

/-!
# Actual centered point field on a fixed separated arc tube

Source PDF pp.60--61, Lemma5.8. The literal full centered point field is
F(y)=field(y)-mean(field(y)). The exact original kernel difference formula
uses genuine interaction gaps at BOTH endpoint configurations, and needs
no convexity or collision-free interpolation of the arc tube. The finite
Pi maximum norm gives the explicit constants 6/r^2 for the original field
and 12/r^2 after arithmetic centering.

The SAME prior arc-set margins then give ONE centered-field allowance
3/cstar^2 BEFORE ALL current states in its literal closed2delta tube.
Geometric gaps/diameter are retained. No actual Euler tube membership,
centroid error, Gronwall bound, section jet or crossing is assumed/proved.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcFieldLipschitz
open ConfigurationField Set

/-- The full centered point field in source Lemma5.8, with all three sources. -/
def centeredField (y : Configuration) : Configuration :=
  fun i => field y i-SourceRigidResidual.mean (field y)

theorem mean_difference_bound (y z : Configuration) :
    ‖SourceRigidResidual.mean y-SourceRigidResidual.mean z‖≤‖y-z‖ := by
  have heq : SourceRigidResidual.mean y-SourceRigidResidual.mean z=
      ((y 0-z 0)+(y 1-z 1)+(y 2-z 2)+(y 3-z 3))/4 := by
    unfold SourceRigidResidual.mean EulerLean.Vortex.centroid
    ring
  rw [heq,norm_div]
  norm_num only [Complex.norm_ofNat]
  have hs : ‖(y 0-z 0)+(y 1-z 1)+(y 2-z 2)+(y 3-z 3)‖≤
      ‖y 0-z 0‖+‖y 1-z 1‖+‖y 2-z 2‖+‖y 3-z 3‖ := by
    linarith [norm_add_le ((y 0-z 0)+(y 1-z 1)+(y 2-z 2)) (y 3-z 3),
      norm_add_le ((y 0-z 0)+(y 1-z 1)) (y 2-z 2),norm_add_le (y 0-z 0) (y 1-z 1)]
  have hc (i : Fin 4) : ‖y i-z i‖≤‖y-z‖ := norm_le_pi_norm (y-z) i
  linarith [hc 0,hc 1,hc 2,hc 3]

theorem field_difference_bound {r : ℝ} (hr : 0<r) (y z : Configuration)
    (hy : ∀ i j, i≠j → r≤‖y i-y j‖)
    (hz : ∀ i j, i≠j → r≤‖z i-z j‖) :
    ‖field y-field z‖≤(6/r^2)*‖y-z‖ := by
  have hstrength (j : Fin 4) : ‖strength j‖=1 := by fin_cases j <;> norm_num [strength]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤(6/r^2)*‖y-z‖)).mpr
  intro i
  change ‖field y i-field z i‖≤(6/r^2)*‖y-z‖
  rw [field_eq_sum_erase,field_eq_sum_erase,←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j∈Finset.univ.erase i,‖strength j • kernel (y i-y j)-strength j • kernel (z i-z j)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j∈Finset.univ.erase i,(2/r^2)*‖y-z‖ := by
      apply Finset.sum_le_sum
      intro j hj
      have hij : i≠j := Ne.symm (Finset.mem_erase.mp hj).1
      have harg : ‖(y i-y j)-(z i-z j)‖≤2*‖y-z‖ := by
        rw [sub_sub_sub_comm]
        have hi : ‖y i-z i‖≤‖y-z‖ := norm_le_pi_norm (y-z) i
        have hj' : ‖y j-z j‖≤‖y-z‖ := norm_le_pi_norm (y-z) j
        exact (norm_sub_le _ _).trans (by linarith only [hi,hj'])
      rw [←smul_sub,norm_smul,hstrength,one_mul]
      exact (norm_kernel_sub_le hr (hy i j hij) (hz i j hij)).trans
        ((div_le_div_of_nonneg_right harg (sq_nonneg r)).trans_eq (by ring))
    _ = (6/r^2)*‖y-z‖ := by simp [Finset.card_erase_of_mem]; ring

theorem centered_difference_bound {r : ℝ} (hr : 0<r) (y z : Configuration)
    (hy : ∀ i j, i≠j → r≤‖y i-y j‖)
    (hz : ∀ i j, i≠j → r≤‖z i-z j‖) :
    ‖centeredField y-centeredField z‖≤(12/r^2)*‖y-z‖ := by
  have hF := field_difference_bound hr y z hy hz
  have hM := (mean_difference_bound (field y) (field z)).trans hF
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤(12/r^2)*‖y-z‖)).mpr
  intro i
  change ‖(field y i-SourceRigidResidual.mean (field y))-
    (field z i-SourceRigidResidual.mean (field z))‖≤_
  rw [sub_sub_sub_comm]
  have hi : ‖field y i-field z i‖≤(6/r^2)*‖y-z‖ :=
    (norm_le_pi_norm (field y-field z) i).trans hF
  exact (norm_sub_le _ _).trans ((add_le_add hi hM).trans_eq (by ring))

theorem exists_arc_constants {Tplus : ℝ} (hT : 0≤Tplus) (Y : ℝ→Configuration)
    (hY : ContinuousOn Y (Icc (0 : ℝ) Tplus))
    (hfree : ∀ t∈Icc (0 : ℝ) Tplus, Y t∈ConfigurationField.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      (∀ y : Configuration, Metric.infDist y (SourceArcSetGeometry.arcSet Tplus Y)≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar) ∧
      ∀ y z : Configuration,
        Metric.infDist y (SourceArcSetGeometry.arcSet Tplus Y)≤2*δarc →
        Metric.infDist z (SourceArcSetGeometry.arcSet Tplus Y)≤2*δarc →
        ‖centeredField y-centeredField z‖≤(3/cstar^2)*‖y-z‖ := by
  obtain ⟨δ,hδ,c,hc,hchi,C,hC,hBounds⟩ := SourceArcSetGeometry.exists_constants hT Y hY hfree
  refine ⟨δ,hδ,c,hc,hchi,C,hC,hBounds,?_⟩
  intro y z hy hz
  have hh := centered_difference_bound (by positivity : 0<2*c) y z (hBounds y hy).1 (hBounds z hz).1
  convert! hh using 1; ring

end EulerLean.Vortex.SourceArcFieldLipschitz
