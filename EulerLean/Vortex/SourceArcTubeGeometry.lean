import EulerLean.Vortex.Proposition22
import EulerLean.Vortex.RotationNormalization
import Mathlib.Topology.Order.Lattice

/-!
# Prior geometric margins for the actual fixed outgoing arc tube

Source PDF pp.28--29 and35--36, Definition 4.1(3) and the geometric part
of Proposition4.4. ONE fixed continuous collision-free configuration arc
on [0,Tplus] determines positive deltaArc/cstar and Cstar>=4 BEFORE all
common rotations and nearby query states. Genuine compactness supplies
a positive minimum of the six actual reference distances. Rotation is
the existing common Circle linear ISOMETRY, and proximity is the actual
finite-Pi maximum norm. No phase is chosen or reset.

The same constants give every distinct-label gap >=2*cstar and diameter
<=2*Cstar in the CLOSED 2*deltaArc tube. We retain cstar<=1/8, compatible
with the existing source small-chart geometry. Exact physical translation
and dilation give the original d-scaled distances. The isolated-arc
wrapper derives configuration continuity/free geometry from the SAME
actual isolated orbit and its genuine derivative, without a new orbit.

This is a static conditional tube implication. It does not construct an
Euler arc, prove provisional tube membership or matched rotation, select
a crossing, or derive the transverse R-field margin. Constants may depend
on this ONE prior fixed arc, not a variable family of reference arcs.
They precede later scale L, phases, cutoffs and histories. No complete
Definition4.1, Proposition4.4, Lemma4.2 or main result is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcTubeGeometry
open Set ConfigurationField

private def gap (y : Configuration) : ℝ :=
  min ‖y 0-y 1‖ (min ‖y 0-y 2‖ (min ‖y 0-y 3‖
    (min ‖y 1-y 2‖ (min ‖y 1-y 3‖ ‖y 2-y 3‖))))

private theorem gap_pos {y : Configuration} (hy : y∈ConfigurationField.collisionFree) : 0<gap y := by
  simp only [gap,lt_min_iff]
  exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr (hy 0 1 (by decide))),
    norm_pos_iff.mpr (sub_ne_zero.mpr (hy 0 2 (by decide))),
    norm_pos_iff.mpr (sub_ne_zero.mpr (hy 0 3 (by decide))),
    norm_pos_iff.mpr (sub_ne_zero.mpr (hy 1 2 (by decide))),
    norm_pos_iff.mpr (sub_ne_zero.mpr (hy 1 3 (by decide))),
    norm_pos_iff.mpr (sub_ne_zero.mpr (hy 2 3 (by decide)))⟩

private theorem gap_le (y : Configuration) (i j : Fin 4) (hij : i≠j) : gap y≤‖y i-y j‖ := by
  have h01 : gap y≤‖y 0-y 1‖ := min_le_left _ _
  have h02 : gap y≤‖y 0-y 2‖ := (min_le_right _ _).trans (min_le_left _ _)
  have h03 : gap y≤‖y 0-y 3‖ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h12 : gap y≤‖y 1-y 2‖ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h13 : gap y≤‖y 1-y 3‖ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h23 : gap y≤‖y 2-y 3‖ := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h10 : gap y≤‖y 1-y 0‖ := by rw [norm_sub_rev]; exact h01
  have h20 : gap y≤‖y 2-y 0‖ := by rw [norm_sub_rev]; exact h02
  have h30 : gap y≤‖y 3-y 0‖ := by rw [norm_sub_rev]; exact h03
  have h21 : gap y≤‖y 2-y 1‖ := by rw [norm_sub_rev]; exact h12
  have h31 : gap y≤‖y 3-y 1‖ := by rw [norm_sub_rev]; exact h13
  have h32 : gap y≤‖y 3-y 2‖ := by rw [norm_sub_rev]; exact h23
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | assumption

theorem exists_constants {Tplus : ℝ} (hT : 0≤Tplus) (Y : ℝ→Configuration)
    (hY : ContinuousOn Y (Icc (0 : ℝ) Tplus))
    (hfree : ∀ t∈Icc (0 : ℝ) Tplus, Y t∈ConfigurationField.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      ∀ t∈Icc (0 : ℝ) Tplus, ∀ q : Circle, ∀ y : Configuration,
        ‖y-RotationNormalization.rotateConfiguration q (Y t)‖≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar := by
  have hCoord (i : Fin 4) := (continuous_apply i).comp_continuousOn hY
  have hGapC : ContinuousOn (fun t => gap (Y t)) (Icc (0 : ℝ) Tplus) :=
    ((hCoord 0).sub (hCoord 1)).norm.inf (((hCoord 0).sub (hCoord 2)).norm.inf
      (((hCoord 0).sub (hCoord 3)).norm.inf (((hCoord 1).sub (hCoord 2)).norm.inf
        (((hCoord 1).sub (hCoord 3)).norm.inf ((hCoord 2).sub (hCoord 3)).norm))))
  obtain ⟨tmin,htmin,hMin⟩ := isCompact_Icc.exists_isMinOn ⟨0,le_refl _,hT⟩ hGapC
  have hGap : 0<gap (Y tmin) := gap_pos (hfree tmin htmin)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hY
  have hMnonneg : 0≤M := (norm_nonneg (Y 0)).trans (hM 0 ⟨le_refl _,hT⟩)
  let cstar := min (1/8 : ℝ) (gap (Y tmin)/4)
  let δarc := cstar/4
  let Cstar := 4+2*M
  have hc : 0<cstar := lt_min (by norm_num) (by positivity)
  have hcHi : cstar≤1/8 := min_le_left _ _
  have hcGap : 4*cstar≤gap (Y tmin) := by have hh := min_le_right (1/8 : ℝ) (gap (Y tmin)/4); linarith
  have hδ : 0<δarc := by positivity
  refine ⟨δarc,hδ,cstar,hc,hcHi,Cstar,by dsimp only [Cstar]; linarith,?_⟩
  intro t ht q y hy
  let z := RotationNormalization.rotateConfiguration q (Y t)
  have hClose (i : Fin 4) : ‖y i-z i‖≤2*δarc := (norm_le_pi_norm (y-z) i).trans hy
  have hRot (i j : Fin 4) : ‖z i-z j‖=‖Y t i-Y t j‖ := by
    change ‖rotation q (Y t i)-rotation q (Y t j)‖=_
    rw [← map_sub,LinearIsometryEquiv.norm_map]
  have hRefGap (i j : Fin 4) (hij : i≠j) : 4*cstar≤‖z i-z j‖ := by
    rw [hRot]
    exact hcGap.trans ((hMin ht).trans (gap_le (Y t) i j hij))
  have hRefHi (i j : Fin 4) : ‖z i-z j‖≤2*M := by
    rw [hRot]
    exact (norm_sub_le _ _).trans (by
      linarith only [(norm_le_pi_norm (Y t) i).trans (hM t ht),(norm_le_pi_norm (Y t) j).trans (hM t ht)])
  constructor
  · intro i j hij
    have hTri := (norm_sub_le_norm_sub_add_norm_sub (z i) (y i) (z j)).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (y i) (y j) (z j)))
    rw [norm_sub_rev (z i) (y i)] at hTri
    dsimp only [δarc] at hClose
    linarith [hRefGap i j hij,hClose i,hClose j]
  · intro i j
    have hTri := (norm_sub_le_norm_sub_add_norm_sub (y i) (z i) (y j)).trans
      (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub (z i) (z j) (y j)))
    rw [norm_sub_rev (z j) (y j)] at hTri
    dsimp only [δarc,Cstar]
    dsimp only [δarc] at hClose
    linarith [hRefHi i j,hClose i,hClose j]

theorem physical_bounds {cstar Cstar d : ℝ} (hd : 0<d) (center : Plane) (y : Configuration)
    (hgap : ∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖)
    (hdiam : ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar) :
    (∀ i j : Fin 4, i≠j → 2*cstar*d≤‖(center+d • y i)-(center+d • y j)‖) ∧
      ∀ i j : Fin 4, ‖(center+d • y i)-(center+d • y j)‖≤2*Cstar*d := by
  have hNorm (i j : Fin 4) : ‖(center+d • y i)-(center+d • y j)‖=d*‖y i-y j‖ := by
    rw [show (center+d • y i)-(center+d • y j)=d • (y i-y j) by module,
      norm_smul,Real.norm_eq_abs,abs_of_pos hd]
  constructor
  · intro i j hij
    rw [hNorm]
    nlinarith [mul_le_mul_of_nonneg_left (hgap i j hij) hd.le]
  · intro i j
    rw [hNorm]
    nlinarith [mul_le_mul_of_nonneg_left (hdiam i j) hd.le]

theorem isolated_arc {Tplus a : ℝ} (hT : 0≤Tplus) (ha : a<0) (u : ℝ→VortexState)
    (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      ∀ t∈Icc (0 : ℝ) Tplus, ∀ q : Circle, ∀ y : Configuration,
        ‖y-RotationNormalization.rotateConfiguration q (centralState (u t).1 (u t).2)‖≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar := by
  have hTime (t : ℝ) (ht : t∈Icc (0 : ℝ) Tplus) : t∈Ioi a := ha.trans_le ht.1
  have hActual (t : ℝ) (ht : t∈Icc (0 : ℝ) Tplus) :=
    proposition22_central_pairs (hu t (hTime t ht)) (hfree t (hTime t ht))
  exact exists_constants hT (fun t => centralState (u t).1 (u t).2)
    (fun t ht => (hActual t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hActual t ht).1)

end EulerLean.Vortex.SourceArcTubeGeometry
