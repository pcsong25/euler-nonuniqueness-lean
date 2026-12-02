import EulerLean.Vortex.SourceArcCenteredReference
import EulerLean.Foundation.FinitePlaneACComparison
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual stopped trajectory comparison on the SAME fixed rotated arc

Source PDF pp.60--61, Lemma5.8. ONE original isolated arc fixes the
geometric margins and centered-field Lipschitz constant before all
rotations and current trajectories. The reference's genuine point-field
jet and field continuity derive its C1 and AC regularity. Actual current
component AC and AE centered jets then give rate integrability and FTC
before Gronwall. The comparison retains the literal infDist arc set.

The current closed tube is an honest stopped geometric hypothesis.
No actual Euler tube nonexit, matched phase, transverse section or crossing
is assumed or constructed by this finite-trajectory comparison.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcTrajectoryComparison
open Set Filter MeasureTheory ConfigurationField
open scoped Topology

theorem reference_ac {a S : ℝ} (ha : a<0) (hS : 0≤S)
    (u : ℝ→VortexState)
    (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree) (q : Circle) :
    ∀ i : Fin 4, AbsolutelyContinuousOnInterval
      (fun t => SourceArcCenteredReference.reference q u t i) 0 S := by
  let R := SourceArcCenteredReference.reference q u
  have hJet (t : ℝ) (ht : t∈Ioi a) : HasDerivAt R (field (R t)) t :=
    RotationNormalization.hasDerivAt_rotateConfiguration q
      (proposition22_central_pairs (hu t ht) (hfree t ht)).2.1
  have hC : ContinuousOn R (Ioi a) :=
    fun t ht => (hJet t ht).continuousAt.continuousWithinAt
  have hFree : MapsTo R (Ioi a) ConfigurationField.collisionFree :=
    fun t ht => (SourceArcCenteredReference.properties q (hu t ht) (hfree t ht)).1
  have hRate : ContinuousOn (fun t => field (R t)) (Ioi a) :=
    field_contDiffOn.continuousOn.comp hC hFree
  have hC1 : ContDiffOn ℝ 1 R (Ioi a) :=
    (contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mpr
      ⟨fun t ht => (hJet t ht).differentiableAt.differentiableWithinAt,
        hRate.congr (fun t ht => (hJet t ht).hasDerivWithinAt.derivWithin
          (isOpen_Ioi.uniqueDiffOn t ht))⟩
  intro i
  have hRow : ContDiffOn ℝ 1 (fun t => R t i) (uIcc (0 : ℝ) S) := by
    apply ((contDiff_apply ℝ Plane i).comp_contDiffOn hC1).mono
    rw [uIcc_of_le hS]
    exact fun t ht => ha.trans_le ht.1
  exact hRow.absolutelyContinuousOnInterval

theorem exists_constants {Tplus a : ℝ} (hT : 0≤Tplus) (ha : a<0)
    (u : ℝ→VortexState)
    (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      (∀ y : Configuration,
        Metric.infDist y (SourceArcSetGeometry.arcSet Tplus
          (fun s => centralState (u s).1 (u s).2))≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
          ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar) ∧
      ∀ θ∈Icc (0 : ℝ) (2*Real.pi), ∀ S∈Icc (0 : ℝ) Tplus,
      ∀ (Y E : ℝ→Configuration) (ρ : ℝ), 0≤ρ →
        (∀ i, AbsolutelyContinuousOnInterval (fun t => Y t i) 0 S) →
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
          HasDerivAt Y (SourceArcFieldLipschitz.centeredField (Y t)+E t) t) →
        (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)), ‖E t‖≤ρ) →
        (∀ t∈Icc (0 : ℝ) S, Metric.infDist (Y t) (SourceArcSetGeometry.arcSet Tplus
          (fun s => centralState (u s).1 (u s).2))≤2*δarc) →
        ∀ t∈Icc (0 : ℝ) S,
          let R := SourceArcCenteredReference.reference (Circle.exp θ) u
          ‖Y t-R t‖≤(‖Y 0-R 0‖+t*ρ)*Real.exp ((3/cstar^2)*t) ∧
          Metric.infDist (Y t) (SourceArcSetGeometry.arcSet Tplus
            (fun s => centralState (u s).1 (u s).2))≤
            (‖Y 0-R 0‖+t*ρ)*Real.exp ((3/cstar^2)*t) := by
  let B := fun s => centralState (u s).1 (u s).2
  have hBase (t : ℝ) (ht : t∈Icc (0 : ℝ) Tplus) :=
    proposition22_central_pairs (hu t (ha.trans_le ht.1)) (hfree t (ha.trans_le ht.1))
  have hBC : ContinuousOn B (Icc (0 : ℝ) Tplus) :=
    fun t ht => (hBase t ht).2.1.continuousAt.continuousWithinAt
  obtain ⟨δ,hδ,c,hc,hchi,C,hC,hGeom,hLip⟩ :=
    SourceArcFieldLipschitz.exists_arc_constants hT B hBC (fun t ht => (hBase t ht).1)
  refine ⟨δ,hδ,c,hc,hchi,C,hC,hGeom,?_⟩
  intro θ hθ S hS Y E ρ hρ hY hDY hE hTube
  let R := SourceArcCenteredReference.reference (Circle.exp θ) u
  have hRef := SourceArcCenteredReference.arc_properties hT ha u hu hfree θ hθ
  have hIn (t : ℝ) (ht : t∈Icc (0 : ℝ) S) : t∈Icc (0 : ℝ) Tplus :=
    ⟨ht.1,ht.2.trans hS.2⟩
  have hRmem (t : ℝ) (ht : t∈Icc (0 : ℝ) S) :
      R t∈SourceArcSetGeometry.arcSet Tplus B := (hRef.2 t (hIn t ht)).1
  have hRAC := reference_ac ha hS.1 u hu hfree (Circle.exp θ)
  have hRJet (i : Fin 4) : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (fun s => R s i) (SourceArcFieldLipschitz.centeredField (R t) i) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hasDerivAt_pi.mp (hRef.2 t (hIn t ⟨ht.1.le,ht.2.le⟩)).2.2.2 i
  have hRate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      ‖(SourceArcFieldLipschitz.centeredField (Y t)+E t)-
        SourceArcFieldLipschitz.centeredField (R t)‖≤(3/c^2)*‖Y t-R t‖+ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hE] with t ht hEt
    have htC : t∈Icc (0 : ℝ) S := ⟨ht.1.le,ht.2.le⟩
    have hRt : Metric.infDist (R t) (SourceArcSetGeometry.arcSet Tplus B)≤2*δ := by
      rw [Metric.infDist_zero_of_mem (hRmem t htC)]
      positivity
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add (hLip (Y t) (R t) (hTube t htC) hRt) hEt)
  have hBound := FinitePlaneACComparison.bound hS.1 (by positivity : 0≤3/c^2) hY hRAC
    (fun i => hDY.mono (fun t ht => hasDerivAt_pi.mp ht i)) hRJet
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ρ) volume 0 S)
    (Eventually.of_forall (fun _ => hρ)) hRate
  intro t ht
  have hBt : ‖Y t-R t‖≤(‖Y 0-R 0‖+t*ρ)*Real.exp ((3/c^2)*t) := by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hBound t ht
  exact ⟨hBt,(Metric.infDist_le_dist_of_mem (hRmem t ht)).trans
    (by simpa only [dist_eq_norm] using hBt)⟩

end EulerLean.Vortex.SourceArcTrajectoryComparison
