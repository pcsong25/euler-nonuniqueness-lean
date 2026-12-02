import EulerLean.Vortex.SourceArcTubeGeometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Literal distance to the fixed rotated source arc

Source PDF pp.28--29 and35--36: the arc tube is expressed by distance to
ONE fixed isolated arc with common rotations through theta in [0,2*pi].
The existing geometric margins apply at an explicit reference point.
Here the genuine infimum-distance approximation theorem supplies that
point after shrinking the prior tube radius by a factor of two. No
attained minimum, chosen phase, or actual Euler tube membership is assumed.

The SAME fixed arc precedes deltaArc/cstar/Cstar, which precede ALL current
queries and later L/history/cutoff choices. These are conditional static
geometry conclusions, not an arc-entry/crossing or stage construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcSetGeometry
open Set ConfigurationField

/-- The source's literal rotated-arc set, with its original angle interval. -/
def arcSet (Tplus : ℝ) (Y : ℝ→Configuration) : Set Configuration :=
  {z | ∃ t∈Icc (0 : ℝ) Tplus, ∃ θ∈Icc (0 : ℝ) (2*Real.pi),
    z=RotationNormalization.rotateConfiguration (Circle.exp θ) (Y t)}

theorem arcSet_nonempty {Tplus : ℝ} (hT : 0≤Tplus) (Y : ℝ→Configuration) :
    (arcSet Tplus Y).Nonempty :=
  ⟨_,0,⟨le_refl _,hT⟩,0,⟨le_refl _,by positivity⟩,rfl⟩

theorem exists_constants {Tplus : ℝ} (hT : 0≤Tplus) (Y : ℝ→Configuration)
    (hY : ContinuousOn Y (Icc (0 : ℝ) Tplus))
    (hfree : ∀ t∈Icc (0 : ℝ) Tplus, Y t∈ConfigurationField.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      ∀ y : Configuration, Metric.infDist y (arcSet Tplus Y)≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar := by
  obtain ⟨δ,hδ,cstar,hc,hchi,Cstar,hC,hBounds⟩ :=
    SourceArcTubeGeometry.exists_constants hT Y hY hfree
  refine ⟨δ/2,by positivity,cstar,hc,hchi,Cstar,hC,?_⟩
  intro y hy
  have hStrict : Metric.infDist y (arcSet Tplus Y)<2*δ := by linarith
  obtain ⟨z,⟨t,ht,θ,_hθ,rfl⟩,hz⟩ :=
    (Metric.infDist_lt_iff (arcSet_nonempty hT Y)).mp hStrict
  exact hBounds t ht (Circle.exp θ) y (by simpa only [dist_eq_norm] using hz.le)

theorem isolated_arc {Tplus a : ℝ} (hT : 0≤Tplus) (ha : a<0) (u : ℝ→VortexState)
    (hu : ∀ t∈Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree) :
    ∃ δarc>0, ∃ cstar>0, cstar≤1/8 ∧ ∃ Cstar≥4,
      ∀ y : Configuration,
        Metric.infDist y (arcSet Tplus (fun t => centralState (u t).1 (u t).2))≤2*δarc →
        (∀ i j : Fin 4, i≠j → 2*cstar≤‖y i-y j‖) ∧
        ∀ i j : Fin 4, ‖y i-y j‖≤2*Cstar := by
  have hTime (t : ℝ) (ht : t∈Icc (0 : ℝ) Tplus) : t∈Ioi a := ha.trans_le ht.1
  have hActual (t : ℝ) (ht : t∈Icc (0 : ℝ) Tplus) :=
    proposition22_central_pairs (hu t (hTime t ht)) (hfree t (hTime t ht))
  exact exists_constants hT (fun t => centralState (u t).1 (u t).2)
    (fun t ht => (hActual t ht).2.1.continuousAt.continuousWithinAt)
    (fun t ht => (hActual t ht).1)

end EulerLean.Vortex.SourceArcSetGeometry
