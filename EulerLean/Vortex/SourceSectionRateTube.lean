import EulerLean.Vortex.SourceArcSectionMargins
import EulerLean.Vortex.SourceArcSetGeometry

/-! The transversality margin on the whole rotation-saturated tube on
page 28. Near the target radial level the threshold is one half of the
actual radial speed at the isolated crossing. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceSectionRateTube
open Set Filter ConfigurationField SourceSectionRadius
open scoped Topology

theorem compact_arc {T : ℝ} {Y : ℝ → Configuration} (hY : ContinuousOn Y (Icc 0 T)) :
    IsCompact (SourceArcSetGeometry.arcSet T Y) := by
  let D := Icc (0 : ℝ) T × Icc (0 : ℝ) (2*Real.pi)
  let F := fun p : D => RotationNormalization.rotateConfiguration (Circle.exp p.2.val) (Y p.1.val)
  have hF : Continuous F := by
    have hY' : Continuous (fun p : D => Y p.1.val) :=
      (continuousOn_iff_continuous_domRestrict.mp hY).comp continuous_fst
    have hθ : Continuous (fun p : D => (Circle.exp p.2.val : ℂ)) := by
      dsimp only [D]
      fun_prop
    apply continuous_pi
    intro j
    exact hθ.mul ((continuous_apply j).comp hY')
  have he : range F = SourceArcSetGeometry.arcSet T Y := by
    ext y
    constructor
    · rintro ⟨⟨t,θ⟩,rfl⟩
      exact ⟨t,t.property,θ,θ.property,rfl⟩
    · rintro ⟨t,ht,θ,hθ,rfl⟩
      exact ⟨(⟨t,ht⟩,⟨θ,hθ⟩),rfl⟩
  exact he ▸ isCompact_range hF

theorem tube_of_fiber {K : Set Configuration} (hK : IsCompact K) (hNe : K.Nonempty)
    (hFree : K ⊆ ConfigurationField.collisionFree) {Rout g : ℝ} (hg : 0 < g)
    (hfiber : ∀ z ∈ K, radius z=Rout → rate z=g) :
    ∃ δ > 0, ∀ y : Configuration, Metric.infDist y K ≤ 2*δ →
      |radius y-Rout| ≤ δ → g/2 ≤ rate y := by
  let m := fun z : Configuration => max |radius z-Rout| (rate z-g/2)
  have hm : ContinuousOn m ConfigurationField.collisionFree :=
    ((continuous_radius.sub continuous_const).abs.continuousOn).sup (continuousOn_rate.sub continuousOn_const)
  have hpos {z : Configuration} (hz : z ∈ K) : 0 < m z := by
    by_cases he : radius z=Rout
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [hfiber z hz he]
      linarith
    · exact (abs_pos.mpr (sub_ne_zero.mpr he)).trans_le (le_max_left _ _)
  obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hNe (hm.mono hFree)
  let ε := m z/2
  have hε : 0 < ε := half_pos (hpos hz)
  let V := ConfigurationField.collisionFree ∩ m ⁻¹' Ioi ε
  have hopen : IsOpen V :=
    hm.isOpen_inter_preimage ConfigurationField.collisionFree_isOpen isOpen_Ioi
  have hsub : K ⊆ V := fun x hx => ⟨hFree hx,(half_lt_self (hpos hz)).trans_le (hmin hx)⟩
  obtain ⟨ρ,hρ,hInside⟩ := hK.exists_cthickening_subset_open hopen hsub
  let δ := min ε (ρ/4)
  refine ⟨δ,lt_min hε (by positivity),?_⟩
  intro y hdist hr
  have hδρ : 2*δ < ρ := by dsimp only [δ]; linarith only [min_le_right ε (ρ/4),hρ]
  obtain ⟨w,hw,hNear⟩ := (Metric.infDist_lt_iff hNe).mp (hdist.trans_lt hδρ)
  have hy := (hInside (Metric.mem_cthickening_of_dist_le y w ρ K hw hNear.le)).2
  change ε < max |radius y-Rout| (rate y-g/2) at hy
  have hgap := (lt_max_iff.mp hy).resolve_left (not_lt.mpr (hr.trans (min_le_left _ _)))
  linarith only [hgap,hε]

/-- Every rotated point of a given incoming orbit has the true radial
rate. Rotation invariance of the scalar radius identifies its derivative. -/
theorem rotated_rate (θ : Circle) {u : ℝ → VortexState} {t g : ℝ}
    (hu : HasDerivAt u (isolatedField (u t)) t) (hf : u t ∈ Vortex.collisionFree)
    (hr : HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2) g t) :
    rate (SourceArcCenteredReference.reference θ u t) = g := by
  have h := SourceArcCenteredReference.properties θ hu hf
  have hc := (contDiffAt_radius h.1).differentiableAt (by simp)
  have hj := hc.hasFDerivAt.comp_hasDerivAt t h.2.2
  change HasDerivAt (fun s => radius (SourceArcCenteredReference.reference θ u s))
    (rate (SourceArcCenteredReference.reference θ u t)) t at hj
  simpa only [SourceArcCenteredReference.reference,radius_rotation,radius_central] using
    hj.unique (by simpa only [SourceArcCenteredReference.reference,radius_rotation,radius_central] using hr)

theorem isolated {a T Rout : ℝ} (ha : a < 0) (hT : 0 ≤ T) (u : ℝ → VortexState)
    (hu : ∀ t ∈ Ioi a, u t ∈ Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (hODE : ∀ t ∈ Ici (0:ℝ), HasDerivAt (fun s => Intrinsic.R (u s).1 (u s).2)
      (Outgoing.g (Intrinsic.R (u t).1 (u t).2)) t) (hg : 0 < Outgoing.g Rout) :
    ∃ δ > 0, ∀ y : Configuration,
      Metric.infDist y (SourceArcSetGeometry.arcSet T (fun s => centralState (u s).1 (u s).2)) ≤ 2*δ →
      |radius y-Rout| ≤ δ → Outgoing.g Rout/2 ≤ rate y := by
  let Y := fun s => centralState (u s).1 (u s).2
  have hC : ContinuousOn Y (Icc 0 T) := fun s hs =>
    (proposition22_central_pairs (hu s (ha.trans_le hs.1)).2 (hu s (ha.trans_le hs.1)).1).2.1.continuousAt.continuousWithinAt
  apply tube_of_fiber (compact_arc hC) (SourceArcSetGeometry.arcSet_nonempty hT Y) _ hg
  · rintro z ⟨t,ht,θ,_,rfl⟩ he
    have heq : Intrinsic.R (u t).1 (u t).2=Rout := by
      simpa only [Y,radius_rotation,radius_central] using he
    exact (rotated_rate (Circle.exp θ) (hu t (ha.trans_le ht.1)).2 (hu t (ha.trans_le ht.1)).1 (hODE t ht.1)).trans (congrArg Outgoing.g heq)
  · rintro z ⟨t,ht,θ,_,rfl⟩
    exact (SourceArcCenteredReference.properties (Circle.exp θ) (hu t (ha.trans_le ht.1)).2 (hu t (ha.trans_le ht.1)).1).1

end EulerLean.Vortex.SourceSectionRateTube
