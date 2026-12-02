import EulerLean.Patch.BootstrapArcCoordinates
import EulerLean.Vortex.SourceSectionRateTube

/-! First section inside a prescribed reference horizon. The two strict
radial signs and the entry orientation are uniform on the rotation orbit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapArcFirstWindow
open Set Vortex ConfigurationField SourceSectionRadius
open RotationNormalization BootstrapSectionTimes

private theorem rotation_distance (Q : Circle) (x y : Configuration) :
    ‖rotateConfiguration Q x-rotateConfiguration Q y‖ = ‖x-y‖ := by
  calc
    _ = ‖(Q:ℂ) • (x-y)‖ := by
      congr 1
      funext i
      exact ((rotation Q).map_sub (x i) (y i)).symm
    _ = ‖(Q:ℂ)‖ * ‖x-y‖ := norm_smul (Q:ℂ) (x-y)
    _ = _ := by rw [Circle.norm_coe,one_mul]

theorem exists_window {Z : ℝ → Configuration} {Ta T Rout ε : ℝ} (hTa : 0 < Ta)
    (hT : Ta < T) (hZ : ContinuousOn Z (Icc (0:ℝ) T))
    (hMono : StrictMonoOn (fun s => radius (Z s)) (Icc 0 T)) (hRoot : radius (Z Ta) = Rout)
    (hε : 0 < ε) :
    ∃ b > (0:ℝ), b < ε ∧ b < Ta ∧ Ta+b < T ∧ ∃ ξ > (0:ℝ),
      ∀ (Q : Circle) (Y : ℝ → Configuration),
      ContinuousOn (fun s => radius (Y s)) (Icc 0 (Ta+b)) →
      (∀ s ∈ Icc 0 (Ta+b), ‖Y s-rotateConfiguration Q (Z s)‖ < ξ) →
      ∃ u ∈ Ioo (Ta-b) (Ta+b), radius (Y u)=Rout ∧ (∀ s ∈ Ico 0 u, radius (Y s)≠Rout) ∧
        |u-Ta| < ε ∧ ‖Y u-rotateConfiguration Q (Z Ta)‖ < ε := by
  have ha : Ta ∈ Icc (0:ℝ) T := ⟨hTa.le,hT.le⟩
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hZ Ta ha) (ε/2) (half_pos hε)
  let b := min (min (Ta/2) ((T-Ta)/2)) (min (δ/2) (ε/2))
  have hb : 0 < b := lt_min (lt_min (half_pos hTa) (half_pos (sub_pos.mpr hT)))
    (lt_min (half_pos hδ) (half_pos hε))
  have hbTa : b < Ta := ((min_le_left _ _).trans (min_le_left (Ta/2) ((T-Ta)/2))).trans_lt (half_lt_self hTa)
  have hbd : b ≤ (T-Ta)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hbend : Ta+b < T := by linarith only [hbd,hT]
  have hbδ : b < δ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hbε : b < ε := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  have hleft : Ta-b ∈ Icc (0:ℝ) T := ⟨sub_nonneg.mpr hbTa.le,(sub_le_self _ hb.le).trans hT.le⟩
  have hright : Ta+b ∈ Icc (0:ℝ) T := ⟨add_nonneg hTa.le hb.le,hbend.le⟩
  let m := min (Rout-radius (Z (Ta-b))) (radius (Z (Ta+b))-Rout)
  have hm : 0 < m := by
    apply lt_min
    · rw [←hRoot]; exact sub_pos.mpr (hMono hleft ha (sub_lt_self _ hb))
    · rw [←hRoot]; exact sub_pos.mpr (hMono ha hright (lt_add_of_pos_right _ hb))
  let K := SourceArcSetGeometry.arcSet T Z
  have hK : IsCompact K := SourceSectionRateTube.compact_arc hZ
  have hCompact : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨σ,hσ,hvalue⟩ := Metric.uniformContinuousOn_iff.mp
    (hCompact.uniformContinuousOn_of_continuous continuous_radius.continuousOn) m hm
  let ξ := min 1 (min σ (ε/2))
  refine ⟨b,hb,hbε,hbTa,hbend,ξ,lt_min zero_lt_one (lt_min hσ (half_pos hε)),?_⟩
  intro Q Y hYC hclose
  obtain ⟨θ,hθ,hQ⟩ := BootstrapArcCoordinates.bounded_angle Q
  have hval (s : ℝ) (hs : s ∈ Icc 0 (Ta+b)) : |radius (Y s)-radius (Z s)| < m := by
    have hz : rotateConfiguration Q (Z s) ∈ K :=
      ⟨s,⟨hs.1,hs.2.trans hbend.le⟩,θ,hθ,by rw [hQ]⟩
    have hd : dist (Y s) (rotateConfiguration Q (Z s)) < ξ := by simpa only [dist_eq_norm] using hclose s hs
    have hY := Metric.mem_cthickening_of_dist_le _ _ 1 K hz (hd.le.trans (min_le_left _ _))
    have hh := hvalue _ hY _ (Metric.self_subset_cthickening _ hz)
      (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [Real.dist_eq,radius_rotation] at hh
  have hab : Ta-b ≤ Ta+b := by linarith
  have hneg (s : ℝ) (hs : s ∈ Icc (0:ℝ) (Ta-b)) : radius (Y s) < Rout := by
    have hm₁ := hMono.monotoneOn (show s ∈ Icc (0:ℝ) T from ⟨hs.1,hs.2.trans hleft.2⟩) hleft hs.2
    have hh := (abs_lt.mp (hval s ⟨hs.1,hs.2.trans hab⟩)).2
    linarith only [hm₁,hh,min_le_left (Rout-radius (Z (Ta-b))) (radius (Z (Ta+b))-Rout)]
  have hpos : Rout < radius (Y (Ta+b)) := by
    have hh := (abs_lt.mp (hval _ ⟨hright.1,le_rfl⟩)).1
    linarith only [hh,min_le_right (Rout-radius (Z (Ta-b))) (radius (Z (Ta+b))-Rout)]
  obtain ⟨v,hv,hvR⟩ := intermediate_value_Icc hab (hYC.mono (Icc_subset_Icc_left hleft.1))
    (show Rout ∈ Icc (radius (Y (Ta-b))) (radius (Y (Ta+b))) from ⟨(hneg _ ⟨hleft.1,le_rfl⟩).le,hpos.le⟩)
  cases hf : first (fun s => radius (Y s)) 0 (Ta+b) Rout with
  | none => exact ((first_eq_none.mp hf) v ⟨hleft.1.trans hv.1,hv.2⟩ hvR).elim
  | some u =>
    obtain ⟨hu,huR,hprior⟩ := (first_spec hYC).mp hf
    have hul : Ta-b < u := lt_of_not_ge (fun h => (hneg u ⟨hu.1,h⟩).ne huR)
    have hur : u < Ta+b := lt_of_le_of_ne hu.2 (fun he => hpos.ne (he ▸ huR).symm)
    have hdist : |u-Ta| < b := abs_lt.mpr ⟨by linarith only [hul],by linarith only [hur]⟩
    have hnorm := hnear (show u ∈ Icc (0:ℝ) T from ⟨hu.1,hu.2.trans hbend.le⟩)
      (show dist u Ta < δ by rw [Real.dist_eq]; exact hdist.trans hbδ)
    rw [dist_eq_norm] at hnorm
    refine ⟨u,⟨hul,hur⟩,huR,hprior,hdist.trans hbε,?_⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub (Y u) (rotateConfiguration Q (Z u)) (rotateConfiguration Q (Z Ta))
    rw [rotation_distance] at htri
    have hnow := (hclose u hu).trans_le ((min_le_right _ _).trans (min_le_right σ (ε/2)))
    linarith only [htri,hnow,hnorm]

end EulerLean.Patch.BootstrapArcFirstWindow
