import EulerLean.Patch.OffSourceGradientOperatorRows

/-!
# One compact active pair tube for separated moving balls

Source PDF pp.30--32, the same-index companion geometry for (4.5).
Two actual continuous center paths and a strict center-separation margin
construct ONE compact pair image before ALL closed times and receiving
offsets. The original current source carrier supplies its active points.
Every pair has the genuine positive gap ell-r-s. No supplied compact set,
off-pole certificate, norm, derivative, centroid ODE or hierarchy-index
inequality is assumed. Thus the result also applies to same-index tags.
-/

noncomputable section
namespace EulerLean.Patch.SeparatedMovingBallTube
open Set MeasureTheory Euler

theorem exists_compact_active_tube {T r s ell : ℝ} (hmargin : r+s < ell)
    {a b : ℝ → Plane} (ha : ContinuousOn a (Icc (0 : ℝ) T))
    (hb : ContinuousOn b (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖a t-b t‖)
    {μ : ℝ → Plane → ℝ} (hcarrier : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (b t) s → μ t y=0) :
    ∃ K : Set (Plane × Plane), IsCompact K ∧ K ⊆ OffSourceGradientTransport.offDiagonal ∧
      (∀ p ∈ K, ell-r-s ≤ ‖p.1-p.2‖) ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ z ∈ Metric.closedBall (0 : Plane) r,
        ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t+z,y) ∈ K := by
  let D : Set (ℝ × (Plane × Plane)) := Icc (0 : ℝ) T ×ˢ
    (Metric.closedBall (0 : Plane) r ×ˢ Metric.closedBall (0 : Plane) s)
  let F : ℝ × (Plane × Plane) → Plane × Plane := fun p => (a p.1+p.2.1,b p.1+p.2.2)
  have hap : ContinuousOn (fun p : ℝ × (Plane × Plane) => a p.1) D :=
    ha.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hbp : ContinuousOn (fun p : ℝ × (Plane × Plane) => b p.1) D :=
    hb.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hF : ContinuousOn F D :=
    (hap.add (continuous_fst.comp continuous_snd).continuousOn).prodMk
      (hbp.add (continuous_snd.comp continuous_snd).continuousOn)
  have hCompact : IsCompact (F '' D) :=
    (isCompact_Icc.prod ((isCompact_closedBall (0 : Plane) r).prod
      (isCompact_closedBall (0 : Plane) s))).image_of_continuousOn hF
  have hGap : ∀ p ∈ F '' D, ell-r-s ≤ ‖p.1-p.2‖ := by
    rintro _ ⟨⟨t,z,w⟩,⟨ht,hz,hw⟩,rfl⟩
    have hzr : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    have hws : ‖w‖ ≤ s := by simpa only [Metric.mem_closedBall,dist_zero_right] using hw
    have htri := dist_triangle4 (a t) (a t+z) (b t+w) (b t)
    simp only [dist_eq_norm,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,add_sub_cancel_left] at htri
    have htsep := hsep t ht
    change ell-r-s ≤ ‖(a t+z)-(b t+w)‖
    simp only [sub_add_eq_sub_sub]
    linarith only [htri,hzr,hws,htsep]
  refine ⟨F '' D,hCompact,?_,hGap,?_⟩
  · intro p hp
    exact norm_pos_iff.mp ((by linarith only [hmargin] : 0 < ell-r-s).trans_le (hGap p hp))
  · intro t ht z hz
    filter_upwards [hcarrier t ht] with y hy hn
    have hymem : y ∈ Metric.closedBall (b t) s := by
      by_contra hout
      exact hn (hy hout)
    refine ⟨(t,z,y-b t),⟨ht,hz,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hymem
    · dsimp only [F]
      congr 1
      abel

end EulerLean.Patch.SeparatedMovingBallTube
