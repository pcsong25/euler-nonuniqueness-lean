import EulerLean.Patch.StoppedHierarchyTube

/-!
# One compact active tube for every stopped observation offset

Source: PDF pages30--31. The CLOSED time interval and BOTH closed offset
balls have one compact product image under the SAME reference curve.
The actual stopped gap is imposed by intersection only AFTER it is proved
from the current receiving/source balls. The resulting compact off-pole
set covers EVERY closed observation offset and active source at EVERY
original time, before a parameter-dependent cutoff is chosen.

This provides the uniform geometric input for actual joint parameter
continuity. No supplied compact tube, density norm, material derivative,
reference ODE, parameter smoothing or future-time extension is used.
-/

noncomputable section
namespace EulerLean.Patch.StoppedHierarchyOffsetTube
open Set MeasureTheory Euler

theorem exists_compact_offset_tube {T L δ:ℝ} (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n k:ℕ} (hnk:n≠k)
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {μ:ℝ→Plane→ℝ} (hcarrier:∀t∈Icc (0:ℝ) T,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ t y=0):
    ∃K:Set (Plane×Plane),IsCompact K ∧ K⊆OffSourceGradientTransport.offDiagonal ∧
      ∀t∈Icc (0:ℝ) T,∀z∈Metric.closedBall (0:Plane) (2*δ*Scales.R L n),
        ∀ᵐy ∂(volume:Measure Plane),μ t y≠0→(Z t+(Scales.R L n:Plane)+z,y)∈K:=by
  let D:Set (ℝ×(Plane×Plane)):=Icc (0:ℝ) T ×ˢ
    (Metric.closedBall (0:Plane) (2*δ*Scales.R L n) ×ˢ
      Metric.closedBall (0:Plane) (δ*Scales.R L k))
  let F:ℝ×(Plane×Plane)→Plane×Plane:=fun p=>
    (Z p.1+(Scales.R L n:Plane)+p.2.1,Z p.1+(Scales.R L k:Plane)+p.2.2)
  have hZp:ContinuousOn (fun p:ℝ×(Plane×Plane)=>Z p.1) D:=
    hZ.comp continuous_fst.continuousOn (fun _ hp=>hp.1)
  have hF:ContinuousOn F D:=by
    dsimp only [F]
    exact ((hZp.add continuousOn_const).add (continuous_fst.comp continuous_snd).continuousOn).prodMk
      ((hZp.add continuousOn_const).add (continuous_snd.comp continuous_snd).continuousOn)
  have hImage:IsCompact (F ''D):=
    (isCompact_Icc.prod ((isCompact_closedBall (0:Plane) (2*δ*Scales.R L n)).prod
      (isCompact_closedBall (0:Plane) (δ*Scales.R L k)))).image_of_continuousOn hF
  let gap:=max (Scales.R L n) (Scales.R L k)/2
  have hgap:0<gap:=half_pos ((Scales.R_pos L n).trans_le (le_max_left _ _))
  let K:Set (Plane×Plane):=(F ''D)∩{p|gap≤‖p.1-p.2‖}
  refine ⟨K,hImage.inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm),?_,?_⟩
  · intro p hp
    exact norm_pos_iff.mp (hgap.trans_le hp.2)
  · intro t ht z hz
    have hobs:Z t+(Scales.R L n:Plane)+z∈Metric.closedBall
        (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    have hg:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnk
      (Z t) (Z t+(Scales.R L n:Plane)+z) hobs (hcarrier t ht)
    filter_upwards [hcarrier t ht,hg] with y hy hs hn
    have hmem:y∈Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
      by_contra hout
      exact hn (hy hout)
    have hyoffset:y-(Z t+(Scales.R L k:Plane))∈Metric.closedBall (0:Plane) (δ*Scales.R L k):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hmem
    refine ⟨⟨(t,(z,y-(Z t+(Scales.R L k:Plane)))),⟨ht,hz,hyoffset⟩,?_⟩,hs hn⟩
    dsimp only [F]
    congr 1
    abel

end EulerLean.Patch.StoppedHierarchyOffsetTube
