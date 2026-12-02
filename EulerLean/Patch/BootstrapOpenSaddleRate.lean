import EulerLean.Vortex.SourceSaddleRateDifference

/-! The physical averaged saddle coefficient is continuous on an open neighborhood
of the closed source box. Its spatial derivative is integrated along the actual
segment, including segments based at a boundary point of the box. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOpenSaddleRate
open Set Filter MeasureTheory Vortex SourceSaddleRateDifference
open scoped Topology Interval

private def good : Set Shape := {x | ContDiffAt ℝ 1 coordinateRate x}
private theorem good_open : IsOpen good := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (show ContDiffAt ℝ 1 coordinateRate x from hx).eventually (by simp)

/-- Every intervening shape belongs to the open smooth locus. -/
def Domain : Set (Shape×Shape) := {z | ∀v∈Icc (0:ℝ) 1,SourceSaddleRateDifference.segment z.1 z.2 v∈good}

private theorem seg_cont : Continuous (fun zv:(Shape×Shape)×ℝ=>SourceSaddleRateDifference.segment zv.1.1 zv.1.2 zv.2):=by
  unfold SourceSaddleRateDifference.segment
  fun_prop

theorem isOpen_domain : IsOpen Domain := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  let U:=(fun zv:(Shape×Shape)×ℝ=>SourceSaddleRateDifference.segment zv.1.1 zv.1.2 zv.2) ⁻¹' good
  have hy:({z}:Set _)×ˢIcc (0:ℝ) 1⊆U:=by
    rintro ⟨k,t⟩ ⟨hk,ht⟩
    have he:k=z:=hk
    subst k
    exact hz t ht
  obtain ⟨V,W,hV,_,hZ,hI,hinc⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc
    (good_open.preimage seg_cont) hy
  exact mem_of_superset (hV.mem_nhds (hZ (mem_singleton z))) (fun k hk v hv=>hinc (a:=(k,v)) ⟨hk,hI hv⟩)

theorem box_subset : smallSaddleBox×ˢsmallSaddleBox ⊆ Domain := by
  rintro ⟨p,q⟩ ⟨hp,hq⟩ t ht
  have hconv:Convex ℝ smallSaddleBox:=(convex_Icc (𝕜:=ℝ) _ _).prod ((convex_Icc (𝕜:=ℝ) _ _).prod (convex_Icc (𝕜:=ℝ) _ _))
  have hs:SourceSaddleRateDifference.segment p q t∈smallSaddleBox:=by
    convert hconv hq hp (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1) using 1
    dsimp only [SourceSaddleRateDifference.segment];simp only [sub_smul,one_smul,smul_sub];abel
  let y:=SourceSaddleRateDifference.segment p q t
  change ContDiffAt ℝ 1 coordinateRate y
  exact (coordinateRate_smallChart_smooth_pos y.1 y.2.1 y.2.2
    (abs_le.mpr ⟨by linarith [hs.1.1],by linarith [hs.1.2]⟩)
    (abs_le.mpr ⟨by linarith [hs.2.1.1],hs.2.1.2⟩)
    (abs_le.mpr ⟨by linarith [hs.2.2.1],hs.2.2.2⟩)).1.of_le (by decide)

private theorem average_cont {z:Shape×Shape} (hz:z∈Domain):
    ContinuousAt (Function.uncurry average) z:=by
  obtain ⟨r,hr,hrD⟩:=Metric.mem_nhds_iff.mp (isOpen_domain.mem_nhds hz)
  let K:=Metric.closedBall z (r/2)
  have hK:IsCompact K:=isCompact_closedBall ..
  have hKD:K⊆Domain:=(Metric.closedBall_subset_ball (half_lt_self hr)).trans hrD
  let F:=fun k:Shape×Shape=>fun t:ℝ=>fderiv ℝ coordinateRate (SourceSaddleRateDifference.segment k.1 k.2 t)
  have hj:ContinuousOn (Function.uncurry F) (K×ˢIcc (0:ℝ) 1):=by
    rintro ⟨k,t⟩ ⟨hk,ht⟩
    have h:ContDiffAt ℝ 1 coordinateRate (SourceSaddleRateDifference.segment k.1 k.2 t):=hKD hk t ht
    exact ((h.fderiv_right (m:=0) (by simp)).continuousAt.comp (f:=fun kv:(Shape×Shape)×ℝ=>SourceSaddleRateDifference.segment kv.1.1 kv.1.2 kv.2) seg_cont.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩:=(hK.prod isCompact_Icc).exists_bound_of_continuousOn hj
  have hKn:K∈𝓝 z:=Metric.closedBall_mem_nhds _ (half_pos hr)
  apply intervalIntegral.continuousAt_of_dominated_interval (F:=F) (bound:=fun _=>M)
  · filter_upwards [hKn] with k hk
    have hc:ContinuousOn (F k) (Icc (0:ℝ) 1):=hj.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht=>⟨hk,ht⟩)
    rw [uIoc_of_le zero_le_one]
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hKn] with k hk
    apply ae_of_all
    intro t ht
    exact hM (k,t) ⟨hk,Ioc_subset_Icc_self ((uIoc_of_le (zero_le_one : (0:ℝ)≤1)) ▸ ht)⟩
  · exact intervalIntegrable_const
  · apply ae_of_all
    intro t ht
    have hs:ContDiffAt ℝ 1 coordinateRate (SourceSaddleRateDifference.segment z.1 z.2 t):=hz t (Ioc_subset_Icc_self ((uIoc_of_le (zero_le_one : (0:ℝ)≤1)) ▸ ht))
    exact (hs.fderiv_right (m:=0) (by simp)).continuousAt.comp (f:=fun k:Shape×Shape=>SourceSaddleRateDifference.segment k.1 k.2 t) (by unfold SourceSaddleRateDifference.segment;fun_prop)

theorem effective_continuous : ContinuousOn (Function.uncurry effectiveRate) Domain:=by
  intro z hz
  have hp:ContDiffAt ℝ 1 coordinateRate z.1:=by
    have ht:=hz 1 ⟨zero_le_one,le_rfl⟩
    simpa [SourceSaddleRateDifference.segment,good] using ht
  exact ((hp.continuousAt.comp continuous_fst.continuousAt).add ((continuous_snd.snd.fst.continuousAt).mul
    ((average_cont hz).clm_apply (continuousAt_const (y:=((0,1,0):Shape)))))).continuousWithinAt (s:=Domain)

end EulerLean.Patch.BootstrapOpenSaddleRate
