import EulerLean.Patch.HierarchyExteriorOperatorTransport

/-!
# Compact active off-pole tubes from the current stopped geometry

Source: PDF pages30--31, the actual observation and source neighborhoods.
Continuous original observer and reference curves on the CLOSED physical
interval give one genuinely compact image of the time/source-ball product.
Intersecting with the PROVED positive pole gap makes a compact set inside
the actual off-diagonal. Every active current source label belongs AE at
each original time. No tube, source density norm, derivative, trajectory
ODE or future-time extension is assumed. The tube can therefore discharge
the qualitative geometric input of the exact-transport FTC.
-/

noncomputable section
namespace EulerLean.Patch.StoppedHierarchyTube
open Set MeasureTheory Euler

theorem exists_compact_active_tube {T L δ:ℝ} (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n k:ℕ} (hnk:n≠k)
    {a Z:ℝ→Plane} (ha:ContinuousOn a (Icc (0:ℝ) T)) (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    (hobs:∀t∈Icc (0:ℝ) T,a t∈Metric.closedBall
      (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    {μ:ℝ→Plane→ℝ} (hcarrier:∀t∈Icc (0:ℝ) T,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ t y=0):
    ∃K:Set (Plane×Plane),IsCompact K ∧ K⊆OffSourceGradientTransport.offDiagonal ∧
      ∀t∈Icc (0:ℝ) T,∀ᵐy ∂(volume:Measure Plane),μ t y≠0→(a t,y)∈K:=by
  let D:Set (ℝ×Plane):=Icc (0:ℝ) T ×ˢ Metric.closedBall (0:Plane) (δ*Scales.R L k)
  let F:ℝ×Plane→Plane×Plane:=fun p=>(a p.1,Z p.1+(Scales.R L k:Plane)+p.2)
  have hF:ContinuousOn F D:=by
    dsimp only [F]
    exact (ha.comp continuous_fst.continuousOn (fun _ hp=>hp.1)).prodMk
      (((hZ.comp continuous_fst.continuousOn (fun _ hp=>hp.1)).add continuousOn_const).add
        continuous_snd.continuousOn)
  have hImage:IsCompact (F ''D):=
    (isCompact_Icc.prod (isCompact_closedBall (0:Plane) (δ*Scales.R L k))).image_of_continuousOn hF
  let gap:=max (Scales.R L n) (Scales.R L k)/2
  have hgap:0<gap:=half_pos ((Scales.R_pos L n).trans_le (le_max_left _ _))
  let K:Set (Plane×Plane):=(F ''D)∩{p|gap≤‖p.1-p.2‖}
  refine ⟨K,hImage.inter_right (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm),?_,?_⟩
  · intro p hp
    exact norm_pos_iff.mp (hgap.trans_le hp.2)
  · intro t ht
    have hg:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnk
      (Z t) (a t) (hobs t ht) (hcarrier t ht)
    filter_upwards [hcarrier t ht,hg] with y hy hs hn
    have hmem:y∈Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k):=by
      by_contra hout
      exact hn (hy hout)
    have hz:y-(Z t+(Scales.R L k:Plane))∈Metric.closedBall (0:Plane) (δ*Scales.R L k):=by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hmem
    refine ⟨⟨(t,y-(Z t+(Scales.R L k:Plane))),⟨ht,hz⟩,?_⟩,hs hn⟩
    dsimp only [F]
    congr 1
    abel

/-- One family of actual compact tubes covers all four tags of every other
inclusive physical index. Only the current stopped carriers are supplied. -/
theorem exists_hierarchy_tubes {T L δ:ℝ} (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (N n:ℕ)
    {a Z:ℝ→Plane} (ha:ContinuousOn a (Icc (0:ℝ) T)) (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    (hobs:∀t∈Icc (0:ℝ) T,a t∈Metric.closedBall
      (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ)
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0):
    ∃K:ℕ→Fin 4→Set (Plane×Plane),
      (∀k∈(Finset.range (N+1)).erase n,∀j,IsCompact (K k j)) ∧
      (∀k∈(Finset.range (N+1)).erase n,∀j,K k j⊆OffSourceGradientTransport.offDiagonal) ∧
      ∀t∈Icc (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀j,
        ∀ᵐy ∂(volume:Measure Plane),μ k j t y≠0→(a t,y)∈K k j:=by
  classical
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  have hExists (k:ℕ) (hk:k∈s) (j:Fin 4):=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    exact exists_compact_active_tube hL hδ hδmax (Finset.mem_erase.mp hk).1.symm
      ha hZ hobs (fun t ht=>hcarrier t ht k hkN j)
  let K:ℕ→Fin 4→Set (Plane×Plane):=fun k j=>
    if hk:k∈s then Classical.choose (hExists k hk j) else ∅
  have hProps (k:ℕ) (hk:k∈s) (j:Fin 4):
      IsCompact (K k j) ∧ K k j⊆OffSourceGradientTransport.offDiagonal ∧
        ∀t∈Icc (0:ℝ) T,∀ᵐy ∂(volume:Measure Plane),μ k j t y≠0→(a t,y)∈K k j:=by
    dsimp only [K]
    rw [dif_pos hk]
    exact Classical.choose_spec (hExists k hk j)
  exact ⟨K,fun k hk j=>(hProps k hk j).1,fun k hk j=>(hProps k hk j).2.1,
    fun t ht k hk j=>(hProps k hk j).2.2 t ht⟩

end EulerLean.Patch.StoppedHierarchyTube
