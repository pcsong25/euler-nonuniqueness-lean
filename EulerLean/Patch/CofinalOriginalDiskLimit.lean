import EulerLean.Patch.LimitDiskOrigin
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import EulerLean.Patch.HierarchyQuietSelectedTriggeredInitializationC1
import EulerLean.Patch.StoppedHierarchySeparation

/-! Original Proposition 6.8, printed72: disk geometry on the GIVEN
same diagonal extraction of the actual quiet initial centers. The
physical cutoff is J(sigma(m)), not the subsequence index. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CofinalOriginalDiskLimit
open Set Filter MeasureTheory Euler Vortex Scales
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedTriggeredInitializationC1
open scoped ENNReal Topology

private theorem center_bound {q L B : ℝ} {N : ℕ} (p : Parameters q L B N)
    (hWidth : ∀ n : ℕ,B*ReferenceBox.width q L n≤1/16) (n : Fin (N+1)) (i : Fin 4) :
    ‖centers q L B p (n,i)-(R L n:Plane)‖≤2*d q L n := by
  exact LimitDiskOrigin.source_initial_chart_bound q L n
    ((p.property n).trans (hWidth n)) 0 i

private theorem disk_in_macro {q L B δ : ℝ} {N : ℕ} (p : Parameters q L B N)
    (hWidth : ∀ n : ℕ,B*ReferenceBox.width q L n≤1/16)
    (hMargin : ∀ n : ℕ,a q L n+2*d q L n≤δ*R L n/2)
    (n : Fin (N+1)) (i : Fin 4) :
    Metric.ball (centers q L B p (n,i)) (a q L n) ⊆ Metric.closedBall (R L n:Plane) (δ*R L n/2) := by
  intro x hx
  have hx' : ‖x-centers q L B p (n,i)‖<a q L n := by
    simpa only [Metric.mem_ball,dist_eq_norm] using hx
  have htri := norm_add_le (x-centers q L B p (n,i)) (centers q L B p (n,i)-(R L n:Plane))
  rw [sub_add_sub_cancel] at htri
  rw [Metric.mem_closedBall,dist_eq_norm]
  linarith only [htri,hx',center_bound p hWidth n i,hMargin n]

/-- Actual quiet disks, including the finest index and all four signs,
have disjoint interiors from their original parameter/numerical data. -/
theorem finite_disjoint {q L B ε δ rn η₀ Cvar : ℝ} {degrees : Finset ℕ} {N : ℕ}
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hrn : rn≤1/2)
    (hNum : QuietNumericalData q L B ε δ rn η₀ Cvar degrees) (p : Parameters q L B N)
    (n m : Fin (N+1)) (i j : Fin 4) (hne : ((n:ℕ),i)≠((m:ℕ),j)) :
    Disjoint (Metric.ball (centers q L B p (n,i)) (a q L n))
      (Metric.ball (centers q L B p (m,j)) (a q L m)) := by
  have hWidth : ∀ k : ℕ,B*ReferenceBox.width q L k≤1/16 := fun k => hNum.2.2.2.2.2.2.2.2.2.1 k |>.le
  have hMargin := hNum.2.2.2.2.2.2.2.2.2.2.1
  by_cases hnm : n=m
  · subst m
    have hij : i≠j := by intro h;exact hne (by simp only [h])
    have hs := (CenteredGeometry.source_box_geometry 1 (p.val n) 0 0 0 (by norm_num)
      ((p.property n).trans (hWidth n)) (by norm_num) (by norm_num)).2.2 i j hij
    have hdist : d q L n/2≤dist (centers q L B p (n,i)) (centers q L B p (n,j)) := by
      rw [dist_eq_norm]
      change d q L n/2≤‖((R L n:Plane)+d q L n • CenteredGeometry.configuration 1 (p.val n) 0 0 0 i)-
        ((R L n:Plane)+d q L n • CenteredGeometry.configuration 1 (p.val n) 0 0 0 j)‖
      rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_of_nonneg (d_pos q L n).le]
      nlinarith only [mul_le_mul_of_nonneg_left hs (d_pos q L n).le]
    have he := hNum.2.2.2.1 (n:ℕ)
    have ha : 2*a q L n≤d q L n/2 := by
      unfold a
      nlinarith only [mul_le_mul_of_nonneg_left he.le (d_pos q L n).le,
        mul_le_mul_of_nonneg_left hrn (d_pos q L n).le]
    exact Metric.ball_disjoint_ball (by linarith only [ha,hdist])
  · apply Set.disjoint_left.mpr
    intro x hx hy
    have hxM := disk_in_macro p hWidth hMargin n i hx
    have hyM := disk_in_macro p hWidth hMargin m j hy
    have hx2 : x∈Metric.closedBall ((0:Plane)+(R L n:Plane)) (2*δ*R L n) := by
      simpa only [zero_add] using
        (Metric.closedBall_subset_closedBall (by nlinarith [mul_nonneg hδ (R_pos L n).le]) hxM)
    have hy2 : x∈Metric.closedBall ((0:Plane)+(R L m:Plane)) (δ*R L m) := by
      simpa only [zero_add] using
        (Metric.closedBall_subset_closedBall (by nlinarith [mul_nonneg hδ (R_pos L m).le]) hyM)
    have hD := StoppedHierarchySeparation.ball_gap hNum.1 hδ hδmax
      (show (n:ℕ)≠(m:ℕ) from fun h => hnm (Fin.ext h)) (0:Plane) x x hx2 hy2
    rw [sub_self,norm_zero] at hD
    exact (not_le_of_gt (div_pos ((R_pos L n).trans_le (le_max_left _ _)) (by norm_num))) hD

/-- Geometry of the SAME limiting datum. The center identity is the true
quiet initial formula; no limiting separation or new extraction is input. -/
theorem on_same_extraction {q L B ε δ rn η₀ Cvar : ℝ} {degrees : Finset ℕ}
    (hq : 3≤q) (hδ : 0≤δ) (hδmax : δ≤1/64) (hrn : rn≤1/2)
    (hNum : QuietNumericalData q L B ε δ rn η₀ Cvar degrees)
    (J : ℕ→ℕ) (hJ : Tendsto J atTop atTop)
    (p : ∀ M : ℕ,Parameters q L B (J M))
    {c : ℕ→ℕ→Fin 4→Plane} {b : ℕ→Fin 4→Plane} {σ : ℕ→ℕ} (hσ : StrictMono σ)
    (hcenters : ∀ M n (hn : n≤J M) i,c M n i=centers q L B (p M) (⟨n,Nat.lt_succ_of_le hn⟩,i))
    (hconv : ∀ n i,Tendsto (fun M=>c (σ M) n i) atTop (𝓝 (b n i))) :
    (∀ n i,‖b n i-(R L n:Plane)‖≤2*d q L n) ∧
    (∀ n i m j,(n,i)≠(m,j)→Disjoint (Metric.ball (b n i) (a q L n)) (Metric.ball (b m j) (a q L m))) ∧
    (∀ n i m j,(n,i)≠(m,j)→volume (Metric.closedBall (b n i) (a q L n)∩Metric.closedBall (b m j) (a q L m))=0) ∧
    (∀ ε : ℝ,0<ε→∃ K : ℕ,∀ n≥K,∀ i,Metric.closedBall (b n i) (a q L n)⊆Metric.ball (0:Plane) ε) ∧
    (∀ x : Plane,x≠0→∃ ε : ℝ,0<ε∧∃ K : ℕ,∀ n≥K,∀ i,
      Disjoint (Metric.closedBall (b n i) (a q L n)) (Metric.ball x ε)) ∧
    ¬MemLp (SignedHierarchyData.datum q L b) ⊤ volume := by
  have hJσ := hJ.comp hσ.tendsto_atTop
  have hWidth : ∀ n : ℕ,B*ReferenceBox.width q L n≤1/16 := fun n => hNum.2.2.2.2.2.2.2.2.2.1 n |>.le
  have hbound (n : ℕ) (i : Fin 4) : ‖b n i-(R L n:Plane)‖≤2*d q L n := by
    apply le_of_tendsto ((hconv n i).sub_const (R L n:Plane)).norm
    filter_upwards [hJσ.eventually (eventually_ge_atTop n)] with M hM
    rw [hcenters (σ M) n hM i]
    exact center_bound (p (σ M)) hWidth ⟨n,Nat.lt_succ_of_le hM⟩ i
  have hdisjoint (n : ℕ) (i : Fin 4) (m : ℕ) (j : Fin 4) (hne : (n,i)≠(m,j)) :
      Disjoint (Metric.ball (b n i) (a q L n)) (Metric.ball (b m j) (a q L m)) := by
    apply Metric.ball_disjoint_ball
    apply ge_of_tendsto ((hconv n i).dist (hconv m j))
    filter_upwards [hJσ.eventually (eventually_ge_atTop (max n m))] with M hM
    have hn := (le_max_left n m).trans hM
    have hm := (le_max_right n m).trans hM
    rw [hcenters (σ M) n hn i,hcenters (σ M) m hm j]
    exact (disjoint_ball_ball_iff (a_pos q L n) (a_pos q L m)).mp
      (finite_disjoint hδ hδmax hrn hNum (p (σ M)) ⟨n,Nat.lt_succ_of_le hn⟩ ⟨m,Nat.lt_succ_of_le hm⟩ i j hne)
  have hTail := LimitDiskOrigin.hierarchy_disk_tail hq (L_pos_of_log_eight_le hNum.1) hbound
  exact ⟨hbound,hdisjoint,fun n i m j hne=>LimitDiskGeometry.closed_intersection_null (hdisjoint n i m j hne),
    hTail,LimitDiskOrigin.only_origin_family_accumulation hTail,
    LimitDiskGeometry.not_memLp_top hq (L_pos_of_log_eight_le hNum.1) hdisjoint⟩

end EulerLean.Patch.CofinalOriginalDiskLimit
