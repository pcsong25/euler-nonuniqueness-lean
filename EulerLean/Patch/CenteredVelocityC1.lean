import EulerLean.Euler.LocalStreamFunction
import EulerLean.Patch.CompactScalarExtension
import EulerLean.Imported.LeanPDE.CompactParametricRegularity

/-!
# Centering removes the uncontrolled time-dependent constant velocity

The ORIGINAL spatial derivative is jointly C1 on an open time/ball
cylinder. Genuine segment FTC first identifies V(t,x)-V(t,b) with its
Jacobian integral. Compact-parametric C1 integration then proves joint
C1 of that SAME difference, without any time derivative of V(t,b).
The center b is fixed; no moving-center or endpoint claim is made.
-/
noncomputable section
namespace EulerLean.Patch.CenteredVelocityC1
open Set Filter MeasureTheory Euler
open scoped Topology

/-- Spatial FTC for the original velocity, with genuine segment L1 first. -/
theorem segment_integral_eq_sub {I : Set ℝ} {b x : Plane} {r t : ℝ}
    (hr : 0 < r) {V : ℝ → Plane → Plane}
    (hD : ∀ s ∈ I, DifferentiableOn ℝ (V s) (Metric.ball b r))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (V p.1) p.2)
      (I ×ˢ Metric.ball b r)) (ht : t ∈ I) (hx : x ∈ Metric.ball b r) :
    IntervalIntegrable (fun s : ℝ => fderiv ℝ (V t) (b+s • (x-b)) (x-b)) volume 0 1 ∧
      (∫ s in (0 : ℝ)..1, fderiv ℝ (V t) (b+s • (x-b)) (x-b))=V t x-V t b := by
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    LocalStreamFunction.radial_segment_mem hr hx hs
  have hc : ContinuousOn (fun s : ℝ => fderiv ℝ (V t) (b+s • (x-b)) (x-b))
      (Icc (0 : ℝ) 1) :=
    (hG.comp (continuous_const.prodMk
      (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      (fun s hs => ⟨ht,hmem s hs⟩)).clm_apply continuousOn_const
  have hi : IntervalIntegrable (fun s : ℝ => fderiv ℝ (V t) (b+s • (x-b)) (x-b)) volume 0 1 :=
    (show ContinuousOn _ (uIcc (0 : ℝ) 1) from by simpa only [uIcc_of_le zero_le_one] using hc).intervalIntegrable
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun a : ℝ => V t (b+a • (x-b)))
        (fderiv ℝ (V t) (b+s • (x-b)) (x-b)) s := by
    have hγ : HasDerivAt (fun a : ℝ => b+a • (x-b)) (x-b) s := by
      simpa only [one_smul,id_eq] using ((hasDerivAt_id s).smul_const (x-b)).const_add b
    exact ((hD t ht).differentiableAt (Metric.isOpen_ball.mem_nhds (hmem s hs))).hasFDerivAt.comp_hasDerivAt s hγ
  refine ⟨hi,?_⟩
  simpa only [uIcc_of_le zero_le_one,zero_smul,one_smul,add_zero,add_sub_cancel]
    using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hd s (by simpa only [uIcc_of_le zero_le_one] using hs)) hi

private theorem extend_jacobian {I : Set ℝ} (hI : IsOpen I) {b x : Plane} {r t : ℝ}
    (hr : 0 < r) {G : ℝ × Plane → Plane →L[ℝ] Plane}
    (hG : ContDiffOn ℝ 1 G (I ×ˢ Metric.ball b r)) (ht : t ∈ I)
    (hx : x ∈ Metric.ball b r) :
    ∃ J s F, IsOpen J ∧ t ∈ J ∧ J ⊆ I ∧ 0 < s ∧ s < r ∧ x ∈ Metric.ball b s ∧
      ContDiff ℝ 1 F ∧ EqOn F G (J ×ˢ Metric.ball b s) := by
  let s := (dist x b+r)/2
  have hs : 0 < s := by dsimp only [s];positivity
  have hxr : dist x b < r := hx
  have hxs : x ∈ Metric.ball b s := by change dist x b<s;dsimp only [s];linarith only [hxr]
  have hsr : s < r := by dsimp only [s];linarith only [hxr]
  let K := ({t} : Set ℝ) ×ˢ Metric.closedBall b s
  have hK : IsCompact K := isCompact_singleton.prod (isCompact_closedBall _ _)
  have hKS : K ⊆ I ×ˢ Metric.ball b r := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    have hat : a=t := mem_singleton_iff.mp ha
    exact ⟨hat ▸ ht,lt_of_le_of_lt hy hsr⟩
  obtain ⟨χ,N,hχ,_,hχS,_,hN,hKN,hNS,hχN⟩ :=
    CompactScalarExtension.exists_smooth_cutoff hK (hI.prod Metric.isOpen_ball) hKS
  let F := fun p => χ p • G p
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ I ×ˢ Metric.ball b r
    · exact (hχ.of_le (by norm_num)).contDiffAt.smul
        (hG.contDiffAt ((hI.prod Metric.isOpen_ball).mem_nhds hp))
    · have hz : χ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm => hp (hχS hm))
      have he : F =ᶠ[𝓝 p] fun _ => 0 := hz.mono (fun q hq => by
        change χ q=0 at hq
        change χ q • G q=(0 : Plane →L[ℝ] Plane)
        rw [hq]
        exact zero_smul ℝ (G q))
      exact contDiffAt_const.congr_of_eventuallyEq he
  obtain ⟨δ,hδ,hδN⟩ := hK.exists_thickening_subset_open hN hKN
  let J := Metric.ball t δ ∩ I
  refine ⟨J,s,F,Metric.isOpen_ball.inter hI,⟨Metric.mem_ball_self hδ,ht⟩,
    inter_subset_right,hs,hsr,hxs,hF,?_⟩
  rintro ⟨a,y⟩ ⟨ha,hy⟩
  have hay : (a,y) ∈ N := by
    apply hδN
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(t,y),⟨mem_singleton _,Metric.ball_subset_closedBall hy⟩,?_⟩
    simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0≤dist a t)] using
      (show dist a t<δ from ha.1)
  simp only [F,hχN hay,one_smul]

/-- Joint C1 of the actual centered velocity, without a time jet of the base value. -/
theorem contDiffOn_centered {I : Set ℝ} (hI : IsOpen I) {b : Plane} {r : ℝ}
    (hr : 0 < r) {V : ℝ → Plane → Plane}
    (hD : ∀ t ∈ I, DifferentiableOn ℝ (V t) (Metric.ball b r))
    (hG : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (V p.1) p.2)
      (I ×ˢ Metric.ball b r)) :
    ContDiffOn ℝ 1 (fun p : ℝ × Plane => V p.1 p.2-V p.1 b) (I ×ˢ Metric.ball b r) := by
  intro p hp
  obtain ⟨J,s,F,hJ,hpJ,hJI,hs,hsr,hps,hF,hFG⟩ := extend_jacobian hI hr hG hp.1 hp.2
  let f : (ℝ × Plane) × ℝ → Plane := fun q =>
    F (q.1.1,b+q.2 • (q.1.2-b)) (q.1.2-b)
  have hf : ContDiff ℝ 1 f := by
    exact (hF.comp (by fun_prop)).clm_apply (by fun_prop)
  have hi := PDE.contDiff_integral_compact_parametrization
    (μ := volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) hf continuous_subtype_val
  have he : (fun q : ℝ × Plane => ∫ a : Icc (0 : ℝ) 1, f (q,(a:ℝ)) ∂(volume.comap Subtype.val))
      =ᶠ[𝓝 p] (fun q => V q.1 q.2-V q.1 b) := by
    filter_upwards [(hJ.prod Metric.isOpen_ball).mem_nhds ⟨hpJ,hps⟩] with q hq
    have hqI : q.1 ∈ I := hJI hq.1
    have hqBall : q.2 ∈ Metric.ball b r := (Metric.ball_subset_ball hsr.le) hq.2
    have hm : MeasurePreserving (Subtype.val : Icc (0 : ℝ) 1 → ℝ)
        (volume.comap Subtype.val) (volume.restrict (Icc (0 : ℝ) 1)) :=
      measurePreserving_subtype_coe measurableSet_Icc
    calc
      _ = ∫ a : ℝ in Icc (0 : ℝ) 1, f (q,a) :=
        hm.integral_comp (MeasurableEmbedding.subtype_coe measurableSet_Icc) _
      _ = ∫ a in (0 : ℝ)..1, fderiv ℝ (V q.1) (b+a • (q.2-b)) (q.2-b) := by
        rw [intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc]
        apply setIntegral_congr_fun measurableSet_Icc
        intro a ha
        exact congrArg (fun L : Plane →L[ℝ] Plane => L (q.2-b))
          (hFG ⟨hq.1,LocalStreamFunction.radial_segment_mem hs hq.2 ha⟩)
      _ = _ := (segment_integral_eq_sub hr hD hG.continuousOn hqI hqBall).2
  exact (hi.contDiffAt.congr_of_eventuallyEq he.symm).contDiffWithinAt

end EulerLean.Patch.CenteredVelocityC1
