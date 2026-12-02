import EulerLean.Patch.OffSourceVelocityC1
import EulerLean.Patch.NonselfGradientMixedDerivatives
import EulerLean.Patch.CenteredVelocityC1

/-!
# Joint C1 of the ORIGINAL full nonself velocity, including order zero

Source PDF pp.31--32, the qualitative order-zero prerequisite for (4.5).
Every original remote and companion tag retains its signed physical
coefficient. ONE actual compact active tube per tag derives original
spatial FD and original-K base-point temporal FTC. Actual joint gradient
C1 and genuine spatial segment FTC give centered velocity C1 in the
moving centroid frame. Adding the DERIVED actual base velocity C1, then
actual affine coordinate conversion, proves full physical velocity C1.
No base/time jet, centroid ODE, flow restart or higher-time infinity is
supplied. Actual spatial infinity is also derived from actual gradient
infinity and genuine original spatial differentiability.
-/

noncomputable section
namespace EulerLean.Patch.NonselfVelocityC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem velocity_c1 {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    let S := PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
    let V (p : ℝ × Plane) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j p.1) p.2
    ContDiffOn ℝ 1 V S ∧
      ∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) ((Prod.mk t) ⁻¹' S) := by
  let b (t : ℝ) := centroid (μ n i) t
  let S := PhysicalMovingBallGradientC1.domain T r b
  let V (t : ℝ) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t)
  have hSpatial := NonselfGradientMixedDerivatives.spatial_inputs hT hL hδ hδmax hmargin
    q N n hnN i ε hr hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hRef := TransportedCanonicalReference.bounds (q := 3)
    (M := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  have hTubes := NonselfGradientMixedDerivatives.exists_tag_tubes hL hδ hδmax hmargin i hr
    hRef.1.continuous.continuousOn (fun j => centroid (μ n j)) hb hlocal hsep μ hcarrier hCompCarrier
  let J := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hkn (k : ℕ) (hk : k ∈ J) : k ≠ n := (Finset.mem_erase.mp hk).1
  have hTagD (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i)
      (p : ℝ × Plane) (hp : p ∈ S) : DifferentiableAt ℝ (canonicalVelocity (μ k j p.1)) p.2 := by
    obtain ⟨K,hK,hgap,hTube⟩ := hTubes k hk j hne
    obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
    have hm := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j)
      (memLp_one_iff_integrable.mpr (h1 k hk j)) p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
    exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hm) aemeasurable_id hd
      ((hTube p.1 ⟨hp.1.1.le,hp.1.2.le⟩ p.2 (Metric.ball_subset_closedBall hp.2)).mono
        (fun y hy hn => hKd (p.2,y) (hy hn)))).2.2.differentiableAt
  have hD (p : ℝ × Plane) (hp : p ∈ S) : DifferentiableAt ℝ (V p.1) p.2 := by
    have hRemote := DifferentiableAt.fun_sum (fun k hk => DifferentiableAt.fun_sum
      (fun j (_ : j ∈ Finset.univ) => (hTagD k (hkN k hk) j (Or.inl (hkn k hk)) p hp).const_smul
        (Scales.Gamma q L k*ε j)))
    have hComp := DifferentiableAt.fun_sum (fun (j : Fin 4) (hj : j ∈ Finset.univ.erase i) =>
      (hTagD n hnN j (Or.inr (Finset.mem_erase.mp hj).1) p hp).const_smul (Scales.Gamma q L n*ε j))
    exact hRemote.add hComp
  have hSmooth (t : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (V t) ((Prod.mk t) ⁻¹' S) := by
    have hU : IsOpen ((Prod.mk t) ⁻¹' S) := hSpatial.1.preimage (continuous_const.prodMk continuous_id)
    exact (contDiffOn_infty_iff_fderiv_of_isOpen hU).mpr
      ⟨fun x hx => (hD (t,x) hx).differentiableWithinAt,hSpatial.2.2.1 t⟩
  refine ⟨?_,hSmooth⟩
  by_cases hr0 : 0 < r
  · have hBaseTag (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i) :
        ContDiffOn ℝ 1 (fun t => canonicalVelocity (μ k j t) (b t)) (Ioo 0 T) := by
      obtain ⟨K,hK,hgap,hTube⟩ := hTubes k hk j hne
      have hh := OffSourceVelocityC1.canonical_velocity_c1 hT hK hgap (hCentroid i).2.1
        (hCentroid i).2.2.2.2 hflow hΩtr hΩ1 hΩTop (htr k hk j) (h1 k hk j) (hc k hk j) (hμ k hk j)
        (fun t ht => hTube t ht (b t) (Metric.mem_closedBall_self hr0.le))
      exact hh.2.2.2.2.2.2
    have hBase : ContDiffOn ℝ 1 (fun t => V t (b t)) (Ioo 0 T) :=
      (ContDiffOn.sum (fun k hk => ContDiffOn.sum (fun j (_ : j ∈ Finset.univ) =>
        (hBaseTag k (hkN k hk) j (Or.inl (hkn k hk))).const_smul (Scales.Gamma q L k*ε j)))).add
        (ContDiffOn.sum (fun j hj =>
          (hBaseTag n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).const_smul (Scales.Gamma q L n*ε j)))
    let W (t : ℝ) (z : Plane) := V t (b t+z)
    let U := Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r
    let F (p : ℝ × Plane) := (p.1,b p.1+p.2)
    have hF : ContDiffOn ℝ 1 F U := contDiffOn_fst.prodMk
      (((hCentroid i).2.2.2.2.comp contDiffOn_fst (fun _ hp => hp.1)).add contDiffOn_snd)
    have hMap (p : ℝ × Plane) (hp : p ∈ U) : F p ∈ S := by
      exact ⟨hp.1,by simpa only [F,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hp.2⟩
    have hWD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : DifferentiableOn ℝ (W t) (Metric.ball 0 r) := by
      intro z hz
      exact ((hD (F (t,z)) (hMap (t,z) ⟨ht,hz⟩)).comp z
        ((differentiableAt_id.const_add (b t)))).differentiableWithinAt
    have hEq (p : ℝ × Plane) (hp : p ∈ U) :
        fderiv ℝ (W p.1) p.2=NonselfPhysicalGradientC1.gradient q L N n i ε μ (F p) := by
      have hh := (hD (F p) (hMap p hp)).hasFDerivAt.comp p.2 ((hasFDerivAt_id p.2).const_add (b p.1))
      simpa only [W,F,V,Function.comp_def,id_eq,NonselfPhysicalGradientC1.gradient,ContinuousLinearMap.comp_id] using hh.fderiv
    have hWG : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (W p.1) p.2) U :=
      (hSpatial.2.1.comp hF hMap).congr hEq
    have hCentered := CenteredVelocityC1.contDiffOn_centered isOpen_Ioo hr0 hWD hWG
    have hWC : ContDiffOn ℝ 1 (fun p : ℝ × Plane => W p.1 p.2) U := by
      have hh := hCentered.add (hBase.comp contDiffOn_fst (fun _ hp => hp.1))
      apply hh.congr
      intro p hp
      simp only [W,Function.comp_apply,add_zero,sub_add_cancel]
    let B (p : ℝ × Plane) := (p.1,p.2-b p.1)
    have hB : ContDiffOn ℝ 1 B S := contDiffOn_fst.prodMk
      (contDiffOn_snd.sub ((hCentroid i).2.2.2.2.comp contDiffOn_fst (fun _ hp => hp.1)))
    have hBMap (p : ℝ × Plane) (hp : p ∈ S) : B p ∈ U :=
      ⟨hp.1,by simpa only [B,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2⟩
    apply (hWC.comp hB hBMap).congr
    intro p hp
    change V p.1 p.2=V p.1 (b p.1+(p.2-b p.1))
    congr 1
    abel
  · have hEmpty : S=∅ := by
      ext p
      simp only [S,PhysicalMovingBallGradientC1.domain,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      intro _
      exact fun hp => (not_lt_of_ge (le_of_not_gt hr0)) ((dist_nonneg.trans_lt hp))
    change ContDiffOn ℝ 1 (fun p : ℝ × Plane => V p.1 p.2) S
    rw [hEmpty]
    exact contDiffOn_empty

end EulerLean.Patch.NonselfVelocityC1
