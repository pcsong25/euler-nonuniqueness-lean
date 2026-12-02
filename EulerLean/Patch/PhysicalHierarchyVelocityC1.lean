import EulerLean.Patch.OffSourceVelocityC1
import EulerLean.Patch.PhysicalHierarchyGradientC1
import EulerLean.Patch.HierarchyExteriorSpatialRegularity
import EulerLean.Patch.CenteredVelocityC1

/-!
# Actual remote hierarchy velocity on the original physical time slab

Source PDF pp.30--32, the qualitative exterior-field input to Section 3.2.
The literal field retains all four signed tags of every OTHER hierarchy
index through the inclusive cutoff. It excludes the ENTIRE modeled
configuration, and therefore does not include its three companion tags.

Initial one/Top membership and SAME exact transport first derive closed
joint continuity of every actual canonical tag and hence the finite
remote field. Actual stopped carriers give compact active off-pole tubes.
The original-kernel transport FTC gives C1 of the base velocity along the
original AC reference, while actual gradient C1 and spatial segment FTC
reconstruct C1 of the entire remote velocity in the moving frame. The
inverse coordinate map then yields the original physical statement.
Actual current L1 and the proved source gap also give spatial infinity
at EVERY closed time.

The reference is honestly supplied as AC/ interior C1; no reference jet,
current norm, field decomposition, assigned derivative, endpoint time
jet, exterior time-infinity or constructed stopped regime is assumed.
Closed continuity of higher spatial jets is not asserted by this leaf.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchyVelocityC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

theorem continuousOn_velocity {T : ℝ} (hT : 0 ≤ T) (q L : ℝ) (N n : ℕ)
    (ε : Fin 4 → ℝ) {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume) :
    ContinuousOn (fun p : ℝ × Plane =>
      HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
  let J := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hTag (k : ℕ) (hk : k ∈ J) (j : Fin 4) :
      ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (μ k j p.1) p.2)
        (Icc (0 : ℝ) T ×ˢ univ) := by
    have hh := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT
      (fun _ => 1) (μ := fun _ => μ k j) (μ₀ := fun _ => μ₀ k j) hflow
      (fun _ => htr k (hkN k hk) j) (fun _ => h1 k (hkN k hk) j)
      (fun _ => hTop k (hkN k hk) j)
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ))
        (fun _ : Unit => μ k j)=μ k j := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hh.1
  exact continuousOn_finsetSum _ (fun k hk => continuousOn_finsetSum _
    (fun j (_ : j ∈ Finset.univ) => (hTag k hk j).const_smul (Scales.Gamma q L k*ε j)))

theorem velocity_gradient_c1 {T L δ : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (q : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    {Z : ℝ → Plane} (hZ : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    let S := PhysicalCanonicalGradientC1.domain T L δ n Z
    let V (p : ℝ × Plane) := HierarchyExteriorFiniteGradient.field q L N n ε
      (fun k j => μ k j p.1) p.2
    ContinuousOn V (Icc (0 : ℝ) T ×ˢ univ) ∧ IsOpen S ∧
      ContDiffOn ℝ 1 V S ∧
      ContDiffOn ℝ 1 (PhysicalHierarchyGradientC1.gradient q L N n ε μ) S ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x))
          (Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n)) := by
  let S := PhysicalCanonicalGradientC1.domain T L δ n Z
  let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let b (t : ℝ) := Z t+(Scales.R L n : Plane)
  let r := 2*δ*Scales.R L n
  have hInit (k : ℕ) (hk : k ≤ N) (j : Fin 4) := memLp_one_iff_integrable.mp (h1 k hk j)
  have hG := PhysicalHierarchyGradientC1.gradient_c1_material hT hL hδ hδmax q N n ε
    hZ hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit hc hμ hcarrier
  have hCurrent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    memLp_one_iff_integrable.mp (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr k hk j) (h1 k hk j) t ht).1
  have hD (p : ℝ × Plane) (hp : p ∈ S) : DifferentiableAt ℝ (V p.1) p.2 :=
    (HierarchyExteriorSpatialRegularity.field_differentiable_div_curl hL hδ hδmax ε
      (fun k j => μ k j p.1) (Z p.1) p.2 (hCurrent p.1 ⟨hp.1.1.le,hp.1.2.le⟩)
      (hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩) (Metric.ball_subset_closedBall hp.2)).1
  have hSmooth (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :=
    (HierarchyExteriorSpatialRegularity.spatially_smooth (q := q) (n := n) hL hδ hδmax ε
      (fun k j => μ k j t) (Z t) (hCurrent t ht) (hcarrier t ht)).1
  refine ⟨continuousOn_velocity hT.le q L N n ε hflow μ μ₀ htr h1 hTop,hG.1,?_,hG.2.1,hSmooth⟩
  by_cases hr0 : 0 < r
  · have hZc : ContinuousOn Z (Icc (0 : ℝ) T) := by
      simpa only [uIcc_of_le hT.le] using hZ.continuousOn
    have hbC : ContinuousOn b (Icc (0 : ℝ) T) := hZc.add continuousOn_const
    have hbAC : AbsolutelyContinuousOnInterval b 0 T :=
      hZ.add ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (Scales.R L n : Plane))).contDiffOn.absolutelyContinuousOnInterval)
    have hb1 : ContDiffOn ℝ 1 b (Ioo 0 T) := hZ1.add contDiffOn_const
    let J := (Finset.range (N+1)).erase n
    have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    have hBaseTag (k : ℕ) (hk : k ∈ J) (j : Fin 4) :
        ContDiffOn ℝ 1 (fun t => canonicalVelocity (μ k j t) (b t)) (Ioo 0 T) := by
      obtain ⟨K,hK,hgap,hTube⟩ := StoppedHierarchyTube.exists_compact_active_tube hL hδ hδmax
        (Finset.mem_erase.mp hk).1.symm hbC hZc
        (fun t _ => Metric.mem_closedBall_self hr0.le) (fun t ht => hcarrier t ht k (hkN k hk) j)
      exact (OffSourceVelocityC1.canonical_velocity_c1 hT hK hgap hbAC hb1
        hflow hΩtr hΩ1 hΩTop (htr k (hkN k hk) j) (hInit k (hkN k hk) j)
        (hc k (hkN k hk) j) (hμ k (hkN k hk) j) hTube).2.2.2.2.2.2
    have hBase : ContDiffOn ℝ 1 (fun t => V t (b t)) (Ioo 0 T) :=
      ContDiffOn.sum (fun k hk => ContDiffOn.sum (fun j (_ : j ∈ Finset.univ) =>
        (hBaseTag k hk j).const_smul (Scales.Gamma q L k*ε j)))
    let W (t : ℝ) (z : Plane) := V t (b t+z)
    let U := Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r
    let F (p : ℝ × Plane) := (p.1,b p.1+p.2)
    have hF : ContDiffOn ℝ 1 F U := contDiffOn_fst.prodMk
      ((hb1.comp contDiffOn_fst (fun _ hp => hp.1)).add contDiffOn_snd)
    have hMap (p : ℝ × Plane) (hp : p ∈ U) : F p ∈ S := by
      exact ⟨hp.1,by simpa only [F,b,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hp.2⟩
    have hWD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : DifferentiableOn ℝ (W t) (Metric.ball 0 r) := by
      intro z hz
      exact ((hD (F (t,z)) (hMap (t,z) ⟨ht,hz⟩)).comp z
        (differentiableAt_id.const_add (b t))).differentiableWithinAt
    have hEq (p : ℝ × Plane) (hp : p ∈ U) :
        fderiv ℝ (W p.1) p.2=PhysicalHierarchyGradientC1.gradient q L N n ε μ (F p) := by
      have hh := (hD (F p) (hMap p hp)).hasFDerivAt.comp p.2 ((hasFDerivAt_id p.2).const_add (b p.1))
      simpa only [W,F,V,Function.comp_def,id_eq,PhysicalHierarchyGradientC1.gradient,
        ContinuousLinearMap.comp_id] using hh.fderiv
    have hWG : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (W p.1) p.2) U :=
      (hG.2.1.comp hF hMap).congr hEq
    have hCentered := CenteredVelocityC1.contDiffOn_centered isOpen_Ioo hr0 hWD hWG
    have hWC : ContDiffOn ℝ 1 (fun p : ℝ × Plane => W p.1 p.2) U := by
      have hh := hCentered.add (hBase.comp contDiffOn_fst (fun _ hp => hp.1))
      apply hh.congr
      intro p _
      simp only [W,Function.comp_apply,add_zero,sub_add_cancel]
    let B (p : ℝ × Plane) := (p.1,p.2-b p.1)
    have hB : ContDiffOn ℝ 1 B S := contDiffOn_fst.prodMk
      (contDiffOn_snd.sub (hb1.comp contDiffOn_fst (fun _ hp => hp.1)))
    have hBMap (p : ℝ × Plane) (hp : p ∈ S) : B p ∈ U :=
      ⟨hp.1,by simpa only [B,b,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2⟩
    apply (hWC.comp hB hBMap).congr
    intro p _
    change V p.1 p.2=V p.1 (b p.1+(p.2-b p.1))
    congr 1
    abel
  · have hEmpty : S=∅ := by
      ext p
      simp only [S,PhysicalCanonicalGradientC1.domain,mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
      intro _ hp
      exact (not_lt_of_ge (le_of_not_gt hr0)) (dist_nonneg.trans_lt hp)
    change ContDiffOn ℝ 1 (fun p : ℝ × Plane => V p.1 p.2) S
    rw [hEmpty]
    exact contDiffOn_empty

end EulerLean.Patch.PhysicalHierarchyVelocityC1
