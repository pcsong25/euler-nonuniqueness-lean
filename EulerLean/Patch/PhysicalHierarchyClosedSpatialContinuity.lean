import EulerLean.Patch.PhysicalHierarchyVelocityC1
import EulerLean.Foundation.HolomorphicFamilyContinuity

/-!
# Actual remote spatial jets through BOTH closed time endpoints

Source PDF pp.30--32, the closed spatial data for the remote exterior
field of all indices OTHER than the entire modeled configuration.
Initial tag one/Top data and SAME original exact transport give actual
closed canonical continuity. The true stopped source gap and current
L1 give genuine spatial differentiability and div/curl zero before
complex conjugation and translation yield a common holomorphic family.
Primary holomorphic-family continuity and fixed linear postcomposition
then give every literal real spatial jet, including order zero.

The PRIMARY global translation identity identifies the original PHYSICAL
iterated Frechet derivatives before continuity congruence. The reference
is only continuous on the original CLOSED slab. Neither a reference jet,
canonical-total decomposition, supplied derivative continuity, endpoint
time jet, time extension, nor temporal infinity is required. No same-index
companion field is inserted. The private subtype-cylinder adapter is the
same elementary topological proof as the existing nonself counterpart;
no private library or frozen production source is modified.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalHierarchyClosedSpatialContinuity
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

private theorem cylinder_continuous {E : Type*} [TopologicalSpace E]
    {I : Set ℝ} {U : Set Plane} {f : ℝ × Plane → E}
    (hC : ContinuousOn (fun p : I × Plane => f (p.1,p.2)) (univ ×ˢ U)) :
    ContinuousOn f (I ×ˢ U) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuousOn_iff_continuous_domRestrict.mp hC).comp
    (show Continuous (fun p : I ×ˢ U =>
      (⟨((⟨p.1.1,p.2.1⟩ : I),p.1.2),⟨mem_univ _,p.2.2⟩⟩ : univ ×ˢ U)) from
      (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

theorem continuous_spatial_jets {T L δ : ℝ} (hT : 0 ≤ T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (q : ℝ) (N n : ℕ) (ε : Fin 4 → ℝ)
    {Z : ℝ → Plane} (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
    let S : Set (ℝ × Plane) := {p | p.1 ∈ Icc (0 : ℝ) T ∧
      p.2 ∈ Metric.ball (Z p.1+(Scales.R L n : Plane)) (2*δ*Scales.R L n)}
    (∀ t ∈ Icc (0 : ℝ) T, ContDiffOn ℝ (⊤ : ℕ∞) (V t)
      (Metric.ball (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n))) ∧
      (∀ ν : ℕ, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (V p.1) p.2) S) := by
  let C := Icc (0 : ℝ) T
  let r := 2*δ*Scales.R L n
  let B : Set Plane := Metric.ball 0 r
  let b (t : ℝ) := Z t+(Scales.R L n : Plane)
  let V (t : ℝ) := HierarchyExteriorFiniteGradient.field q L N n ε (fun k j => μ k j t)
  let W (t : C) (z : Plane) := V t (b t+z)
  let S : Set (ℝ × Plane) := {p | p.1 ∈ C ∧ p.2 ∈ Metric.ball (b p.1) r}
  have hbc : Continuous (fun t : C => b t) :=
    continuousOn_iff_continuous_domRestrict.mp (hZ.add continuousOn_const)
  have hC : ContinuousOn (fun p : ℝ × Plane => V p.1 p.2) (C ×ˢ univ) :=
    PhysicalHierarchyVelocityC1.continuousOn_velocity hT q L N n ε hflow μ μ₀ htr h1 hTop
  have hMapC : Continuous (fun p : C × Plane => ((p.1 : ℝ),b p.1+p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((hbc.comp continuous_fst).add continuous_snd)
  have hWC : Continuous (Function.uncurry W) := by
    have hh := hC.comp_continuous hMapC (fun p => ⟨p.1.property,mem_univ _⟩)
    simpa only [Function.comp_def,Function.uncurry_def,W] using hh
  have hCurrent (t : ℝ) (ht : t ∈ C) (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
    memLp_one_iff_integrable.mp (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr k hk j) (h1 k hk j) t ht).1
  have hHol (t : C) : DifferentiableOn ℂ (fun z => star (W t z)) B := by
    intro z hz
    have hx : b t+z ∈ Metric.closedBall (b t) r := by
      apply Metric.ball_subset_closedBall
      simpa only [B,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    have hh := HierarchyExteriorSpatialRegularity.field_differentiable_div_curl (q := q) (n := n) hL hδ hδmax ε
      (fun k j => μ k j t) (Z t) (b t+z) (hCurrent t t.property) (hcarrier t t.property) hx
    have hD := ExteriorComplexAnalytic.hasDerivAt_conjugate hh.1.hasFDerivAt hh.2.1 hh.2.2
    have hShift := hD.scomp z ((hasDerivAt_id z).const_add (b t))
    simpa only [W,Function.comp_def,id_eq] using!
      hShift.differentiableAt.differentiableWithinAt (s := B)
  let Cj := Complex.conjCLE.toContinuousLinearMap
  have hPhi (t : C) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => star (W t z)) B :=
    ((hHol t).contDiffOn Metric.isOpen_ball).restrict_scalars ℝ
  have hOffsetJets (ν : ℕ) : ContinuousOn
      (fun p : C × Plane => iteratedFDeriv ℝ ν (W p.1) p.2) (univ ×ˢ B) := by
    have hh := HolomorphicFamilyContinuity.continuousOn_iteratedFDeriv_real
      Metric.isOpen_ball hWC.continuousOn.star hHol ν
    have hPost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin ν => Plane)
      Plane Plane) Cj).continuous.comp_continuousOn hh
    apply hPost.congr
    intro p hp
    have he : Cj ∘ (fun z => star (W p.1 z))=W p.1 := by funext z;simp [Cj]
    change iteratedFDeriv ℝ ν (W p.1) p.2=
      Cj.compContinuousMultilinearMap (iteratedFDeriv ℝ ν (fun z => star (W p.1 z)) p.2)
    exact (congrArg (fun F : Plane → Plane => iteratedFDeriv ℝ ν F p.2) he).symm.trans
      (Cj.iteratedFDeriv_comp_left ((hPhi p.1).contDiffAt (Metric.isOpen_ball.mem_nhds hp.2))
        (WithTop.coe_le_coe.mpr (le_top : (ν : ℕ∞) ≤ ⊤)))
  have hCyl (ν : ℕ) : ContinuousOn
      (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (fun z => V p.1 (b p.1+z)) p.2) (C ×ˢ B) := by
    exact cylinder_continuous (hOffsetJets ν)
  have hJetEq (ν : ℕ) (t : ℝ) (x : Plane) :
      iteratedFDeriv ℝ ν (fun z => V t (b t+z)) (x-b t)=iteratedFDeriv ℝ ν (V t) x := by
    simpa only [add_sub_cancel] using iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := V t) ν (b t) (x-b t)
  let F (p : ℝ × Plane) := (p.1,p.2-b p.1)
  have hF : ContinuousOn F S := continuousOn_fst.prodMk
    (continuousOn_snd.sub ((hZ.add continuousOn_const).comp continuousOn_fst (fun _ hp => hp.1)))
  have hMap (p : ℝ × Plane) (hp : p ∈ S) : F p ∈ C ×ˢ B := by
    exact ⟨hp.1,by simpa only [F,B,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2⟩
  refine ⟨fun t ht => (HierarchyExteriorSpatialRegularity.spatially_smooth (q := q) (n := n)
    hL hδ hδmax ε (fun k j => μ k j t) (Z t) (hCurrent t ht) (hcarrier t ht)).1,?_⟩
  intro ν
  apply ((hCyl ν).comp hF hMap).congr
  intro p _
  exact (hJetEq ν p.1 p.2).symm

end EulerLean.Patch.PhysicalHierarchyClosedSpatialContinuity
