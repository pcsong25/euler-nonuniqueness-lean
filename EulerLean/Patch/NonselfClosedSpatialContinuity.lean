import EulerLean.Patch.NonselfGradientMixedDerivatives
import EulerLean.Patch.OffSourceGradientContinuity

/-!
# Actual spatial jets on the CLOSED stopped time slab

Source PDF pp.30--32, closed-endpoint spatial data for the exterior
technical consumers. INITIAL one/top tag data and SAMEcanonicaltransport
derive actual canonical tag continuity on the ENTIRE closed time slab.
The actual raw centroid and existing all-label reference continuity are
also derived. Actual current stopped carriers/separation construct every
compact active off-pole tube, including ALL remote and THREE companions.

Actual off-source div/curl and genuine complex translation prove the
conjugate field holomorphic on ONE common open offset ball for each
closed time. Real-scalar holomorphic-family calculus and a fixed real
conjugation map then derive spatial infinity and joint continuity of
EVERY ACTUAL spatial derivative, including order zero, through both
closed endpoints. Finite signed fields, original representatives and
physical time are unchanged. Top MEMBERSHIP is qualitative only.

No temporal derivative at an endpoint, exterior extension beyond the
original interval, jointtime infinity or constructed stopped regime is
assumed or asserted. The receiver is in the actual centroid frame.
-/

noncomputable section
namespace EulerLean.Patch.NonselfClosedSpatialContinuity
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

private theorem conjugate_family {A : Type*} [TopologicalSpace A] {U : Set Plane}
    (hU : IsOpen U) (V : A → Plane → Plane)
    (hVC : ContinuousOn (Function.uncurry V) (univ ×ˢ U))
    (hHol : ∀ t, DifferentiableOn ℂ (fun z => star (V t z)) U) :
    (∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (V t) U) ∧
      ∀ ν : ℕ, ContinuousOn (fun p : A × Plane => iteratedFDeriv ℝ ν (V p.1) p.2) (univ ×ˢ U) := by
  let Cj := Complex.conjCLE.toContinuousLinearMap
  have hPhi (t : A) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => star (V t z)) U :=
    ((hHol t).contDiffOn hU).restrict_scalars ℝ
  have hSmooth (t : A) : ContDiffOn ℝ (⊤ : ℕ∞) (V t) U := by
    have hh := Cj.contDiff.comp_contDiffOn (hPhi t)
    exact hh.congr (fun z _ => by simp [Cj])
  have hJets (ν : ℕ) : ContinuousOn
      (fun p : A × Plane => iteratedFDeriv ℝ ν (V p.1) p.2) (univ ×ˢ U) := by
    have hC := HolomorphicFamilyContinuity.continuousOn_iteratedFDeriv_real hU hVC.star hHol ν
    have hPost := ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin ν => Plane)
      Plane Plane) Cj).continuous.comp_continuousOn hC
    apply hPost.congr
    intro p hp
    have he : Cj ∘ (fun z => star (V p.1 z))=V p.1 := by funext z;simp [Cj]
    change iteratedFDeriv ℝ ν (V p.1) p.2=
      Cj.compContinuousMultilinearMap (iteratedFDeriv ℝ ν (fun z => star (V p.1 z)) p.2)
    exact (congrArg (fun F : Plane → Plane => iteratedFDeriv ℝ ν F p.2) he).symm.trans
      (Cj.iteratedFDeriv_comp_left ((hPhi p.1).contDiffAt (hU.mem_nhds hp.2))
        (WithTop.coe_le_coe.mpr (le_top : (ν : ℕ∞) ≤ ⊤)))
  exact ⟨hSmooth,hJets⟩

private theorem translated_holomorphic {K : Set (Plane × Plane)} (hK : IsCompact K)
    (hgap : K ⊆ OffSourceGradientTransport.offDiagonal) {μ : Plane → ℝ}
    (hμ : MemLp μ 1 volume) (b : Plane) (U : Set Plane)
    (hTube : ∀ z ∈ U, ∀ᵐ y ∂(volume : Measure Plane), μ y ≠ 0 → (b+z,y) ∈ K) :
    DifferentiableOn ℂ (fun z => star (canonicalVelocity μ (b+z))) U := by
  obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  intro z hz
  have hGap := (hTube z hz).mono (fun y hy hn => hKd (b+z,y) (hy hn))
  have hDC := OffSourceKernelDivCurl.hasFDerivAt_div_curl
    (memLp_one_iff_integrable.mp hμ) aemeasurable_id hd hGap
  have hD := ExteriorComplexAnalytic.hasDerivAt_conjugate
    hDC.2.1.differentiableAt.hasFDerivAt hDC.2.2.1 hDC.2.2.2
  have hShift := hD.scomp z ((hasDerivAt_id z).const_add b)
  simpa only [Function.comp_def,id_eq,canonicalVelocity] using!
    hShift.differentiableAt.differentiableWithinAt (s := U)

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

theorem continuous_spatial_jets {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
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
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    let V (t : ℝ) (z : Plane) := HierarchyVelocitySplitting.nonself q L N n i ε
      (fun k j => μ k j t) (centroid (μ n i) t+z)
    (∀ t ∈ Icc (0 : ℝ) T, ContDiffOn ℝ (⊤ : ℕ∞) (V t) (Metric.ball 0 r)) ∧
      ∀ ν : ℕ, ContinuousOn (fun p : ℝ × Plane => iteratedFDeriv ℝ ν (V p.1) p.2)
        (Icc (0 : ℝ) T ×ˢ Metric.ball 0 r) := by
  let C := Icc (0 : ℝ) T
  let U : Set Plane := Metric.ball 0 r
  have hU : IsOpen U := Metric.isOpen_ball
  let b (t : ℝ) := centroid (μ n i) t
  let V (t : C) (z : Plane) := HierarchyVelocitySplitting.nonself q L N n i ε
    (fun k j => μ k j t) (b t+z)
  have hOne (k : ℕ) (hk : k ≤ N) (j : Fin 4) := memLp_one_iff_integrable.mp (h1 k hk j)
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (hOne n hnN j) (hc n hnN j) (hμ n hnN j)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) C := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  have hbc : Continuous (fun t : C => b t) := continuousOn_iff_continuous_domRestrict.mp (hb i)
  have hRef := TransportedCanonicalReference.bounds (q := 3)
    (M := (eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)
  have hTubes := NonselfGradientMixedDerivatives.exists_tag_tubes hL hδ hδmax hmargin i hr
    hRef.1.continuous.continuousOn (fun j => centroid (μ n j)) hb hlocal hsep μ hcarrier hCompCarrier
  let J := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hkn (k : ℕ) (hk : k ∈ J) : k ≠ n := (Finset.mem_erase.mp hk).1
  have hm (k : ℕ) (hk : k ≤ N) (j : Fin 4) (t : C) : MemLp (μ k j t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) t t.property).1
  have hTagC (k : ℕ) (hk : k ≤ N) (j : Fin 4) :
      Continuous (fun p : C × Plane => canonicalVelocity (μ k j p.1) (b p.1+p.2)) := by
    have hh := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
      (fun _ => (1 : ℝ)) (μ := fun _ => μ k j) (μ₀ := fun _ => μ₀ k j) hflow
      (fun _ => htr k hk j) (fun _ => h1 k hk j) (fun _ => hTop k hk j)
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => μ k j)=μ k j := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    have hC : ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (μ k j p.1) p.2) (C ×ˢ univ) := by
      simpa only [he] using hh.1
    exact hC.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      ((hbc.comp continuous_fst).add continuous_snd)) (fun p => ⟨p.1.property,mem_univ _⟩)
  have hTagHol (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i) (t : C) :
      DifferentiableOn ℂ (fun z => star (canonicalVelocity (μ k j t) (b t+z))) U := by
    obtain ⟨K,hK,hgap,hTube⟩ := hTubes k hk j hne
    apply translated_holomorphic hK hgap (hm k hk j t) (b t) U
    intro z hz
    have hReceiver : b t+z ∈ Metric.closedBall (b t) r := by
      apply Metric.ball_subset_closedBall
      simpa only [U,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
    exact hTube t t.property (b t+z) hReceiver
  have hVC : Continuous (Function.uncurry V) :=
    (continuous_finsetSum _ (fun k hk => continuous_finsetSum _ (fun j _ =>
      (hTagC k (hkN k hk) j).const_smul (Scales.Gamma q L k*ε j)))).add
      (continuous_finsetSum _ (fun j hj => (hTagC n hnN j).const_smul (Scales.Gamma q L n*ε j)))
  have hHol (t : C) : DifferentiableOn ℂ (fun z => star (V t z)) U := by
    have hR := DifferentiableOn.fun_sum (fun k hk => DifferentiableOn.fun_sum
      (fun j (_ : j ∈ Finset.univ) => (hTagHol k (hkN k hk) j (Or.inl (hkn k hk)) t).const_smul
        (Scales.Gamma q L k*ε j)))
    have hC := DifferentiableOn.fun_sum (fun j (hj : j ∈ Finset.univ.erase i) =>
      (hTagHol n hnN j (Or.inr (Finset.mem_erase.mp hj).1) t).const_smul (Scales.Gamma q L n*ε j))
    convert! hR.add hC using 1
    funext z
    simp only [V,HierarchyVelocitySplitting.nonself,HierarchyExteriorFiniteGradient.field,J,
      star_add,star_sum,star_smul,star_trivial,Pi.add_apply,Pi.smul_apply]
  have hFamily := conjugate_family hU V hVC.continuousOn hHol
  refine ⟨fun t ht => hFamily.1 ⟨t,ht⟩,?_⟩
  intro ν
  exact cylinder_continuous (hFamily.2 ν)
end EulerLean.Patch.NonselfClosedSpatialContinuity
