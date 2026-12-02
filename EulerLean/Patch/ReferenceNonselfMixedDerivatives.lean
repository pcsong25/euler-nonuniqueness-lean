import EulerLean.Patch.ReferenceNonselfGradientC1
import EulerLean.Patch.NonselfGradientMixedDerivatives
import EulerLean.Foundation.SpatialFamilyRegularity

/-!
# Actual higher mixed nonself derivatives with any continuous coarse reference

Source PDF pp.28--32. The original reference is ONLY geometric closed-C0
Z. It may therefore be the shifted original reference in a later genuine
restart; no equality with a freshly selected origin-zero reference is
assumed. Original canonical velocity and transported tag representatives
are never changed by a reference-coordinate translation.

Existing arbitrary-reference tag-tube geometry constructs compact active
sets before selecting local cylinders. True strong-L1 tag paths and the
original canonical velocity first give genuine material rows. Actual
reciprocal-cube holomorphy gives spatial smoothness and ALL spatial-jet
continuity of the material integrals. Actual off-source div/curl and the
original gradient give the corresponding gradient spatial regularity.
Their literal ORIGINAL time-partial identity is established on each open
cylinder before all higher mixed derivatives are constructed.

Finite spatial-family/locality calculus is reused through the new public
generic helper module, not copied private proof names. No inference from
gradient C1 alone, assigned higher jet, endpoint material derivative,
joint time infinity or restarted-history producer is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceNonselfMixedDerivatives
open Set Filter MeasureTheory Euler TransportMoment
open EulerLean.SpatialFamilyRegularity
open scoped ENNReal Topology

theorem spatial_inputs {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) {Z : ℝ → Plane}
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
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
      (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) :
    let S := PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
    let G := NonselfPhysicalGradientC1.gradient q L N n i ε μ
    IsOpen S ∧ ContDiffOn ℝ 1 G S ∧
      (∀ t, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (t,x)) ((Prod.mk t) ⁻¹' S)) ∧
      (∀ t, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => LocalTimeSpaceDerivative.timePartial G (t,x)) ((Prod.mk t) ⁻¹' S)) ∧
      (∀ m : ℕ, ContinuousOn (fun p : ℝ × Plane =>
        iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2) S) ∧
      ∀ m : ℕ, ContinuousOn (fun p : ℝ × Plane =>
        iteratedFDeriv ℝ m (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) p.2) S := by
  let S := PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
  let G := NonselfPhysicalGradientC1.gradient q L N n i ε μ
  have hActual := ReferenceNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N n hnN i ε hr hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier
  have hCentroid (j : Fin 4) := CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hb (j : Fin 4) : ContinuousOn (centroid (μ n j)) (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using (hCentroid j).2.1.continuousOn
  have hTubes := NonselfGradientMixedDerivatives.exists_tag_tubes hL hδ hδmax hmargin i hr hZ
    (fun j => centroid (μ n j)) hb hlocal hsep μ hcarrier hCompCarrier
  have hu0 := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have hu : ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (Ω p.1) p.2)
      (Icc (0 : ℝ) T ×ˢ univ) := by
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hu0.1
  let J := (Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k ∈ J) : k ≤ N :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hkn (k : ℕ) (hk : k ∈ J) : k ≠ n := (Finset.mem_erase.mp hk).1
  have hLocal (p : ℝ × Plane) (hp : p ∈ S) : ∃ I U, IsOpen I ∧ IsOpen U ∧ p.1 ∈ I ∧ p.2 ∈ U ∧
      ((∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (t,x)) U) ∧
        ∀ m : ℕ, ContinuousOn (fun p : ℝ × Plane =>
          iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2) (I ×ˢ U)) ∧
      ((∀ t ∈ I, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => LocalTimeSpaceDerivative.timePartial G (t,x)) U) ∧
        ∀ m : ℕ, ContinuousOn (fun p : ℝ × Plane =>
          iteratedFDeriv ℝ m (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) p.2) (I ×ˢ U)) := by
    obtain ⟨I₀,U,hI₀,hU,ht₀,hx,hIU⟩ := isOpen_prod_iff.mp hActual.1 p.1 p.2 hp
    obtain ⟨a,b,ht,hIab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI₀.mem_nhds ht₀)
    let I := Ioo a b
    have hSub : I ×ˢ U ⊆ S := (prod_mono hIab (Subset.refl U)).trans hIU
    have htClosed (t : I) : (t : ℝ) ∈ Icc (0 : ℝ) T := by
      have hh : ((t : ℝ),p.2) ∈ S := hSub ⟨t.property,hx⟩
      exact ⟨hh.1.1.le,hh.1.2.le⟩
    have htc : Continuous (fun t : I => (⟨t.val,htClosed t⟩ : Icc (0 : ℝ) T)) :=
      continuous_subtype_val.subtype_mk _
    have hm (k : ℕ) (hk : k ≤ N) (j : Fin 4) (t : I) : MemLp (μ k j t) 1 volume :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j)
        (memLp_one_iff_integrable.mpr (h1 k hk j)) t (htClosed t)).1
    have hmc (k : ℕ) (hk : k ≤ N) (j : Fin 4) :
        Continuous (fun t : I => (hm k hk j t).toLp (μ k j t)) :=
      (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htr k hk j)
        (memLp_one_iff_integrable.mpr (h1 k hk j))).comp htc
    have huI : Continuous (fun p : I × Plane => canonicalVelocity (Ω p.1) p.2) :=
      hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        (fun p => ⟨htClosed p.1,mem_univ _⟩)
    let R (k : ℕ) (j : Fin 4) (t : I) :=
      ExteriorMaterialAnalytic.field (μ k j t) 0 (canonicalVelocity (Ω t))
    have hSingle (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i) :
        (∀ t : I, DifferentiableOn ℂ (fun x => star (canonicalVelocity (μ k j t) x)) U) ∧
        (∀ t : I, ∀ x ∈ U, Integrable (ExteriorMaterialRate.materialDensity
          (μ k j t) x 0 (canonicalVelocity (Ω t))) volume) ∧
        (∀ t : I, ContDiffOn ℝ (⊤ : ℕ∞) (R k j t) U) ∧
        ∀ m : ℕ, ContinuousOn (fun p : I × Plane => iteratedFDeriv ℝ m (R k j p.1) p.2)
          (univ ×ˢ U) := by
      obtain ⟨K,hK,hgap,hTube⟩ := hTubes k hk j hne
      have hTubeI (t : I) (x : Plane) (hx : x ∈ U) : ∀ᵐ y ∂(volume : Measure Plane),
          μ k j t y ≠ 0 → (x,y) ∈ K :=
        hTube t (htClosed t) x (Metric.ball_subset_closedBall
          (hSub (show ((t : ℝ),x) ∈ I ×ˢ U from ⟨t.property,hx⟩)).2)
      have hMat := OffSourceMaterialSpatialContinuity.continuous_spatial_derivatives hU hK hgap
        (fun t : I => μ k j t) (hm k hk j) (hmc k hk j) (fun _ => 0) continuous_const
        (fun t : I => canonicalVelocity (Ω t)) huI hTubeI
      obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
      have hDC (t : I) (x : Plane) (hx : x ∈ U) :=
        OffSourceKernelDivCurl.hasFDerivAt_div_curl (memLp_one_iff_integrable.mp (hm k hk j t))
          aemeasurable_id hd ((hTubeI t x hx).mono (fun y hy hn => hKd (x,y) (hy hn)))
      refine ⟨fun t => ExteriorComplexAnalytic.differentiableOn_conjugate hU
        (fun x hx => (hDC t x hx).2.1.differentiableAt.differentiableWithinAt)
        (fun x hx => (hDC t x hx).2.2.1) (fun x hx => (hDC t x hx).2.2.2),
        fun t x hx => (hMat.1 t x hx).2.1,hMat.2.2.2.2.1,hMat.2.2.2.2.2⟩
    let V (t : I) := HierarchyVelocitySplitting.nonself q L N n i ε (fun k j => μ k j t)
    have hHol (t : I) : DifferentiableOn ℂ (fun x => star (V t x)) U := by
      have hRem := DifferentiableOn.fun_sum (fun k hk => DifferentiableOn.fun_sum
        (fun j (_ : j ∈ Finset.univ) => ((hSingle k (hkN k hk) j (Or.inl (hkn k hk))).1 t).const_smul
          (Scales.Gamma q L k*ε j)))
      have hComp := DifferentiableOn.fun_sum (fun (j : Fin 4) (hj : j ∈ Finset.univ.erase i) =>
        ((hSingle n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).1 t).const_smul (Scales.Gamma q L n*ε j))
      convert! hRem.add hComp using 1
      funext x
      simp only [V,HierarchyVelocitySplitting.nonself,HierarchyExteriorFiniteGradient.field,J,
        star_add,star_sum,star_smul,star_trivial,Pi.add_apply,Pi.smul_apply]
    have hGC : ContinuousOn (fun p : I × Plane => fderiv ℝ (V p.1) p.2) (univ ×ˢ U) := by
      change ContinuousOn (fun p : I × Plane => G ((p.1 : ℝ),p.2)) (univ ×ˢ U)
      apply hActual.2.1.continuousOn.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
      intro p hp
      exact hSub (show ((p.1 : ℝ),p.2) ∈ I ×ˢ U from ⟨p.1.property,hp.2⟩)
    have hGrad := GradientHolomorphicFamilyContinuity.continuous_spatial_derivatives hU V hHol hGC
    have hScaled (k : ℕ) (hk : k ≤ N) (j : Fin 4) (hne : k ≠ n ∨ j ≠ i) :=
      spatial_smul hU (Scales.Gamma q L k*ε j) (R k j)
        (hSingle k hk j hne).2.2.1 (hSingle k hk j hne).2.2.2
    have hRem (k : ℕ) (hk : k ∈ J) := spatial_sum hU Finset.univ
      (fun j : Fin 4 => fun t : I => fun x => (Scales.Gamma q L k*ε j) • R k j t x)
      (fun j _ => (hScaled k (hkN k hk) j (Or.inl (hkn k hk))).1)
      (fun j _ => (hScaled k (hkN k hk) j (Or.inl (hkn k hk))).2)
    have hAllRem := spatial_sum hU J
      (fun k => fun t : I => fun x => ∑ j : Fin 4, (Scales.Gamma q L k*ε j) • R k j t x)
      (fun k hk => (hRem k hk).1) (fun k hk => (hRem k hk).2)
    have hAllComp := spatial_sum hU (Finset.univ.erase i)
      (fun j => fun t : I => fun x => (Scales.Gamma q L n*ε j) • R n j t x)
      (fun j hj => (hScaled n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).1)
      (fun j hj => (hScaled n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).2)
    let F (t : I) (x : Plane) :=
      (∑ k ∈ J, ∑ j : Fin 4, (Scales.Gamma q L k*ε j) • R k j t x) +
        ∑ j ∈ Finset.univ.erase i, (Scales.Gamma q L n*ε j) • R n j t x
    have hFS (t : I) : ContDiffOn ℝ (⊤ : ℕ∞) (F t) U := (hAllRem.1 t).add (hAllComp.1 t)
    have hFC (m : ℕ) : ContinuousOn (fun p : I × Plane => iteratedFDeriv ℝ m (F p.1) p.2)
        (univ ×ˢ U) := by
      apply ((hAllRem.2 m).add (hAllComp.2 m)).congr
      intro p hp
      exact fun_iteratedFDeriv_add_apply
        (((hAllRem.1 p.1).contDiffAt (hU.mem_nhds hp.2)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
        (((hAllComp.1 p.1).contDiffAt (hU.mem_nhds hp.2)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤)))
    have hEq (t : I) (x : Plane) (hx : x ∈ U) :
        LocalTimeSpaceDerivative.timePartial G (t,x)=F t x := by
      have hRows := hActual.2.2 (t,x) (hSub ⟨t.property,hx⟩) 0
      have hOriginalRem (k : ℕ) (hk : k ∈ J) (j : Fin 4) :=
        (hSingle k (hkN k hk) j (Or.inl (hkn k hk))).2.1 t x hx
      have hOriginalComp (j : Fin 4) (hj : j ∈ Finset.univ.erase i) :=
        (hSingle n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).2.1 t x hx
      change fderiv ℝ G (t,x) (1,0)=_
      rw [hRows.2.2]
      simp only [F,R,J,PhysicalHierarchyGradientC1.materialRate,CompanionPhysicalGradientC1.materialRate,
        ExteriorMaterialAnalytic.field,ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]
    have hRS (t : I) : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => LocalTimeSpaceDerivative.timePartial G (t,x)) U :=
      (hFS t).congr (fun x hx => hEq t x hx)
    have hRC (m : ℕ) : ContinuousOn (fun p : I × Plane => iteratedFDeriv ℝ m
        (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) p.2) (univ ×ˢ U) := by
      apply (hFC m).congr
      intro p hp
      have he : (fun x => LocalTimeSpaceDerivative.timePartial G (p.1,x)) =ᶠ[𝓝 p.2] F p.1 := by
        filter_upwards [hU.mem_nhds hp.2] with x hx
        exact hEq p.1 x hx
      exact (he.iteratedFDeriv ℝ m).eq_of_nhds
    refine ⟨I,U,isOpen_Ioo,hU,ht,hx,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro t ht
      exact hGrad.2.2.1 ⟨t,ht⟩
    · intro m
      exact cylinder_continuous (hGrad.2.2.2 m)
    · intro t ht
      exact hRS ⟨t,ht⟩
    · intro m
      exact cylinder_continuous (hRC m)
  have hGlocal := local_spatial (fun p hp => by
    obtain ⟨I,U,hI,hU,ht,hx,hG,_⟩ := hLocal p hp
    exact ⟨I,U,hI,hU,ht,hx,hG.1,hG.2⟩)
  have hRlocal := local_spatial (fun p hp => by
    obtain ⟨I,U,hI,hU,ht,hx,_,hR⟩ := hLocal p hp
    exact ⟨I,U,hI,hU,ht,hx,hR.1,hR.2⟩)
  exact ⟨hActual.1,hActual.2.1,hGlocal.1,hRlocal.1,hGlocal.2,hRlocal.2⟩

theorem c1_material {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n) {Z : ℝ → Plane}
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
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
      (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0) (m : ℕ) :
    let S := PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
    let G := NonselfPhysicalGradientC1.gradient q L N n i ε μ
    ContDiffOn ℝ 1 (fun p : ℝ × Plane => iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2) S ∧
      ∀ p ∈ S, ∀ v : Plane,
        (∀ k ∈ (Finset.range (N+1)).erase n, ∀ j, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        (∀ j ∈ Finset.univ.erase i, Integrable (ExteriorMaterialRate.materialDensity
          (fun y => (Scales.Gamma q L n*ε j)*μ n j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (fun p : ℝ × Plane => iteratedFDeriv ℝ m (fun x => G (p.1,x)) p.2) p (1,v)=
          iteratedFDeriv ℝ m (fun x =>
            PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (p.1,x) v +
              CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L n) ε (μ n) Ω i (p.1,x) v) p.2 := by
  have hInputs := spatial_inputs hT hL hδ hδmax hmargin q N n hnN i ε hr
    hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier
  have hOriginal := ReferenceNonselfGradientC1.gradient_c1_material hT hL hδ hδmax hmargin
    q N n hnN i ε hr hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ hlocal hsep hcarrier hCompCarrier
  have hMixed := MaterialJacobianSpatialJet.c1_material hInputs.1 hInputs.2.1
    hInputs.2.2.1 hInputs.2.2.2.1 hInputs.2.2.2.2.1 hInputs.2.2.2.2.2 m
  refine ⟨hMixed.1,?_⟩
  intro p hp v
  have hRows := hOriginal.2.2 p hp v
  refine ⟨hRows.1,hRows.2.1,?_⟩
  rw [hMixed.2 p hp v]
  have hU : IsOpen ((Prod.mk p.1) ⁻¹'
      PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))) :=
    hInputs.1.preimage (continuous_const.prodMk continuous_id)
  have hEq : (fun x => fderiv ℝ (NonselfPhysicalGradientC1.gradient q L N n i ε μ) (p.1,x) (1,v))
      =ᶠ[𝓝 p.2] (fun x => PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (p.1,x) v +
        CompanionPhysicalGradientC1.materialRate (Scales.Gamma q L n) ε (μ n) Ω i (p.1,x) v) := by
    filter_upwards [hU.mem_nhds hp] with x hx
    exact (hOriginal.2.2 (p.1,x) hx v).2.2
  exact (hEq.iteratedFDeriv ℝ m).eq_of_nhds

end EulerLean.Patch.ReferenceNonselfMixedDerivatives
