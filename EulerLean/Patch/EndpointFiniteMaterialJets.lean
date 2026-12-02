import EulerLean.Patch.EndpointFiniteCanonicalGradientC1
import EulerLean.Patch.ReferenceNonselfMixedDerivatives

/-! At an interior time of an extended canonical history, separated finite source balls
supply all mixed derivatives of their signed physical gradient. Each compact spatial
carrier persists on a common open time neighborhood of that one observation. -/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EndpointFiniteMaterialJets
open Set Filter MeasureTheory Euler TransportMoment SpatialFamilyRegularity
open scoped ENNReal Topology

theorem properties_at {ι : Type*} [DecidableEq ι] {T r t₀ : ℝ} (hr : 0 < r)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (J : Finset ι) (w : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htr : ∀ i ∈ J, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i ∈ J, MemLp (μ₀ i) 1 volume) (hTop : ∀ i ∈ J, MemLp (μ₀ i) ⊤ volume)
    (hμ : ∀ i ∈ J, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {ν : ℝ → Plane → ℝ} {ν₀ : Plane → ℝ} (hνtr : Flow.ExactTransportOn T ν ν₀ X)
    (hν1 : MemLp ν₀ 1 volume) (hνTop : MemLp ν₀ ⊤ volume) (hcν : HasCompactSupport ν₀)
    (hν : AEStronglyMeasurable (Function.uncurry ν)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (b : ι → Plane) (s ell : ι → ℝ) (hell : ∀ i ∈ J, 0 < ell i)
    (hcarrier : ∀ i ∈ J, ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (b i) (s i) → μ i t₀ x=0)
    (hsep : ∀ i ∈ J, r+s i+ell i ≤ ‖centroid ν t₀-b i‖)
    (x : Plane) (hx : x ∈ Metric.ball (centroid ν t₀) r) (m : ℕ) (v : Plane) :
    let V := fun t z => ∑ i ∈ J, w i • canonicalVelocity (μ i t) z
    let jet := fun p : ℝ × Plane => iteratedFDeriv ℝ m (fderiv ℝ (V p.1)) p.2
    ContDiffAt ℝ 1 jet (t₀,x) ∧ fderiv ℝ jet (t₀,x) (1,v) =
      iteratedFDeriv ℝ m (fun z => ∑ i ∈ J, ∫ y : Plane, ExteriorMaterialRate.materialDensity
        (fun a => w i*μ i t₀ a) z v (canonicalVelocity (Ω t₀)) y) x := by
  classical
  let V (t : ℝ) (z : Plane) := ∑ i ∈ J, w i • canonicalVelocity (μ i t) z
  let G := fun p : ℝ × Plane => fderiv ℝ (V p.1) p.2
  let a := centroid ν t₀
  obtain ⟨I₀, _, h₀, hT, hOpen, _, hG, hRows⟩ := EndpointFiniteCanonicalGradientC1.properties
    hr ht₀ hflow hΩtr hΩ1 hΩTop J w μ μ₀ htr h1 hTop hμ hνtr hν1 hνTop hcν hν b s ell hell hcarrier hsep
  let O : Set (ℝ × Plane) := {p | p.1 ∈ I₀ ∧ p.2 ∈ Metric.ball (centroid ν p.1) r}
  have hAt : (t₀,x) ∈ O := ⟨h₀,hx⟩
  have hCollars (i : J) := (LocalEndpointCarrierPersistence.canonical_centroid_collar
    (hell i i.property) ht₀ hflow hΩtr hΩ1 hΩTop (htr i i.property) hνtr
    (memLp_one_iff_integrable.mp hν1) hcν hν (hcarrier i i.property) (hsep i i.property)).2.2
  choose e he _ hPersist using hCollars
  let W := ⋂ i : J, Ioo (t₀-e i) (t₀+e i)
  have hW : IsOpen W := isOpen_iInter_of_finite (fun _ => isOpen_Ioo)
  have hW₀ : t₀ ∈ W := mem_iInter.mpr fun i => ⟨by linarith only [he i],by linarith only [he i]⟩
  obtain ⟨I,D,hI,hD,ht,hxD,hRect⟩ := isOpen_prod_iff.mp (hOpen.inter (hW.prod Metric.isOpen_ball))
    t₀ x (show (t₀,x) ∈ O ∩ (W ×ˢ Metric.ball a r) from ⟨hAt,hW₀,hx⟩)
  have hTime (t : I) : (t : ℝ) ∈ Icc (0 : ℝ) T :=
    Ioo_subset_Icc_self (hT (hRect (show ((t : ℝ),x) ∈ I ×ˢ D from ⟨t.property,hxD⟩)).1.1)
  have htc : Continuous (fun t : I => (⟨t.val,hTime t⟩ : Icc (0 : ℝ) T)) :=
    continuous_subtype_val.subtype_mk _
  have hu := TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) (ht₀.1.trans ht₀.2).le
    (fun _ => (1:ℝ)) (μ:=fun _ => Ω) (μ₀:=fun _ => Ω₀) hflow (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have hΩeq : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1:ℝ)) (fun _ => Ω) = Ω := by
    funext t y
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hΩeq] at hu
  have huI : Continuous (fun p : I × Plane => canonicalVelocity (Ω p.1) p.2) :=
    hu.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hTime p.1, mem_univ _⟩)
  let R (i : ι) (t : I) := ExteriorMaterialAnalytic.field (μ i t) 0 (canonicalVelocity (Ω t))
  have hSingle (i : ι) (hi : i ∈ J) :
      (∀ t : I, DifferentiableOn ℂ (fun z => star (canonicalVelocity (μ i t) z)) D) ∧
      (∀ t : I, ContDiffOn ℝ (⊤ : ℕ∞) (R i t) D) ∧
      ∀ l : ℕ, ContinuousOn (fun p : I × Plane => iteratedFDeriv ℝ l (R i p.1) p.2) (univ ×ˢ D) := by
    let K := Metric.closedBall a r ×ˢ Metric.closedBall (b i) (s i+ell i/8)
    have hK : IsCompact K := (isCompact_closedBall a r).prod (isCompact_closedBall (b i) (s i+ell i/8))
    have hGap : K ⊆ OffSourceGradientTransport.offDiagonal := by
      rintro ⟨z,y⟩ hzy heq
      have hzy' : z=y := sub_eq_zero.mp heq
      have hza := Metric.mem_closedBall.mp hzy.1
      have hyb := Metric.mem_closedBall.mp hzy.2
      have htri := dist_triangle a y (b i)
      rw [dist_comm a y] at htri
      rw [hzy'] at hza
      have hSep : r+s i+ell i ≤ dist a (b i) := by simpa only [dist_eq_norm,a] using hsep i hi
      linarith only [hza,hyb,htri,hSep,hell i hi]
    have hTube (t : I) (z : Plane) (hz : z ∈ D) : ∀ᵐ y ∂(volume : Measure Plane), μ i t y ≠ 0 → (z,y) ∈ K := by
      have hp := hRect (show ((t : ℝ),z) ∈ I ×ˢ D from ⟨t.property,hz⟩)
      have ht' := mem_iInter.mp hp.2.1 (⟨i,hi⟩ : J)
      filter_upwards [(hPersist ⟨i,hi⟩ t (Ioo_subset_Icc_self ht')).1] with y hy hn
      exact ⟨Metric.ball_subset_closedBall hp.2.2,not_not.mp (fun hout => hn (hy hout))⟩
    have hm (t : I) := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i hi) (h1 i hi) t (hTime t)).1
    have hmc := (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htr i hi) (h1 i hi)).comp htc
    have hMat := OffSourceMaterialSpatialContinuity.continuous_spatial_derivatives hD hK hGap
      (fun t : I => μ i t) hm hmc (fun _ => 0) continuous_const (fun t : I => canonicalVelocity (Ω t)) huI hTube
    obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hGap
    have hDC (t : I) (z : Plane) (hz : z ∈ D) :=
      OffSourceKernelDivCurl.hasFDerivAt_div_curl (memLp_one_iff_integrable.mp (hm t)) aemeasurable_id hd
        ((hTube t z hz).mono (fun y hy hn => hKd (z,y) (hy hn)))
    exact ⟨fun t => ExteriorComplexAnalytic.differentiableOn_conjugate hD
      (fun z hz => (hDC t z hz).2.1.differentiableAt.differentiableWithinAt)
      (fun z hz => (hDC t z hz).2.2.1) (fun z hz => (hDC t z hz).2.2.2),hMat.2.2.2.2.1,hMat.2.2.2.2.2⟩
  have hHol (t : I) : DifferentiableOn ℂ (fun z => star (V t z)) D := by
    convert! DifferentiableOn.fun_sum (fun i hi => ((hSingle i hi).1 t).const_smul (w i)) using 1
    funext z
    simp only [V,star_sum,star_smul,star_trivial,Pi.smul_apply]
  have hGC : ContinuousOn (fun p : I × Plane => fderiv ℝ (V p.1) p.2) (univ ×ˢ D) := by
    apply hG.continuousOn.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
    intro p hp
    exact (hRect (show ((p.1 : ℝ),p.2) ∈ I ×ˢ D from ⟨p.1.property,hp.2⟩)).1
  have hGrad := GradientHolomorphicFamilyContinuity.continuous_spatial_derivatives hD (fun t : I => V t) hHol hGC
  have hScaled (i : ι) (hi : i ∈ J) := spatial_smul hD (w i) (R i) (hSingle i hi).2.1 (hSingle i hi).2.2
  have hSum := spatial_sum hD J (fun i => fun t : I => fun z => w i • R i t z)
    (fun i hi => (hScaled i hi).1) (fun i hi => (hScaled i hi).2)
  have hEq (t : I) (z : Plane) (hz : z ∈ D) :
      LocalTimeSpaceDerivative.timePartial G (t,z)=∑ i ∈ J, w i • R i t z := by
    change fderiv ℝ G ((t:ℝ),z) (1,0)=_
    rw [(hRows (t,z) (hRect ⟨t.property,hz⟩).1 0).2]
    simp only [R,ExteriorMaterialAnalytic.field,ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]
  have hRate (t : I) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => LocalTimeSpaceDerivative.timePartial G (t,z)) D :=
    (hSum.1 t).congr (fun z hz => hEq t z hz)
  have hRC (l : ℕ) : ContinuousOn (fun p : I × Plane => iteratedFDeriv ℝ l
      (fun z => LocalTimeSpaceDerivative.timePartial G (p.1,z)) p.2) (univ ×ˢ D) := by
    apply (hSum.2 l).congr
    intro p hp
    have he : (fun z => LocalTimeSpaceDerivative.timePartial G (p.1,z)) =ᶠ[𝓝 p.2]
        fun z => ∑ i ∈ J, w i • R i p.1 z := by
      filter_upwards [hD.mem_nhds hp.2] with z hz
      exact hEq p.1 z hz
    exact (he.iteratedFDeriv ℝ l).eq_of_nhds
  have hMix := MaterialJacobianSpatialJet.c1_material (hI.prod hD) (hG.mono (fun p hp => (hRect hp).1))
    (fun t z hz => ((hGrad.2.2.1 (⟨t,hz.1⟩ : I)).contDiffAt (hD.mem_nhds hz.2)).contDiffWithinAt)
    (fun t z hz => ((hRate (⟨t,hz.1⟩ : I)).contDiffAt (hD.mem_nhds hz.2)).contDiffWithinAt)
    (fun l => cylinder_continuous (hGrad.2.2.2 l)) (fun l => cylinder_continuous (hRC l)) m
  have hp : (t₀,x) ∈ I ×ˢ D := ⟨ht,hxD⟩
  refine ⟨hMix.1.contDiffAt ((hI.prod hD).mem_nhds hp), (hMix.2 (t₀,x) hp v).trans ?_⟩
  have heq : (fun z => fderiv ℝ G (t₀,z) (1,v)) =ᶠ[𝓝 x] fun z =>
      ∑ i ∈ J, ∫ y : Plane, ExteriorMaterialRate.materialDensity (fun a => w i*μ i t₀ a) z v
        (canonicalVelocity (Ω t₀)) y := by
    filter_upwards [hD.mem_nhds hxD] with z hz
    exact (hRows (t₀,z) (hRect ⟨ht,hz⟩).1 v).2
  exact (heq.iteratedFDeriv ℝ m).eq_of_nhds

end EulerLean.Patch.EndpointFiniteMaterialJets
