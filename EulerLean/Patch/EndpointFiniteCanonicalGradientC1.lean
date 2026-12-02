import EulerLean.Patch.EndpointCanonicalGradientC1

/-!
# Finite signed actual canonical gradients across an interior endpoint

Only the finitely many endpoint source-ball carriers and positive gaps
are given. Individual actual endpoint collars have ONE common OPEN time
intersection. Their genuine carriers and current L1 data first prove
the original velocities' spatial derivatives. The true finite gradient
identity then holds on a neighborhood BEFORE its joint derivative is
taken. All signed original D2K material rows are integrable before the
finite material-Jacobian formula. Empty source sets give the zero field.
No stopped geometry outside the smaller slab, assigned gradient/jet,
velocity time regularity, endpoint time infinity or Euler extension is
assumed. Physical time and positions remain the original ones.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EndpointFiniteCanonicalGradientC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem properties {ι : Type*} [DecidableEq ι] {T r tstar : ℝ} (hr : 0 < r)
    (hstar : tstar ∈ Ioo (0 : ℝ) T)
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
    (hcarrier : ∀ i ∈ J, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (b i) (s i) → μ i tstar x=0)
    (hsep : ∀ i ∈ J, r+s i+ell i ≤ ‖centroid ν tstar-b i‖) :
    ∃ I : Set ℝ, IsOpen I ∧ tstar ∈ I ∧ I ⊆ Ioo (0 : ℝ) T ∧
      let V : ℝ → Plane → Plane := fun t x => ∑ i ∈ J, w i • canonicalVelocity (μ i t) x
      let U : Set (ℝ × Plane) := {p | p.1 ∈ I ∧ p.2 ∈ Metric.ball (centroid ν p.1) r}
      IsOpen U ∧
        (∀ p ∈ U, HasFDerivAt (V p.1)
          (∑ i ∈ J, w i • PhysicalMovingBallGradientC1.gradient (μ i) p) p.2) ∧
        ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (V p.1) p.2) U ∧
        ∀ p ∈ U, ∀ v : Plane,
          (∀ i ∈ J, Integrable (ExteriorMaterialRate.materialDensity
            (fun y => w i * μ i p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
          fderiv ℝ (fun z : ℝ × Plane => fderiv ℝ (V z.1) z.2) p (1,v) =
            ∑ i ∈ J, ∫ y : Plane, ExteriorMaterialRate.materialDensity
              (fun z => w i * μ i p.1 z) p.2 v (canonicalVelocity (Ω p.1)) y := by
  classical
  have hGdata (i : J) := (EndpointCanonicalGradientC1.properties hr (hell i i.property) hstar
    hflow hΩtr hΩ1 hΩTop (htr i i.property) (h1 i i.property) (hTop i i.property)
    (hμ i i.property) hνtr hν1 hνTop hcν hν (hcarrier i i.property) (hsep i i.property)).2.2
  choose eG heG _hInsideG hOpenG hG hMaterial using hGdata
  have hCdata (i : J) :=
    (LocalEndpointCarrierPersistence.canonical_centroid_collar (hell i i.property) hstar
      hflow hΩtr hΩ1 hΩTop (htr i i.property) hνtr (memLp_one_iff_integrable.mp hν1)
      hcν hν (hcarrier i i.property) (hsep i i.property)).2.2
  choose eC heC _hInsideC hCollar using hCdata
  let I : Set ℝ := Ioo (0 : ℝ) T ∩
    ⋂ i : J, Ioo (tstar-eG i) (tstar+eG i) ∩ Ioo (tstar-eC i) (tstar+eC i)
  have hI : IsOpen I := isOpen_Ioo.inter
    (isOpen_iInter_of_finite (fun i => isOpen_Ioo.inter isOpen_Ioo))
  have hstarI : tstar ∈ I := by
    refine ⟨hstar,mem_iInter.mpr (fun i => ?_)⟩
    exact ⟨⟨by linarith only [heG i],by linarith only [heG i]⟩,
      ⟨by linarith only [heC i],by linarith only [heC i]⟩⟩
  have hTime (t : ℝ) (ht : t ∈ I) (i : J) :
      t ∈ Ioo (tstar-eG i) (tstar+eG i) ∧ t ∈ Ioo (tstar-eC i) (tstar+eC i) :=
    mem_iInter.mp ht.2 i
  let V : ℝ → Plane → Plane := fun t x => ∑ i ∈ J, w i • canonicalVelocity (μ i t) x
  let U : Set (ℝ × Plane) := {p | p.1 ∈ I ∧ p.2 ∈ Metric.ball (centroid ν p.1) r}
  have hObs := CanonicalCentroidC1.centroid_c1 (hstar.1.trans hstar.2)
    hflow hΩtr hΩ1 hΩTop hνtr (memLp_one_iff_integrable.mp hν1) hcν hν
  have hb : ContinuousOn (centroid ν) I := hObs.2.2.2.2.continuousOn.mono (fun _ ht => ht.1)
  have hU : IsOpen U := by
    let F : ℝ × Plane → ℝ × Plane := fun p => (p.1,p.2-centroid ν p.1)
    have hF : ContinuousOn F (I ×ˢ univ) := continuousOn_fst.prodMk
      (continuousOn_snd.sub (hb.comp continuousOn_fst (fun _ hp => hp.1)))
    have hh := hF.isOpen_inter_preimage (hI.prod isOpen_univ)
      (hI.prod (Metric.isOpen_ball (x := (0 : Plane)) (ε := r)))
    have hEq : (I ×ˢ univ) ∩ F ⁻¹' (I ×ˢ Metric.ball (0 : Plane) r)=U := by
      ext p
      simp only [U,F,mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true,
        Metric.mem_ball,dist_eq_norm,sub_zero,mem_ofPred_eq,and_self_left]
    rwa [hEq] at hh
  have hMap (i : J) (p : ℝ × Plane) (hp : p ∈ U) :
      p ∈ {z | z.1 ∈ Ioo (tstar-eG i) (tstar+eG i) ∧ z.2 ∈ Metric.ball (centroid ν z.1) r} :=
    ⟨(hTime p.1 hp.1 i).1,hp.2⟩
  have hTagFD (p : ℝ × Plane) (hp : p ∈ U) (i : J) :
      HasFDerivAt (canonicalVelocity (μ i p.1)) (PhysicalMovingBallGradientC1.gradient (μ i) p) p.2 := by
    have hLocal := hCollar i p.1 (Ioo_subset_Icc_self (hTime p.1 hp.1 i).2)
    have hGap : ∀ᵐ y ∂(volume : Measure Plane), μ i p.1 y ≠ 0 → ell i/2 ≤ ‖p.2-y‖ := by
      filter_upwards [hLocal.1] with y hy hn
      have hyb : y ∈ Metric.closedBall (b i) (s i+ell i/8) := by
        by_contra hout
        exact hn (hy hout)
      have hx : dist (centroid ν p.1) p.2 < r := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hp.2
      have hyDist := Metric.mem_closedBall.mp hyb
      have htri := dist_triangle4 (centroid ν p.1) p.2 y (b i)
      have hBase := hLocal.2
      rw [←dist_eq_norm] at hBase ⊢
      linarith only [htri,hx,hyDist,hBase]
    have hCurrent := memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr i i.property)
        (h1 i i.property) p.1 (Ioo_subset_Icc_self hp.1.1)).1
    exact (OffSourceKernelIntegral.hasFDerivAt hCurrent aemeasurable_id
      (half_pos (hell i i.property)) hGap).2.2.differentiableAt.hasFDerivAt
  have hSpatial (p : ℝ × Plane) (hp : p ∈ U) : HasFDerivAt (V p.1)
      (∑ i ∈ J, w i • PhysicalMovingBallGradientC1.gradient (μ i) p) p.2 :=
    HasFDerivAt.fun_sum (fun i hi => (hTagFD p hp ⟨i,hi⟩).const_smul (w i))
  let A (p : ℝ × Plane) := ∑ i ∈ J, w i • PhysicalMovingBallGradientC1.gradient (μ i) p
  have hEq (p : ℝ × Plane) (hp : p ∈ U) : A p=fderiv ℝ (V p.1) p.2 := (hSpatial p hp).fderiv.symm
  have hA : ContDiffOn ℝ 1 A U := ContDiffOn.sum (fun i hi =>
    ((hG ⟨i,hi⟩).mono (fun p hp => hMap ⟨i,hi⟩ p hp)).const_smul (w i))
  have hActual : ContDiffOn ℝ 1 (fun p : ℝ × Plane => fderiv ℝ (V p.1) p.2) U :=
    hA.congr (fun p hp => (hEq p hp).symm)
  refine ⟨I,hI,hstarI,fun _ ht => ht.1,hU,hSpatial,hActual,?_⟩
  intro p hp v
  have hEach (i : J) := hMaterial i p (hMap i p hp) v
  have hSigned (i : J) : Integrable (ExteriorMaterialRate.materialDensity
      (fun y => w i*μ i p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume := by
    have he : ExteriorMaterialRate.materialDensity (fun y => w i*μ i p.1 y) p.2 v
        (canonicalVelocity (Ω p.1)) =
        fun y => w i • ExteriorMaterialRate.materialDensity (μ i p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
      funext y
      simp only [ExteriorMaterialRate.materialDensity,mul_smul]
    rw [he]
    convert! (hEach i).1.smul (w i) using 1
  have hDA : HasFDerivAt A
      (∑ i ∈ J, w i • fderiv ℝ (PhysicalMovingBallGradientC1.gradient (μ i)) p) p :=
    HasFDerivAt.fun_sum (fun i hi => (((hG ⟨i,hi⟩).contDiffAt
      ((hOpenG ⟨i,hi⟩).mem_nhds (hMap ⟨i,hi⟩ p hp))).differentiableAt (by norm_num)).hasFDerivAt.const_smul (w i))
  have hD := hDA.congr_of_eventuallyEq (by
    filter_upwards [hU.mem_nhds hp] with z hz
    exact (hEq z hz).symm)
  refine ⟨fun i hi => hSigned ⟨i,hi⟩,?_⟩
  rw [hD.fderiv]
  simp only [sum_apply,smul_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hEach ⟨i,hi⟩).2]
  simp only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]

end EulerLean.Patch.EndpointFiniteCanonicalGradientC1
