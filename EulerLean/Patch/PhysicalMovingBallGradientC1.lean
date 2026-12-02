import EulerLean.Patch.MovingBallCanonicalGradientC1

/-!
# Actual physical companion gradient C1 and every material direction

Source PDF pp.30--32, the same-index companion prerequisite of (4.5).
The actual moving receiver/source balls construct ONE compact active
off-pole tube from strict center separation. Genuine moving-frame C1
transfers through the actual interior C1 inverse translation. Original
material/Hessian row integrability precedes evaluation and cancellation
of the receiving center velocity, yielding the actual physical Jacobian
in EVERY direction (1,v) as the ORIGINAL D2K[v-canonicalOmega] integral.
No centroid ODE, incoming compact tube/jet/norm, endpoint derivative or
higher time regularity is assumed. Same-index sources are allowed.
-/

noncomputable section
namespace EulerLean.Patch.PhysicalMovingBallGradientC1
open Set Filter MeasureTheory Euler
open scoped ENNReal Topology

def domain (T r : ℝ) (a : ℝ → Plane) : Set (ℝ × Plane) :=
  {p | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (a p.1) r}

def inverseFrame (a : ℝ → Plane) (p : ℝ × Plane) : ℝ × Plane := (p.1,p.2-a p.1)

def gradient (μ : ℝ → Plane → ℝ) (p : ℝ × Plane) : Plane →L[ℝ] Plane :=
  fderiv ℝ (canonicalVelocity (μ p.1)) p.2

theorem gradient_c1_material {T r s ell : ℝ} (hT : 0 < T) (hmargin : r+s < ell)
    {a b : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    (ha1 : ContDiffOn ℝ 1 a (Ioo 0 T)) (hb : ContinuousOn b (Icc (0 : ℝ) T))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖a t-b t‖)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (b t) s → μ t y=0) :
    IsOpen (domain T r a) ∧ ContDiffOn ℝ 1 (gradient μ) (domain T r a) ∧
      ∀ p ∈ domain T r a, ∀ v : Plane,
        Integrable (ExteriorMaterialRate.materialDensity (μ p.1) p.2 v (canonicalVelocity (Ω p.1))) volume ∧
        fderiv ℝ (gradient μ) p (1,v) =
          ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
  let U := domain T r a
  let V : Set (ℝ × Plane) := Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r
  let B : Set (ℝ × Plane) := Ioo (0 : ℝ) T ×ˢ univ
  let F := inverseFrame a
  have hF : ContDiffOn ℝ 1 F B :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub
      (ha1.comp contDiffOn_fst (fun _ hp => hp.1)))
  have hMap (p : ℝ × Plane) (hp : p ∈ U) : F p ∈ V := by
    refine ⟨hp.1,?_⟩
    simpa only [F,inverseFrame,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2
  have hOpen : IsOpen U := by
    have hh : IsOpen (B ∩ F ⁻¹' V) := hF.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Ioo.prod Metric.isOpen_ball)
    have he : B ∩ F ⁻¹' V = U := by
      ext p
      simp only [B,V,U,domain,F,inverseFrame,mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true,
        Metric.mem_ball,dist_eq_norm,sub_zero,mem_ofPred_eq]
      tauto
    rwa [he] at hh
  have hePoint (p : ℝ × Plane) :
      a p.1+(F p).2=p.2 := by dsimp only [F,inverseFrame]; abel
  have heGrad : MovingBallCanonicalGradientC1.gradient a μ ∘ F = gradient μ := by
    funext p
    simp only [Function.comp_apply,MovingBallCanonicalGradientC1.gradient,F,inverseFrame,gradient]
    congr 1
    abel
  have hmoving := MovingBallCanonicalGradientC1.gradient_c1 hT hmargin ha ha1 hb hsep
    hflow hΩtr hΩ1 hΩTop htr hμ₀ hc hμ hcarrier
  have hC1 : ContDiffOn ℝ 1 (gradient μ) U := by
    rw [←heGrad]
    exact hmoving.2.2.2.comp (hF.mono (fun _ hp => ⟨hp.1,mem_univ _⟩)) hMap
  have hJoint (p : ℝ × Plane) (hp : p ∈ U) :
      fderiv ℝ (gradient μ) p (1,(0 : Plane)) =
        MovingBallCanonicalGradientC1.rate a μ Ω (F p) +
          (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1))) p.2) (-deriv a p.1) := by
    have hap := (ha1.contDiffAt (isOpen_Ioo.mem_nhds hp.1)).differentiableAt (by norm_num)
    have hdf := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub
        (hap.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))))
    have hd := (hmoving.2.2.1 (F p) (hMap p hp)).comp p hdf
    rw [heGrad] at hd
    rw [hd.fderiv]
    have heT : (F p).1=p.1 := rfl
    simp only [ContinuousLinearMap.comp_apply,add_apply,ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',sub_apply,
      ContinuousLinearMap.toSpanSingleton_apply,one_smul,zero_sub,heT,hePoint,
      fderiv_apply_one_eq_deriv]
  have hac : ContinuousOn a (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using ha.continuousOn
  obtain ⟨K,hK,hgap,_,hTube⟩ := SeparatedMovingBallTube.exists_compact_active_tube
    hmargin hac hb hsep hcarrier
  have hTubeP (p : U) : ∀ᵐ y ∂(volume : Measure Plane), μ p.1.1 y ≠ 0 → (p.1.2,y) ∈ K := by
    simpa only [hePoint] using hTube p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩ (F p.1).2
      (Metric.ball_subset_closedBall (hMap p.1 p.2).2)
  have hm (p : U) : MemLp (μ p.1.1) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
      (memLp_one_iff_integrable.mpr hμ₀) p.1.1 ⟨p.2.1.1.le,p.2.1.2.le⟩).1
  have hmc : Continuous (fun p : U => (hm p).toLp (μ p.1.1)) :=
    (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr
      (memLp_one_iff_integrable.mpr hμ₀)).comp
      (show Continuous (fun p : U => (⟨p.1.1,⟨p.2.1.1.le,p.2.1.2.le⟩⟩ : Icc (0 : ℝ) T)) from
        (continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have hu0 := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have hu : ContinuousOn (fun p : ℝ × Plane => canonicalVelocity (Ω p.1) p.2) (Icc (0 : ℝ) T ×ˢ univ) := by
    have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
      funext t y
      simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
    simpa only [he] using hu0.1
  have hup : Continuous (fun q : (U × Plane) × Plane => canonicalVelocity (Ω q.1.1.1.1) q.2) :=
    hu.comp_continuous (show Continuous (fun q : (U × Plane) × Plane => (q.1.1.1.1,q.2)) from by fun_prop)
      (fun q => ⟨⟨q.1.1.2.1.1.le,q.1.1.2.1.2.le⟩,mem_univ _⟩)
  have hRows := OffSourceMaterialContinuity.continuous_material_rate hK hgap
    (fun q : U × Plane => μ q.1.1.1) (fun q => hm q.1) (hmc.comp continuous_fst)
    (fun q => q.1.1.2) (fun q => q.2) (by fun_prop) continuous_snd
    (fun q => canonicalVelocity (Ω q.1.1.1)) hup (fun q => hTubeP q.1)
  have hHess := OffSourceHessianContinuity.continuous_hessian hK hgap
    (fun p : U => μ p.1.1) hm hmc (fun p => p.1.2) (by fun_prop) hTubeP
  let : ContinuousENorm (Plane →L[ℝ] (Plane →L[ℝ] Plane)) :=
    @SeminormedAddGroup.toContinuousENorm (Plane →L[ℝ] (Plane →L[ℝ] Plane)) inferInstance
  refine ⟨hOpen,hC1,?_⟩
  intro p hp v
  have hTensorI := hHess.1 ⟨p,hp⟩
  have haRowI := hRows.1 (⟨p,hp⟩,deriv a p.1)
  have hvRowI := hRows.1 (⟨p,hp⟩,v)
  have hEvalI (w : Plane) : Integrable
      (fun y : Plane => μ p.1 y • ((fderiv ℝ (fderiv ℝ kernel) (p.2-y)) w)) volume := by
    simpa only [map_smul,ContinuousLinearMap.apply_apply] using!
      ContinuousLinearMap.integrable_comp (𝕜 := ℝ) (𝕜' := ℝ)
        (H := Plane →L[ℝ] (Plane →L[ℝ] Plane)) (E := Plane →L[ℝ] Plane)
        (ContinuousLinearMap.apply ℝ (Plane →L[ℝ] Plane) w) hTensorI
  have hHessian (w : Plane) : (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1))) p.2) w =
      ∫ y : Plane, μ p.1 y • ((fderiv ℝ (fderiv ℝ kernel) (p.2-y)) w) := by
    rw [(hHess.2.1 ⟨p,hp⟩).fderiv]
    simpa only [smul_apply] using
      ContinuousLinearMap.integral_apply (𝕜 := ℝ) (H := Plane) (E := Plane →L[ℝ] Plane) hTensorI w
  have hMat : MovingBallCanonicalGradientC1.rate a μ Ω (F p) +
      (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1))) p.2) (v-deriv a p.1) =
      ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1) p.2 v (canonicalVelocity (Ω p.1)) y := by
    rw [hHessian]
    change (∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1)
      (a p.1+(F p).2) (deriv a p.1) (canonicalVelocity (Ω p.1)) y) + _ = _
    rw [hePoint,←integral_add haRowI (hEvalI (v-deriv a p.1))]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp only [ExteriorMaterialRate.materialDensity]
    have he : (deriv a p.1-canonicalVelocity (Ω p.1) y)+(v-deriv a p.1)=
        v-canonicalVelocity (Ω p.1) y := by abel
    ext w
    simpa only [add_apply,smul_apply,map_add,smul_add] using
      congrArg (fun q : Plane => μ p.1 y • ((fderiv ℝ (fderiv ℝ kernel) (p.2-y)) q) w) he
  have hSpace := (hHess.2.1 ⟨p,hp⟩).differentiableAt.hasFDerivAt
  have hFull := (hC1.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num)
  have hSp : fderiv ℝ (gradient μ) p (0,v) =
      (fderiv ℝ (fderiv ℝ (canonicalVelocity (μ p.1))) p.2) v := by
    have hslice := hFull.hasFDerivAt.comp p.2
      ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have he := hslice.unique hSpace
    exact congrArg (fun A : Plane →L[ℝ] (Plane →L[ℝ] Plane) => A v) he
  refine ⟨hvRowI,?_⟩
  have hpSplit : ((1 : ℝ),v) = (1,(0 : Plane))+(0,v) := by simp
  rw [hpSplit,map_add,hJoint p hp,hSp,add_assoc,←map_add]
  have he : -deriv a p.1+v=v-deriv a p.1 := by abel
  rw [he]
  exact hMat

end EulerLean.Patch.PhysicalMovingBallGradientC1
