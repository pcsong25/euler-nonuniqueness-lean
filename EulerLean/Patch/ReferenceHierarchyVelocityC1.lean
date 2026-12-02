import EulerLean.Patch.ReferenceCanonicalGradientC1
import EulerLean.Patch.PhysicalHierarchyVelocityC1
import EulerLean.Patch.CanonicalCentroidC1

/-!
# Actual remote velocity and gradient with a continuous coarse reference

Source PDF pp.30--32,35--36. The coarse reference Z only localizes
source carriers and needs CLOSED continuity. The actual receiving
centroid's AC and interior C1 are derived from SAME original transport.
Every remote canonical gradient is genuinely C1; true spatial finite-sum
differentiation identifies the actual remote gradient before summation.
Original-K transport FTC derives the actual base velocity C1, and the
proved centered-velocity calculus gives actual V/G C1 on its moving ball.
All four tags of every OTHER index remain signed by the original Gamma.
Every signed ORIGINAL D2K material row is integrable before the actual
remote-gradient Jacobian is identified for EVERY direction (1,v).
No companion inclusion, reference jet, assigned velocity jet, endpoint
material derivative, time infinity or pre-interval geometry is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceHierarchyVelocityC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem velocity_gradient_c1 {T L δ r : ℝ} (hT : 0<T) (hL : Real.log 8≤L)
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hr : 0<r)
    (q : ℝ) (N n : ℕ) (hnN : n≤N) (i : Fin 4) (ε : Fin 4→ℝ)
    (hrmax : r≤δ*Scales.R L n) {Z : ℝ→Plane}
    (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t∈Icc (0 : ℝ) T, centroid (μ n i) t∈Metric.closedBall
      (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hcarrier : ∀ t∈Icc (0 : ℝ) T, ∀ k≤N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t y=0) :
    let U:=PhysicalMovingBallGradientC1.domain T r (centroid (μ n i))
    let V (t : ℝ):=HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
    ContinuousOn (Function.uncurry V) (Icc (0 : ℝ) T ×ˢ univ) ∧ IsOpen U ∧
      ContDiffOn ℝ 1 (Function.uncurry V) U ∧
      ContDiffOn ℝ 1 (fun p : ℝ×Plane=>fderiv ℝ (V p.1) p.2) U ∧
      ∀ p∈U, ∀ v : Plane,
        (∀ k∈(Finset.range (N+1)).erase n, ∀ j,
          Integrable (ExteriorMaterialRate.materialDensity
            (fun y=>(Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
        fderiv ℝ (fun z : ℝ×Plane=>fderiv ℝ (V z.1) z.2) p (1,v)=
          PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p v := by
  let b:=centroid (μ n i)
  let U:=PhysicalMovingBallGradientC1.domain T r b
  let V (t : ℝ):=HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
  let J:=(Finset.range (N+1)).erase n
  have hkN (k : ℕ) (hk : k∈J) : k≤N:=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hnk (k : ℕ) (hk : k∈J) : n≠k:=(Finset.mem_erase.mp hk).1.symm
  have hCent:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN i) (memLp_one_iff_integrable.mp (h1 n hnN i)) (hc n hnN i) (hμ n hnN i)
  have hbC : ContinuousOn b (Icc (0 : ℝ) T):=by
    simpa only [uIcc_of_le hT.le] using hCent.2.1.continuousOn
  have hSingle (k : ℕ) (hk : k∈J) (j : Fin 4):=
    ReferenceCanonicalGradientC1.gradient_c1_material hT hL hδ hδmax (hnk k hk) hrmax
      hCent.2.1 hCent.2.2.2.2 hZ hlocal hflow hΩtr hΩ1 hΩTop
      (htr k (hkN k hk) j) (memLp_one_iff_integrable.mp (h1 k (hkN k hk) j))
      (hc k (hkN k hk) j) (hμ k (hkN k hk) j) (fun t ht=>hcarrier t ht k (hkN k hk) j)
  have hInv : ContinuousOn (fun p : ℝ×Plane=>p.2-b p.1) (Ioo (0 : ℝ) T ×ˢ univ):=
    continuousOn_snd.sub
      (hCent.2.2.2.2.continuousOn.comp continuousOn_fst (fun _ hp=>hp.1))
  have hOpen : IsOpen U:=by
    have hh:=hInv.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (Metric.isOpen_ball (x:=0) (ε:=r))
    convert! hh using 1
    ext p
    simp only [U,PhysicalMovingBallGradientC1.domain,mem_ofPred_eq,mem_inter_iff,mem_prod,
      mem_univ,and_true,mem_preimage,Metric.mem_ball,dist_eq_norm,sub_zero]
  have hMap (p : ℝ×Plane) (hp : p∈U) :
      p∈PhysicalCanonicalGradientC1.domain T L δ n Z:=by
    refine ⟨hp.1,?_⟩
    have htri:=dist_triangle p.2 (b p.1) (Z p.1+(Scales.R L n : Plane))
    have hl:=Metric.mem_closedBall.mp (hlocal p.1 ⟨hp.1.1.le,hp.1.2.le⟩)
    have hx:=Metric.mem_ball.mp hp.2
    exact Metric.mem_ball.mpr (by linarith only [htri,hl,hx,hrmax])
  have hCurrent (t : ℝ) (ht : t∈Icc (0 : ℝ) T) (k : ℕ) (hk : k≤N) (j : Fin 4):=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) t ht).1
  have hD (p : ℝ×Plane) (hp : p∈U) : DifferentiableAt ℝ (V p.1) p.2:=
    (HierarchyExteriorSpatialRegularity.field_differentiable_div_curl hL hδ hδmax ε
      (fun k j=>μ k j p.1) (Z p.1) p.2 (hCurrent p.1 ⟨hp.1.1.le,hp.1.2.le⟩)
      (hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩) (Metric.ball_subset_closedBall (hMap p hp).2)).1
  let A (p : ℝ×Plane):=∑ k∈J,∑ j : Fin 4,
    (Scales.Gamma q L k*ε j) • PhysicalMovingBallGradientC1.gradient (μ k j) p
  have hEq (p : ℝ×Plane) (hp : p∈U) : A p=fderiv ℝ (V p.1) p.2:=by
    have hd (k : ℕ) (hk : k∈J) (j : Fin 4) : HasFDerivAt (canonicalVelocity (μ k j p.1))
        (fderiv ℝ (canonicalVelocity (μ k j p.1)) p.2) p.2:=by
      have hgap:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax (hnk k hk) (Z p.1) p.2
        (Metric.ball_subset_closedBall (hMap p hp).2) (hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩ k (hkN k hk) j)
      exact (OffSourceKernelIntegral.hasFDerivAt (hCurrent p.1 ⟨hp.1.1.le,hp.1.2.le⟩ k (hkN k hk) j)
        aemeasurable_id (half_pos ((Scales.R_pos L n).trans_le (le_max_left _ _))) hgap).2.2.differentiableAt.hasFDerivAt
    have hh:=HasFDerivAt.sum (fun k hk=>HasFDerivAt.sum
      (fun j (_ : j∈Finset.univ)=>(hd k hk j).const_smul (Scales.Gamma q L k*ε j)))
    have heField : V p.1=∑ k∈J,∑ j : Fin 4,
        (Scales.Gamma q L k*ε j) • canonicalVelocity (μ k j p.1):=by
      funext x
      simp only [V,J,HierarchyExteriorFiniteGradient.field,Finset.sum_apply,Pi.smul_apply]
    rw [heField]
    exact hh.fderiv.symm
  have hG : ContDiffOn ℝ 1 (fun p : ℝ×Plane=>fderiv ℝ (V p.1) p.2) U:=
    (ContDiffOn.sum (fun k hk=>ContDiffOn.sum (fun j (_ : j∈Finset.univ)=>
      (hSingle k hk j).2.1.const_smul (Scales.Gamma q L k*ε j)))).congr
        (fun p hp=>(hEq p hp).symm)
  have hRemote (p : ℝ×Plane) (hp : p∈U) (v : Plane) :
      (∀ k∈J, ∀ j : Fin 4, Integrable (ExteriorMaterialRate.materialDensity
        (fun y=>(Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
      fderiv ℝ (fun z : ℝ×Plane=>fderiv ℝ (V z.1) z.2) p (1,v)=
        PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω p v:=by
    have hRows (k : ℕ) (hk : k∈J) (j : Fin 4):=((hSingle k hk j).2.2 p hp v).1
    have hScaled (k : ℕ) (hk : k∈J) (j : Fin 4) : Integrable (ExteriorMaterialRate.materialDensity
        (fun y=>(Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume:=by
      have he : ExteriorMaterialRate.materialDensity
          (fun y=>(Scales.Gamma q L k*ε j)*μ k j p.1 y) p.2 v (canonicalVelocity (Ω p.1))=
          fun y=>(Scales.Gamma q L k*ε j) •
            ExteriorMaterialRate.materialDensity (μ k j p.1) p.2 v (canonicalVelocity (Ω p.1)) y:=by
        funext y
        simp only [ExteriorMaterialRate.materialDensity,mul_smul]
      rw [he]
      convert! (hRows k hk j).smul (Scales.Gamma q L k*ε j) using 1
    have hD:=HasFDerivAt.fun_sum (fun k hk=>HasFDerivAt.fun_sum
      (fun j (_ : j∈Finset.univ)=>(((hSingle k hk j).2.1.contDiffAt
        (hOpen.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (Scales.Gamma q L k*ε j)))
    have hDA : HasFDerivAt A (∑ k∈J,∑ j : Fin 4, (Scales.Gamma q L k*ε j) •
        fderiv ℝ (PhysicalMovingBallGradientC1.gradient (μ k j)) p) p:=hD
    have hDF:=hDA.congr_of_eventuallyEq (by
      filter_upwards [hOpen.mem_nhds hp] with z hz
      exact (hEq z hz).symm)
    refine ⟨hScaled,?_⟩
    rw [hDF.fderiv]
    simp only [sum_apply,smul_apply,PhysicalHierarchyGradientC1.materialRate,J]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro j _hj
    rw [((hSingle k hk j).2.2 p hp v).2]
    simp only [ExteriorMaterialRate.materialDensity,mul_smul,integral_smul]
  have hObs (t : ℝ) (ht : t∈Icc (0 : ℝ) T) : b t∈Metric.closedBall
      (Z t+(Scales.R L n : Plane)) (2*δ*Scales.R L n):=
    Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le]) (hlocal t ht)
  have hBaseTag (k : ℕ) (hk : k∈J) (j : Fin 4) :
      ContDiffOn ℝ 1 (fun t=>canonicalVelocity (μ k j t) (b t)) (Ioo 0 T):=by
    obtain ⟨K,hK,hgap,hTube⟩:=StoppedHierarchyTube.exists_compact_active_tube hL hδ hδmax
      (hnk k hk) hbC hZ hObs (fun t ht=>hcarrier t ht k (hkN k hk) j)
    exact (OffSourceVelocityC1.canonical_velocity_c1 hT hK hgap hCent.2.1 hCent.2.2.2.2
      hflow hΩtr hΩ1 hΩTop (htr k (hkN k hk) j) (memLp_one_iff_integrable.mp (h1 k (hkN k hk) j))
      (hc k (hkN k hk) j) (hμ k (hkN k hk) j) hTube).2.2.2.2.2.2
  have hBase : ContDiffOn ℝ 1 (fun t=>V t (b t)) (Ioo 0 T):=
    ContDiffOn.sum (fun k hk=>ContDiffOn.sum (fun j (_ : j∈Finset.univ)=>
      (hBaseTag k hk j).const_smul (Scales.Gamma q L k*ε j)))
  refine ⟨PhysicalHierarchyVelocityC1.continuousOn_velocity hT.le q L N n ε hflow μ μ₀ htr h1 hTop,
    hOpen,?_,hG,hRemote⟩
  let W (t : ℝ) (z : Plane):=V t (b t+z)
  let B:=Ioo (0 : ℝ) T ×ˢ Metric.ball (0 : Plane) r
  let F (p : ℝ×Plane):=(p.1,b p.1+p.2)
  have hF : ContDiffOn ℝ 1 F B:=contDiffOn_fst.prodMk
    ((hCent.2.2.2.2.comp contDiffOn_fst (fun _ hp=>hp.1)).add contDiffOn_snd)
  have hFMap (p : ℝ×Plane) (hp : p∈B) : F p∈U:=
    ⟨hp.1,by simpa only [F,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hp.2⟩
  have hWD (t : ℝ) (_ht : t∈Ioo (0 : ℝ) T) : DifferentiableOn ℝ (W t) (Metric.ball 0 r):=by
    intro z hz
    exact ((hD (F (t,z)) (hFMap (t,z) ⟨_ht,hz⟩)).comp z
      (differentiableAt_id.const_add (b t))).differentiableWithinAt
  have hWEq (p : ℝ×Plane) (hp : p∈B) : fderiv ℝ (W p.1) p.2=fderiv ℝ (V (F p).1) (F p).2:=by
    have hh:=(hD (F p) (hFMap p hp)).hasFDerivAt.comp p.2 ((hasFDerivAt_id p.2).const_add (b p.1))
    simpa only [W,F,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hh.fderiv
  have hWG : ContDiffOn ℝ 1 (fun p : ℝ×Plane=>fderiv ℝ (W p.1) p.2) B:=
    (hG.comp hF hFMap).congr hWEq
  have hCentered:=CenteredVelocityC1.contDiffOn_centered isOpen_Ioo hr hWD hWG
  have hWC : ContDiffOn ℝ 1 (fun p : ℝ×Plane=>W p.1 p.2) B:=by
    apply (hCentered.add (hBase.comp contDiffOn_fst (fun _ hp=>hp.1))).congr
    intro p _hp
    simp only [W,Function.comp_apply,add_zero,sub_add_cancel]
  let Q (p : ℝ×Plane):=(p.1,p.2-b p.1)
  have hQ : ContDiffOn ℝ 1 Q U:=contDiffOn_fst.prodMk
    (contDiffOn_snd.sub (hCent.2.2.2.2.comp contDiffOn_fst (fun _ hp=>hp.1)))
  have hQMap (p : ℝ×Plane) (hp : p∈U) : Q p∈B:=
    ⟨hp.1,by simpa only [Q,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2⟩
  apply (hWC.comp hQ hQMap).congr
  intro p _hp
  change V p.1 p.2=V p.1 (b p.1+(p.2-b p.1))
  rw [←add_sub_assoc,add_sub_cancel_left]

end EulerLean.Patch.ReferenceHierarchyVelocityC1
