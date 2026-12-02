import EulerLean.Patch.CanonicalPairCompanionMaterialC1
import EulerLean.Patch.OffSourceGradientContinuity
import EulerLean.Patch.OffSourceHessianContinuity

/-!
# Closed continuity of actual companion spatial derivatives

Source PDF25--26,31--32. Original transport and honest WHOLE closed-slab
carriers/separations derive compact active pair tubes and strong L1 tag
classes. ORIGINAL K/DK/D2K rows are integrable before actual first and
second spatial derivatives of the literal signed companion sum are used.
A genuine neighborhood first-derivative identity precedes the Hessian.
The conclusions include CLOSED time and CLOSED receiving balls, but no
endpoint time jet, time-infinity or numerical material budget.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairCompanionClosedDerivativesC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem properties {T R s ell:ℝ} (hT:0<T) (hmargin:R+s<ell)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (ε:Fin 4→ℝ) (P:Finset (Fin 4))
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀l,Flow.ExactTransportOn T (μ l) (μ₀ l) X)
    (h1:∀l,MemLp (μ₀ l) 1 volume) (hc:∀l,HasCompactSupport (μ₀ l))
    (hμ:∀l,AEStronglyMeasurable (Function.uncurry (μ l))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centroid (μ l) t) s→μ l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ell≤‖centroid (μ j) t-centroid (μ l) t‖) :
    let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
    ∀j∈P,
      let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ j) p.1) R}
      ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2) D ∧
      ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (V p.1)) p.2) D := by
  let J:Finset (Fin 4):=Finset.univ\P
  let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
  have hCent (l:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr l) (memLp_one_iff_integrable.mp (h1 l)) (hc l) (hμ l)
  have hbC (l:Fin 4):ContinuousOn (centroid (μ l)) (Icc (0:ℝ) T):=by
    simpa only [uIcc_of_le hT.le] using (hCent l).2.1.continuousOn
  dsimp only
  intro j hj
  let : ContinuousENorm (Plane→L[ℝ](Plane→L[ℝ]Plane)) :=
    @SeminormedAddGroup.toContinuousENorm (Plane→L[ℝ](Plane→L[ℝ]Plane)) inferInstance
  let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ j) p.1) R}
  have hData (l:Fin 4) (hl:l∈J):
      (∀p:D,
        Integrable (fun y:Plane=>μ l p.1.1 y • kernel (p.1.2-y)) volume ∧
        Integrable (fun y:Plane=>μ l p.1.1 y • fderiv ℝ kernel (p.1.2-y)) volume ∧
        Integrable (fun y:Plane=>μ l p.1.1 y • fderiv ℝ (fderiv ℝ kernel) (p.1.2-y)) volume ∧
        DifferentiableAt ℝ (canonicalVelocity (μ l p.1.1)) p.1.2 ∧
        DifferentiableAt ℝ (fderiv ℝ (canonicalVelocity (μ l p.1.1))) p.1.2 ∧
        ∀ᶠz in 𝓝 p.1.2,DifferentiableAt ℝ (canonicalVelocity (μ l p.1.1)) z) ∧
      Continuous (fun p:D=>fderiv ℝ (canonicalVelocity (μ l p.1.1)) p.1.2) ∧
      Continuous (fun p:D=>fderiv ℝ (fderiv ℝ (canonicalVelocity (μ l p.1.1))) p.1.2):=by
    obtain ⟨K,hK,hgap,_hUniform,hTube⟩:=SeparatedMovingBallTube.exists_compact_active_tube
      hmargin (hbC j) (hbC l) (fun t ht=>hsep t ht j hj l hl) (fun t ht=>hcarrier t ht l hl)
    let hm (p:D):MemLp (μ l p.1.1) 1 volume:=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr l) (h1 l) p.1.1 p.2.1).1
    have hmc:Continuous (fun p:D=>(hm p).toLp (μ l p.1.1)):=
      (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htr l) (h1 l)).comp
        (show Continuous (fun p:D=>(⟨p.1.1,p.2.1⟩:Icc (0:ℝ) T)) from
          (continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have hx:Continuous (fun p:D=>p.1.2):=continuous_snd.comp continuous_subtype_val
    have hTubeP (p:D):∀ᵐy∂(volume:Measure Plane),μ l p.1.1 y≠0→(p.1.2,y)∈K:=by
      have hz:p.1.2-centroid (μ j) p.1.1∈Metric.closedBall (0:Plane) R:=by
        simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using p.2.2
      have he:centroid (μ j) p.1.1+(p.1.2-centroid (μ j) p.1.1)=p.1.2:=by
        rw [←add_sub_assoc,add_sub_cancel_left]
      simpa only [he] using hTube p.1.1 p.2.1 (p.1.2-centroid (μ j) p.1.1) hz
    have hGrad:=OffSourceGradientContinuity.continuous_gradient hK hgap
      (fun p:D=>μ l p.1.1) hm hmc (fun p=>p.1.2) hx hTubeP
    have hHess:=OffSourceHessianContinuity.continuous_hessian hK hgap
      (fun p:D=>μ l p.1.1) hm hmc (fun p=>p.1.2) hx hTubeP
    obtain ⟨d,hd,hKd⟩:=OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
    have hGap (p:D):∀ᵐy∂(volume:Measure Plane),μ l p.1.1 y≠0→d≤‖p.1.2-y‖:=
      (hTubeP p).mono (fun y hy hn=>hKd _ (hy hn))
    refine ⟨?_,hGrad.2,hHess.2.2⟩
    intro p
    have hFD:=OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hm p))
      aemeasurable_id hd (hGap p)
    refine ⟨hFD.1,(hGrad.1 p).1,hHess.1 p,hFD.2.2.differentiableAt,
      (hHess.2.1 p).differentiableAt,?_⟩
    filter_upwards [Metric.ball_mem_nhds p.1.2 (half_pos hd)] with z hz
    have hGz:∀ᵐy∂(volume:Measure Plane),μ l p.1.1 y≠0→d/2≤‖z-y‖:=by
      filter_upwards [hGap p] with y hy hn
      have hxz:‖p.1.2-z‖<d/2:=by
        simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
      linarith only [hy hn,hxz,norm_sub_le_norm_sub_add_norm_sub p.1.2 z y]
    exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hm p))
      aemeasurable_id (half_pos hd) hGz).2.2.differentiableAt
  have hFirst (p:D):HasFDerivAt (V p.1.1)
      (∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l p.1.1)) p.1.2) p.1.2:=
    HasFDerivAt.fun_sum (fun l hl=>((hData l hl).1 p).2.2.2.1.hasFDerivAt.const_smul (Γ*ε l))
  have hField (t:ℝ):V t=(fun z=>∑l∈J,(Γ*ε l) • canonicalVelocity (μ l t) z):=rfl
  have hGerm (p:D):fderiv ℝ (V p.1.1)=ᶠ[𝓝 p.1.2]
      (fun z=>∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l p.1.1)) z):=by
    filter_upwards [(J.eventually_all).mpr (fun l hl=>((hData l hl).1 p).2.2.2.2.2)] with z hz
    rw [hField]
    simpa only [fderiv_const_smul_field,Finset.sum_apply,Pi.smul_apply] using
      fderiv_fun_sum (fun l hl=>(hz l hl).const_smul (Γ*ε l))
  have hSecond (p:D):HasFDerivAt (fderiv ℝ (V p.1.1))
      (∑l∈J,(Γ*ε l) • fderiv ℝ (fderiv ℝ (canonicalVelocity (μ l p.1.1))) p.1.2) p.1.2:=
    (HasFDerivAt.fun_sum (fun l hl=>((hData l hl).1 p).2.2.2.2.1.hasFDerivAt.const_smul
      (Γ*ε l))).congr_of_eventuallyEq (hGerm p)
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hh:Continuous (fun p:D=>∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l p.1.1)) p.1.2):=
      continuous_finsetSum J (fun l hl=>(hData l hl).2.1.const_smul (Γ*ε l))
    exact hh.congr (fun p=>(hFirst p).fderiv.symm)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hh:Continuous (fun p:D=>∑l∈J,(Γ*ε l) •
        fderiv ℝ (fderiv ℝ (canonicalVelocity (μ l p.1.1))) p.1.2):=
      continuous_finsetSum J (fun l hl=>(hData l hl).2.2.const_smul (Γ*ε l))
    exact hh.congr (fun p=>(hSecond p).fderiv.symm)

end EulerLean.Patch.CanonicalPairCompanionClosedDerivativesC1
