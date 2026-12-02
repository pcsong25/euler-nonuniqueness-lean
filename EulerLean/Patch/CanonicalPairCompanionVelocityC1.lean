import EulerLean.Patch.CanonicalPairCompanionMaterialC1
import EulerLean.Patch.OffSourceVelocityC1
import EulerLean.Patch.CenteredVelocityC1

/-!
# Genuine joint C1 of the original companion velocity

Source PDF25--26,31--32. The literal complement field retains ALL signed
companion patches. SAME original canonical total/tag transports derive
centroid AC/interior C1 and true original-K transport FTC along each
receiving centroid. Actual spatial differentiability and the proved
joint gradient C1 then reconstruct velocity C1 by spatial segment FTC.
No time jet of a base value, current norm, phase or new flow is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairCompanionVelocityC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem velocity_gradient_c1 {T r s ell:ℝ} (hT:0<T) (hr:0<r) (hmargin:r+s<ell)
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
    let U:=CanonicalPairCompanionMaterialC1.domain T r μ P
    let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
    IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry V) U ∧
      ContDiffOn ℝ 1 (CanonicalPairCompanionMaterialC1.gradient Γ ε μ P) U := by
  let J:Finset (Fin 4):=Finset.univ\P
  let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
  let U (j:Fin 4):=PhysicalMovingBallGradientC1.domain T r (centroid (μ j))
  have hCent (l:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr l) (memLp_one_iff_integrable.mp (h1 l)) (hc l) (hμ l)
  have hbC (l:Fin 4):ContinuousOn (centroid (μ l)) (Icc (0:ℝ) T):=by
    simpa only [uIcc_of_le hT.le] using (hCent l).2.1.continuousOn
  have hG:=CanonicalPairCompanionMaterialC1.gradient_c1_material hT hmargin hflow hΩtr hΩ1 hΩTop
    Γ ε P μ μ₀ htr h1 hc hμ hcarrier hsep
  have hOpen (j:Fin 4):IsOpen (U j):=by
    have hInv:ContinuousOn (fun p:ℝ×Plane=>p.2-centroid (μ j) p.1)
        (Ioo (0:ℝ) T×ˢuniv):=
      continuousOn_snd.sub ((hCent j).2.2.2.2.continuousOn.comp continuousOn_fst (fun _ hp=>hp.1))
    have hh:=hInv.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
      (Metric.isOpen_ball (x:=(0:Plane)) (ε:=r))
    convert! hh using 1
    ext p
    simp only [U,PhysicalMovingBallGradientC1.domain,mem_ofPred_eq,mem_inter_iff,mem_prod,
      mem_univ,and_true,mem_preimage,Metric.mem_ball,dist_eq_norm,sub_zero]
  have hVC (j:Fin 4) (hj:j∈P):ContDiffOn ℝ 1 (Function.uncurry V) (U j):=by
    let b:=centroid (μ j)
    have hD (p:ℝ×Plane) (hp:p∈U j):DifferentiableAt ℝ (V p.1) p.2:=by
      have hd (l:Fin 4) (hl:l∈J):DifferentiableAt ℝ (canonicalVelocity (μ l p.1)) p.2:=by
        have hactive:∀ᵐy∂(volume:Measure Plane),μ l p.1 y≠0→ell-r-s≤‖p.2-y‖:=by
          filter_upwards [hcarrier p.1 ⟨hp.1.1.le,hp.1.2.le⟩ l hl] with y hy hn
          have hymem:y∈Metric.closedBall (centroid (μ l) p.1) s:=by
            by_contra hout
            exact hn (hy hout)
          have htri:=dist_triangle4 (centroid (μ j) p.1) p.2 y (centroid (μ l) p.1)
          have hxr:=Metric.mem_ball.mp hp.2
          have hys:=Metric.mem_closedBall.mp hymem
          have hs:=hsep p.1 ⟨hp.1.1.le,hp.1.2.le⟩ j hj l hl
          rw [dist_comm (centroid (μ j) p.1) p.2] at htri
          simp only [dist_eq_norm] at htri hxr hys
          linarith only [htri,hxr,hys,hs]
        have hCur:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr l)
          (h1 l) p.1 ⟨hp.1.1.le,hp.1.2.le⟩).1
        exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp hCur)
          aemeasurable_id (by linarith only [hmargin]:0<ell-r-s) hactive).2.2.differentiableAt
      exact DifferentiableAt.fun_sum (fun l hl=>(hd l hl).const_smul (Γ*ε l))
    have hGradient:ContDiffOn ℝ 1 (fun p:ℝ×Plane=>fderiv ℝ (V p.1) p.2) (U j):=
      hG.2.1.mono (by
        intro p hp
        exact mem_iUnion.mpr ⟨⟨j,hj⟩,hp⟩)
    have hBaseTag (l:Fin 4) (hl:l∈J):
        ContDiffOn ℝ 1 (fun t=>canonicalVelocity (μ l t) (b t)) (Ioo 0 T):=by
      obtain ⟨K,hK,hgap,_hUniform,hTube⟩:=SeparatedMovingBallTube.exists_compact_active_tube
        hmargin (hbC j) (hbC l) (fun t ht=>hsep t ht j hj l hl)
        (fun t ht=>hcarrier t ht l hl)
      have hBaseTube:∀t∈Icc (0:ℝ) T,∀ᵐy∂(volume:Measure Plane),μ l t y≠0→(b t,y)∈K:=by
        intro t ht
        simpa only [b,add_zero] using hTube t ht 0 (Metric.mem_closedBall_self hr.le)
      exact (OffSourceVelocityC1.canonical_velocity_c1 hT hK hgap (hCent j).2.1
        (hCent j).2.2.2.2 hflow hΩtr hΩ1 hΩTop (htr l)
        (memLp_one_iff_integrable.mp (h1 l)) (hc l) (hμ l) hBaseTube).2.2.2.2.2.2
    have hBase:ContDiffOn ℝ 1 (fun t=>V t (b t)) (Ioo 0 T):=
      ContDiffOn.sum (fun l hl=>(hBaseTag l hl).const_smul (Γ*ε l))
    let W (t:ℝ) (z:Plane):=V t (b t+z)
    let B:=Ioo (0:ℝ) T×ˢMetric.ball (0:Plane) r
    let F (p:ℝ×Plane):=(p.1,b p.1+p.2)
    have hF:ContDiffOn ℝ 1 F B:=contDiffOn_fst.prodMk
      (((hCent j).2.2.2.2.comp contDiffOn_fst (fun _ hp=>hp.1)).add contDiffOn_snd)
    have hFMap (p:ℝ×Plane) (hp:p∈B):F p∈U j:=
      ⟨hp.1,by simpa only [F,b,Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hp.2⟩
    have hWD (t:ℝ) (ht:t∈Ioo (0:ℝ) T):DifferentiableOn ℝ (W t) (Metric.ball 0 r):=by
      intro z hz
      exact ((hD (F (t,z)) (hFMap (t,z) ⟨ht,hz⟩)).comp z
        (differentiableAt_id.const_add (b t))).differentiableWithinAt
    have hWEq (p:ℝ×Plane) (hp:p∈B):
        fderiv ℝ (W p.1) p.2=fderiv ℝ (V (F p).1) (F p).2:=by
      have hh:=(hD (F p) (hFMap p hp)).hasFDerivAt.comp p.2
        ((hasFDerivAt_id p.2).const_add (b p.1))
      simpa only [W,F,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using hh.fderiv
    have hWG:ContDiffOn ℝ 1 (fun p:ℝ×Plane=>fderiv ℝ (W p.1) p.2) B:=
      (hGradient.comp hF hFMap).congr hWEq
    have hCentered:=CenteredVelocityC1.contDiffOn_centered isOpen_Ioo hr hWD hWG
    have hWC:ContDiffOn ℝ 1 (fun p:ℝ×Plane=>W p.1 p.2) B:=by
      apply (hCentered.add (hBase.comp contDiffOn_fst (fun _ hp=>hp.1))).congr
      intro p _hp
      simp only [W,Function.comp_apply,add_zero,sub_add_cancel]
    let Q (p:ℝ×Plane):=(p.1,p.2-b p.1)
    have hQ:ContDiffOn ℝ 1 Q (U j):=contDiffOn_fst.prodMk
      (contDiffOn_snd.sub ((hCent j).2.2.2.2.comp contDiffOn_fst (fun _ hp=>hp.1)))
    have hQMap (p:ℝ×Plane) (hp:p∈U j):Q p∈B:=
      ⟨hp.1,by simpa only [Q,b,Metric.mem_ball,dist_eq_norm,sub_zero] using hp.2⟩
    apply (hWC.comp hQ hQMap).congr
    intro p _hp
    change V p.1 p.2=V p.1 (b p.1+(p.2-b p.1))
    rw [←add_sub_assoc,add_sub_cancel_left]
  refine ⟨hG.1,?_,hG.2.1⟩
  exact ContDiffOn.iUnion_of_isOpen (fun j:P=>hVC j j.property) (fun j:P=>hOpen j)

end EulerLean.Patch.CanonicalPairCompanionVelocityC1
