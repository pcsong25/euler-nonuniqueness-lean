import EulerLean.Patch.CanonicalPairExteriorMaterialC1
import EulerLean.Patch.CanonicalPairCompanionVelocityC1
import EulerLean.Patch.CanonicalPairCompanionClosedDerivativesC1
import EulerLean.Patch.CanonicalPairCompanionClosedFieldC1
import EulerLean.Patch.StoppedHierarchyOffsetTube

/-!
# Genuine qualitative regularity of the literal total-minus-pair exterior

Source PDF25--26,31--32. Current original kernel integrability precedes
the global finite pair/complement split. Actual spatial derivatives and
a WHOLE observation-neighborhood gradient identity precede the Hessian.
Closed V/DV/H continuity, per-closed-time spatial infinity/div/curl, and
interior joint V/gradient C1 retain the SAME original field and clock.
No endpoint time jet, temporal infinity or material budget is asserted.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairExteriorRegularityC1
open Set Filter MeasureTheory Euler TransportMoment Euler.PlanarDivCurl Euler.PlanarConvection
open scoped ENNReal Topology

private theorem finite_spatial_data {A ι:Type*} [TopologicalSpace A]
    (I:Finset ι) (c:ι→ℝ) (μ:ι→A→Plane→ℝ)
    (hm:∀i∈I,∀a,MemLp (μ i a) 1 volume)
    (hmc:∀(i:ι)(hi:i∈I),Continuous (fun a=>(hm i hi a).toLp (μ i a)))
    (x:A→Plane) (hx:Continuous x)
    (hTube:∀i∈I,∃K:Set (Plane×Plane),IsCompact K ∧
      K⊆OffSourceGradientTransport.offDiagonal ∧
      ∀a,∀ᵐy∂(volume:Measure Plane),μ i a y≠0→(x a,y)∈K) :
    let F:=fun a z=>∑i∈I,c i • canonicalVelocity (μ i a) z
    (∀a,DifferentiableAt ℝ (F a) (x a) ∧
      DifferentiableAt ℝ (fderiv ℝ (F a)) (x a) ∧
      ∀ᶠz in 𝓝 (x a),DifferentiableAt ℝ (F a) z) ∧
    Continuous (fun a=>fderiv ℝ (F a) (x a)) ∧
    Continuous (fun a=>fderiv ℝ (fderiv ℝ (F a)) (x a)) :=by
  classical
  let F:=fun a z=>∑i∈I,c i • canonicalVelocity (μ i a) z
  let : ContinuousENorm (Plane→L[ℝ](Plane→L[ℝ]Plane)) :=
    @SeminormedAddGroup.toContinuousENorm (Plane→L[ℝ](Plane→L[ℝ]Plane)) inferInstance
  have hData (i:ι) (hi:i∈I):
      (∀a,DifferentiableAt ℝ (canonicalVelocity (μ i a)) (x a) ∧
        DifferentiableAt ℝ (fderiv ℝ (canonicalVelocity (μ i a))) (x a) ∧
        ∀ᶠz in 𝓝 (x a),DifferentiableAt ℝ (canonicalVelocity (μ i a)) z) ∧
      Continuous (fun a=>fderiv ℝ (canonicalVelocity (μ i a)) (x a)) ∧
      Continuous (fun a=>fderiv ℝ (fderiv ℝ (canonicalVelocity (μ i a))) (x a)) :=by
    obtain ⟨K,hK,hgap,ht⟩:=hTube i hi
    have hG:=OffSourceGradientContinuity.continuous_gradient hK hgap (μ i) (hm i hi) (hmc i hi) x hx ht
    have hH:=OffSourceHessianContinuity.continuous_hessian hK hgap (μ i) (hm i hi) (hmc i hi) x hx ht
    obtain ⟨d,hd,hKd⟩:=OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
    have hg (a:A):∀ᵐy∂(volume:Measure Plane),μ i a y≠0→d≤‖x a-y‖:=
      (ht a).mono (fun y hy hn=>hKd _ (hy hn))
    refine ⟨?_,hG.2,hH.2.2⟩
    intro a
    have hF:=OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hm i hi a))
      aemeasurable_id hd (hg a)
    refine ⟨hF.2.2.differentiableAt,(hH.2.1 a).differentiableAt,?_⟩
    filter_upwards [Metric.ball_mem_nhds (x a) (half_pos hd)] with z hz
    have hgz:∀ᵐy∂(volume:Measure Plane),μ i a y≠0→d/2≤‖z-y‖:=by
      filter_upwards [hg a] with y hy hn
      have hxz:‖x a-z‖<d/2:=by simpa only [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hz
      linarith only [hy hn,hxz,norm_sub_le_norm_sub_add_norm_sub (x a) z y]
    exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hm i hi a))
      aemeasurable_id (half_pos hd) hgz).2.2.differentiableAt
  have hFirst (a:A):HasFDerivAt (F a)
      (∑i∈I,c i • fderiv ℝ (canonicalVelocity (μ i a)) (x a)) (x a):=
    HasFDerivAt.fun_sum (fun i hi=>((hData i hi).1 a).1.hasFDerivAt.const_smul (c i))
  have hNear (a:A):∀ᶠz in 𝓝 (x a),∀i∈I,DifferentiableAt ℝ (canonicalVelocity (μ i a)) z:=
    I.eventually_all.mpr (fun i hi=>((hData i hi).1 a).2.2)
  have hGerm (a:A):fderiv ℝ (F a)=ᶠ[𝓝 (x a)]
      (fun z=>∑i∈I,c i • fderiv ℝ (canonicalVelocity (μ i a)) z):=by
    filter_upwards [hNear a] with z hz
    exact (HasFDerivAt.fun_sum (fun i hi=>(hz i hi).hasFDerivAt.const_smul (c i))).fderiv
  have hSecond (a:A):HasFDerivAt (fderiv ℝ (F a))
      (∑i∈I,c i • fderiv ℝ (fderiv ℝ (canonicalVelocity (μ i a))) (x a)) (x a):=
    (HasFDerivAt.fun_sum (fun i hi=>((hData i hi).1 a).2.1.hasFDerivAt.const_smul (c i))).congr_of_eventuallyEq (hGerm a)
  refine ⟨fun a=>⟨(hFirst a).differentiableAt,(hSecond a).differentiableAt,?_⟩,?_,?_⟩
  · exact (hNear a).mono (fun z hz=>(HasFDerivAt.fun_sum
      (fun i hi=>(hz i hi).hasFDerivAt.const_smul (c i))).differentiableAt)
  · exact (continuous_finsetSum I (fun i hi=>(hData i hi).2.1.const_smul (c i))).congr
      (fun a=>(hFirst a).fderiv.symm)
  · exact (continuous_finsetSum I (fun i hi=>(hData i hi).2.2.const_smul (c i))).congr
      (fun a=>(hSecond a).fderiv.symm)

theorem source_data {T q L δ R s ell:ℝ} (hT:0<T) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (hR:0<R) (hmargin:R+s<ell)
    {n N:ℕ} (hnN:n≤N) (hRmax:R≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀l,Flow.ExactTransportOn T (μ k l) (μ₀ k l) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀l,MemLp (μ₀ k l) 1 volume)
    (hTop:∀k≤N,∀l,MemLp (μ₀ k l) ⊤ volume)
    (hpos:∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k l y)
    (hmass:∀k≤N,∀l,(∫y:Plane,μ₀ k l y)=1)
    (hCS:∀k≤N,∀l,HasCompactSupport (μ₀ k l))
    (hμ:∀k≤N,∀l,AEStronglyMeasurable (Function.uncurry (μ k l))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k l t y=0)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ell≤‖centroid (μ n j) t-centroid (μ n l) t‖) :
    let Γ:=Scales.Gamma q L n
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let U:=CanonicalPairCompanionMaterialC1.domain T R (μ n) P
    (∀t∈Icc (0:ℝ) T,∀x:Plane,
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l t y • kernel (x-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l t y) • kernel (x-y)) volume ∧
      F t x=HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l t) x+
        CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P t x) ∧
    IsOpen U ∧ ContDiffOn ℝ 1 (Function.uncurry F) U ∧
    ContDiffOn ℝ 1 (fun p:ℝ×Plane=>fderiv ℝ (F p.1) p.2) U ∧
    ∀j∈P,
      let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ n j) p.1) R}
      ContinuousOn (Function.uncurry F) D ∧
      ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (F p.1) p.2) D ∧
      ContinuousOn (fun p:ℝ×Plane=>fderiv ℝ (fderiv ℝ (F p.1)) p.2) D ∧
      ∀t∈Icc (0:ℝ) T,
        ContDiffOn ℝ (⊤:ℕ∞) (F t) (Metric.ball (centroid (μ n j) t) R) ∧
        ∀x∈Metric.ball (centroid (μ n j) t) R,
          LinearMap.trace ℝ Plane (fderiv ℝ (F t) x).toLinearMap=0 ∧
          curlMap (fderiv ℝ (F t) x)=0 :=by
  classical
  dsimp only
  let Γ:=Scales.Gamma q L n
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let VR:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l t)
  let VC:=CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P
  let U:=CanonicalPairCompanionMaterialC1.domain T R (μ n) P
  have hm (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (l:Fin 4):=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (h1 k hk l) t ht
  have hmt (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (l:Fin 4):=
    Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (hTop k hk l) t ht
  have hSplit (t:ℝ) (ht:t∈Icc (0:ℝ) T) (x:Plane):
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l t y • kernel (x-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l t y) • kernel (x-y)) volume ∧
      F t x=VR t x+VC t x:=by
    have hh:=CanonicalPairExteriorMaterialC1.canonical_split q L hnN ε (fun k l=>μ k l t) P x
      (fun k hk l=>(hm t ht k hk l).1) (fun k hk l=>(hmt t ht k hk l).1)
    have hID:canonicalVelocity (Ω t) x=canonicalVelocity
        (HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l t)) x:=
      (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
        μ μ₀ htr hInit h1 hTop t ht x).2.2.2.1
    refine ⟨hh.1,hh.2.1,?_⟩
    change canonicalVelocity (Ω t) x-_=_
    rw [hID]
    exact hh.2.2
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (l:Fin 4):
      centroid (μ n l) t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr n hnN l t ht) (memLp_one_iff_integrable.mp (h1 n hnN l)) (hpos n hnN l)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall (hm t ht n hnN l).1 (hmt t ht n hnN l).1
      hp.2.1 (hp.2.2.trans (hmass n hnN l)) (mul_nonneg hδ (Scales.R_pos L n).le)
      (hcarrier t ht n hnN l)).2.2
  have hRemote (j:Fin 4):=ReferenceHierarchyVelocityC1.velocity_gradient_c1 hT hL hδ hδmax hR q N n hnN j ε
    hRmax hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hCS hμ (fun t ht=>hCenters t ht j) hcarrier
  have hComp:=CanonicalPairCompanionVelocityC1.velocity_gradient_c1 hT hR hmargin hflow hΩtr hΩ1 hΩTop
    Γ ε P (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hCS n hnN) (hμ n hnN) hlocal hsep
  have hCompClosed:=CanonicalPairCompanionClosedFieldC1.properties hT hmargin hflow hΩtr hΩ1 hΩTop
    Γ ε P (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hCS n hnN) (hμ n hnN) hlocal hsep
  have hCompDeriv:=CanonicalPairCompanionClosedDerivativesC1.properties hT hmargin hflow hΩtr hΩ1 hΩTop
    Γ ε P (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hCS n hnN) (hμ n hnN) hlocal hsep
  let Rplus:=(R+ell-s)/2
  have hRR:R<Rplus:=by dsimp only [Rplus];linarith only [hmargin]
  have hMplus:Rplus+s<ell:=by dsimp only [Rplus];linarith only [hmargin]
  have hLarge:=CanonicalPairCompanionClosedFieldC1.properties hT hMplus hflow hΩtr hΩ1 hΩTop
    Γ ε P (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hCS n hnN) (hμ n hnN) hlocal hsep
  have hData (j:Fin 4) (hj:j∈P):
      let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ n j) p.1) R}
      (∀p:D,DifferentiableAt ℝ (VR p.1.1) p.1.2 ∧
        DifferentiableAt ℝ (fderiv ℝ (VR p.1.1)) p.1.2 ∧
        ∀ᶠz in 𝓝 p.1.2,DifferentiableAt ℝ (VR p.1.1) z) ∧
      Continuous (fun p:D=>fderiv ℝ (VR p.1.1) p.1.2) ∧
      Continuous (fun p:D=>fderiv ℝ (fderiv ℝ (VR p.1.1)) p.1.2):=by
    let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ n j) p.1) R}
    let I:=((Finset.range (N+1)).erase n)×ˢ(Finset.univ:Finset (Fin 4))
    have hkN (a:ℕ×Fin 4) (ha:a∈I):a.1≤N:=
      Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_product.mp ha).1).2)
    let hmem (a:ℕ×Fin 4) (ha:a∈I) (p:D):MemLp (μ a.1 a.2 p.1.1) 1 volume:=
      (hm p.1.1 p.2.1 a.1 (hkN a ha) a.2).1
    have hmc (a:ℕ×Fin 4) (ha:a∈I):Continuous (fun p:D=>(hmem a ha p).toLp (μ a.1 a.2 p.1.1)):=
      (Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htr a.1 (hkN a ha) a.2)
        (h1 a.1 (hkN a ha) a.2)).comp
        (show Continuous (fun p:D=>(⟨p.1.1,p.2.1⟩:Icc (0:ℝ) T)) from
          (continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have hTube (a:ℕ×Fin 4) (ha:a∈I):∃K:Set (Plane×Plane),IsCompact K ∧
        K⊆OffSourceGradientTransport.offDiagonal ∧∀p:D,∀ᵐy∂(volume:Measure Plane),
          μ a.1 a.2 p.1.1 y≠0→(p.1.2,y)∈K:=by
      obtain ⟨K,hK,hgap,ht⟩:=StoppedHierarchyOffsetTube.exists_compact_offset_tube hL hδ hδmax
        (Finset.mem_erase.mp (Finset.mem_product.mp ha).1).1.symm hZ
        (fun t ht=>hcarrier t ht a.1 (hkN a ha) a.2)
      refine ⟨K,hK,hgap,?_⟩
      intro p
      have hp:p.1.2∈Metric.closedBall (Z p.1.1+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=by
        have ht:=dist_triangle p.1.2 (centroid (μ n j) p.1.1) (Z p.1.1+(Scales.R L n:Plane))
        have hx:=Metric.mem_closedBall.mp p.2.2
        have hb:=Metric.mem_closedBall.mp (hCenters p.1.1 p.2.1 j)
        exact Metric.mem_closedBall.mpr (by linarith only [ht,hx,hb,hRmax])
      have hz:p.1.2-(Z p.1.1+(Scales.R L n:Plane))∈Metric.closedBall (0:Plane) (2*δ*Scales.R L n):=by
        simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hp
      have he:Z p.1.1+(Scales.R L n:Plane)+(p.1.2-(Z p.1.1+(Scales.R L n:Plane)))=p.1.2:=
        add_sub_cancel _ _
      simpa only [he] using ht p.1.1 p.2.1 _ hz
    have hh:=finite_spatial_data I (fun a=>Scales.Gamma q L a.1*ε a.2)
      (fun a (p:D)=>μ a.1 a.2 p.1.1) hmem hmc (fun p:D=>p.1.2)
      (continuous_snd.comp continuous_subtype_val) hTube
    have hField (p:D):(fun z=>∑a∈I,(Scales.Gamma q L a.1*ε a.2) •
        canonicalVelocity (μ a.1 a.2 p.1.1) z)=VR p.1.1:=by
      funext z
      simp only [I,Finset.sum_product,VR,HierarchyExteriorFiniteGradient.field]
    dsimp only at hh
    simpa only [hField] using hh
  have hClosed (j:Fin 4) (hj:j∈P):
      let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ n j) p.1) R}
      (∀p:D,fderiv ℝ (F p.1.1) p.1.2=fderiv ℝ (VR p.1.1) p.1.2+fderiv ℝ (VC p.1.1) p.1.2) ∧
      (∀p:D,fderiv ℝ (fderiv ℝ (F p.1.1)) p.1.2=
        fderiv ℝ (fderiv ℝ (VR p.1.1)) p.1.2+fderiv ℝ (fderiv ℝ (VC p.1.1)) p.1.2):=by
    let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ n j) p.1) R}
    have hAt (p:D):
        fderiv ℝ (F p.1.1) p.1.2=fderiv ℝ (VR p.1.1) p.1.2+fderiv ℝ (VC p.1.1) p.1.2 ∧
        fderiv ℝ (fderiv ℝ (F p.1.1)) p.1.2=
          fderiv ℝ (fderiv ℝ (VR p.1.1)) p.1.2+fderiv ℝ (fderiv ℝ (VC p.1.1)) p.1.2:=by
      have hx:p.1.2∈Metric.ball (centroid (μ n j) p.1.1) Rplus:=
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp p.2.2).trans_lt hRR)
      have hC:=((hLarge j hj).2 p.1.1 p.2.1).1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
      have hF:F p.1.1=fun z=>VR p.1.1 z+VC p.1.1 z:=
        funext (fun z=>(hSplit p.1.1 p.2.1 z).2.2)
      constructor
      · rw [hF]
        exact (((hData j hj).1 p).1.hasFDerivAt.fun_add (hC.differentiableAt (by simp)).hasFDerivAt).fderiv
      · have hNear:fderiv ℝ (F p.1.1)=ᶠ[𝓝 p.1.2]
            (fun z=>fderiv ℝ (VR p.1.1) z+fderiv ℝ (VC p.1.1) z):=by
          filter_upwards [((hData j hj).1 p).2.2,Metric.isOpen_ball.mem_nhds hx] with z hz hzc
          rw [hF]
          have hcz:DifferentiableAt ℝ (VC p.1.1) z:=
            (((hLarge j hj).2 p.1.1 p.2.1).1.contDiffAt
              (Metric.isOpen_ball.mem_nhds hzc)).differentiableAt (by simp)
          exact (hz.hasFDerivAt.fun_add hcz.hasFDerivAt).fderiv
        have hC2:ContDiffAt ℝ 2 (VC p.1.1) p.1.2:=hC.of_le
          (WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞)≤⊤))
        exact ((((hData j hj).1 p).2.1.hasFDerivAt.fun_add
          ((hC2.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).congr_of_eventuallyEq hNear).fderiv
    exact ⟨fun p=>(hAt p).1,fun p=>(hAt p).2⟩
  have hFV:ContDiffOn ℝ 1 (Function.uncurry F) U:=by
    have hVR:ContDiffOn ℝ 1 (Function.uncurry VR) U:=
      ContDiffOn.iUnion_of_isOpen (fun j:P=>(hRemote j).2.2.1) (fun j:P=>(hRemote j).2.1)
    apply (hVR.add hComp.2.1).congr
    intro p hp
    obtain ⟨j,hj⟩:=mem_iUnion.mp hp
    exact (hSplit p.1 (Ioo_subset_Icc_self hj.1) p.2).2.2
  have hFG:ContDiffOn ℝ 1 (fun p:ℝ×Plane=>fderiv ℝ (F p.1) p.2) U:=by
    have hVR:ContDiffOn ℝ 1 (fun p:ℝ×Plane=>fderiv ℝ (VR p.1) p.2) U:=
      ContDiffOn.iUnion_of_isOpen (fun j:P=>(hRemote j).2.2.2.1) (fun j:P=>(hRemote j).2.1)
    apply (hVR.add hComp.2.2).congr
    intro p hp
    obtain ⟨j,hj⟩:=mem_iUnion.mp hp
    exact (hClosed j j.property).1 ⟨p,Ioo_subset_Icc_self hj.1,Metric.ball_subset_closedBall hj.2⟩
  refine ⟨hSplit,hComp.1,hFV,hFG,?_⟩
  intro j hj
  refine ⟨?_,?_,?_,?_⟩
  · apply ((hRemote j).1.mono (fun p hp=>⟨hp.1,mem_univ _⟩)).add ((hCompClosed j hj).1) |>.congr
    intro p hp
    exact (hSplit p.1 hp.1 p.2).2.2
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((hData j hj).2.1.add (continuousOn_iff_continuous_domRestrict.mp (hCompDeriv j hj).1)).congr
      (fun p=>((hClosed j hj).1 p).symm)
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact ((hData j hj).2.2.add (continuousOn_iff_continuous_domRestrict.mp (hCompDeriv j hj).2)).congr
      (fun p=>((hClosed j hj).2 p).symm)
  · intro t ht
    have hMap:Metric.ball (centroid (μ n j) t) R⊆
        Metric.ball (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=by
      intro x hx
      have htri:=dist_triangle x (centroid (μ n j) t) (Z t+(Scales.R L n:Plane))
      have hx':=Metric.mem_ball.mp hx
      have hb:=Metric.mem_closedBall.mp (hCenters t ht j)
      exact Metric.mem_ball.mpr (by linarith only [htri,hx',hb,hRmax])
    have hSpatial:=HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) (n:=n) hL hδ hδmax ε
      (fun k l=>μ k l t) (Z t) (fun k hk l=>memLp_one_iff_integrable.mp (hm t ht k hk l).1)
      (hcarrier t ht)
    refine ⟨((hSpatial.1.mono hMap).add ((hCompClosed j hj).2 t ht).1).congr
      (fun x _=>(hSplit t ht x).2.2),?_⟩
    intro x hx
    have hEq: fderiv ℝ (F t) x=fderiv ℝ (VR t) x+fderiv ℝ (VC t) x:=
      (hClosed j hj).1 ⟨(t,x),ht,Metric.ball_subset_closedBall hx⟩
    have hDivR:divergenceMap (fderiv ℝ (VR t) x)=0:=(hSpatial.2 x (hMap hx)).1
    have hDivC:divergenceMap (fderiv ℝ (VC t) x)=0:=by
      simpa only [divergenceMap_apply] using (((hCompClosed j hj).2 t ht).2 x hx).1
    constructor
    · rw [←divergenceMap_apply,hEq,map_add,hDivR,hDivC,add_zero]
    · rw [hEq,map_add,(hSpatial.2 x (hMap hx)).2,(((hCompClosed j hj).2 t ht).2 x hx).2,add_zero]

end EulerLean.Patch.CanonicalPairExteriorRegularityC1
