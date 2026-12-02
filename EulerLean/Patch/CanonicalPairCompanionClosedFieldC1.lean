import EulerLean.Patch.CanonicalPairCompanionMaterialC1
import EulerLean.Patch.OffSourceGradientContinuity
import EulerLean.Euler.OffSourceKernelDivCurl
import EulerLean.Patch.ExteriorComplexAnalytic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Actual companion field on closed receiving tubes

Source PDF25--26,31--32. Compact active pair tubes and the SAME original
strong L1 transported classes give genuine ORIGINAL-K row integrability
and closed joint field continuity. Actual off-source spatial derivatives
and div/curl cancellation precede spatial analyticity at each closed time.
No tag Top, incoming current norm, temporal infinity, endpoint time jet,
material budget or point-source replacement is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairCompanionClosedFieldC1
open Set Filter MeasureTheory Euler TransportMoment Euler.PlanarDivCurl Euler.PlanarConvection
open scoped ENNReal Topology

private theorem continuous_velocity {A:Type*} [TopologicalSpace A]
    {K:Set (Plane×Plane)} (hK:IsCompact K) (hgap:K⊆OffSourceGradientTransport.offDiagonal)
    (μ:A→Plane→ℝ) (hm:∀a,MemLp (μ a) 1 volume)
    (hmc:Continuous (fun a=>(hm a).toLp (μ a)))
    (x:A→Plane) (hx:Continuous x)
    (hTube:∀a,∀ᵐy∂(volume:Measure Plane),μ a y≠0→(x a,y)∈K):
    (∀a,Integrable (fun y:Plane=>μ a y • kernel (x a-y)) volume) ∧
      Continuous (fun a=>canonicalVelocity (μ a) (x a)):=by
  obtain ⟨χ,U,hχ,_hc,hsupp,_hrange,_hU,hKU,_hUS,he⟩:=
    CompactScalarExtension.exists_smooth_cutoff hK OffSourceGradientTransport.isOpen_offDiagonal hgap
  let H (p:Plane×Plane):=χ p • kernel (p.1-p.2)
  have hH:Continuous H:=by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp:p∈OffSourceGradientTransport.offDiagonal
    · have hSub:ContinuousAt (fun q:Plane×Plane=>q.1-q.2) p:=
        continuous_fst.continuousAt.sub continuous_snd.continuousAt
      have hKernel:ContinuousAt (fun q:Plane×Plane=>kernel (q.1-q.2)) p:=
        (Vortex.kernel_contDiffAt hp).continuousAt.comp (f:=fun q:Plane×Plane=>q.1-q.2) hSub
      exact hχ.continuous.continuousAt.smul hKernel
    · have hz:χ=ᶠ[𝓝 p] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun h=>hp (hsupp h))
      have hzero:(fun _:Plane×Plane=>(0:Plane))=ᶠ[𝓝 p] H:=by
        filter_upwards [hz] with q hq
        change χ q=0 at hq
        simp only [H,hq,zero_smul]
      exact continuousAt_const.congr hzero
  let D:Set Plane:=Prod.snd '' K
  have hD:IsCompact D:=hK.image continuous_snd
  have hs (a:A):∀ᵐy∂(volume:Measure Plane),y∉D→μ a y=0:=by
    filter_upwards [hTube a] with y hy hn
    by_contra hz
    exact hn ⟨(x a,y),hy hz,rfl⟩
  have hTest:Continuous (fun p:A×Plane=>H (x p.1,p.2)):=
    hH.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  have hPair:=MovingL1CarrierIntegral.continuous_weighted hD μ hm hmc hs
    (fun a y=>H (x a,y)) hTest
  have heq (a:A):(fun y:Plane=>μ a y • H (x a,y))=ᵐ[volume]
      (fun y:Plane=>μ a y • kernel (x a-y)):=by
    filter_upwards [hTube a] with y hy
    by_cases hz:μ a y=0
    · simp only [hz,zero_smul]
    · dsimp only [H]
      rw [he (hKU (hy hz)),one_smul]
  exact ⟨fun a=>(hPair.1 a).congr (heq a),
    hPair.2.congr (fun a=>integral_congr_ae (heq a))⟩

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
      ContinuousOn (Function.uncurry V)
        {p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ j) p.1) R} ∧
      ∀t∈Icc (0:ℝ) T,
        ContDiffOn ℝ (⊤:ℕ∞) (V t) (Metric.ball (centroid (μ j) t) R) ∧
        ∀x∈Metric.ball (centroid (μ j) t) R,
          LinearMap.trace ℝ Plane (fderiv ℝ (V t) x).toLinearMap=0 ∧
          curlMap (fderiv ℝ (V t) x)=0 :=by
  let J:Finset (Fin 4):=Finset.univ\P
  let V:=CanonicalPairCompanionMaterialC1.field Γ ε μ P
  have hCent (l:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr l) (memLp_one_iff_integrable.mp (h1 l)) (hc l) (hμ l)
  have hbC (l:Fin 4):ContinuousOn (centroid (μ l)) (Icc (0:ℝ) T):=by
    simpa only [uIcc_of_le hT.le] using (hCent l).2.1.continuousOn
  have hCurrent (l:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T):Integrable (μ l t) volume:=
    memLp_one_iff_integrable.mp (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr l) (h1 l) t ht).1
  dsimp only
  intro j hj
  let D:={p:ℝ×Plane|p.1∈Icc (0:ℝ) T ∧ p.2∈Metric.closedBall (centroid (μ j) p.1) R}
  have hC (l:Fin 4) (hl:l∈J):Continuous (fun p:D=>canonicalVelocity (μ l p.1.1) p.1.2):=by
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
    exact (continuous_velocity hK hgap (fun p:D=>μ l p.1.1) hm hmc (fun p=>p.1.2) hx hTubeP).2
  constructor
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_finsetSum J (fun l hl=>(hC l hl).const_smul (Γ*ε l))
  · intro t ht
    let B:=Metric.ball (centroid (μ j) t) R
    have hSpatial (x:Plane) (hx:x∈B):DifferentiableAt ℝ (V t) x ∧
        divergenceMap (fderiv ℝ (V t) x)=0 ∧ curlMap (fderiv ℝ (V t) x)=0:=by
      have hSource (l:Fin 4) (hl:l∈J):=
        OffSourceKernelDivCurl.hasFDerivAt_div_curl (hCurrent l t ht) aemeasurable_id
          (by linarith only [hmargin]:0<ell-R-s) (show ∀ᵐy∂(volume:Measure Plane),
            μ l t y≠0→ell-R-s≤‖x-y‖ from by
            filter_upwards [hcarrier t ht l hl] with y hy hn
            have hymem:y∈Metric.closedBall (centroid (μ l) t) s:=by
              by_contra hout
              exact hn (hy hout)
            have htri:=dist_triangle4 (centroid (μ j) t) x y (centroid (μ l) t)
            have hxr:=Metric.mem_ball.mp hx
            have hys:=Metric.mem_closedBall.mp hymem
            have hs:=hsep t ht j hj l hl
            rw [dist_comm (centroid (μ j) t) x] at htri
            simp only [dist_eq_norm] at htri hxr hys
            linarith only [htri,hxr,hys,hs])
      have hSrc (l:Fin 4) (hl:l∈J):
          HasFDerivAt (canonicalVelocity (μ l t)) (fderiv ℝ (canonicalVelocity (μ l t)) x) x ∧
          divergenceMap (fderiv ℝ (canonicalVelocity (μ l t)) x)=0 ∧
          curlMap (fderiv ℝ (canonicalVelocity (μ l t)) x)=0:=by
        have hh:=hSource l hl
        simp only [id_eq] at hh
        exact ⟨hh.2.1.differentiableAt.hasFDerivAt,hh.2.2⟩
      have hFirst:HasFDerivAt (V t)
          (∑l∈J,(Γ*ε l) • fderiv ℝ (canonicalVelocity (μ l t)) x) x:=
        HasFDerivAt.fun_sum (fun l hl=>(hSrc l hl).1.const_smul (Γ*ε l))
      refine ⟨hFirst.differentiableAt,?_,?_⟩
      · rw [hFirst.fderiv,map_sum]
        apply Finset.sum_eq_zero
        intro l hl
        rw [map_smul,(hSrc l hl).2.1,smul_zero]
      · rw [hFirst.fderiv,map_sum]
        apply Finset.sum_eq_zero
        intro l hl
        rw [map_smul,(hSrc l hl).2.2,smul_zero]
    have hDiff:DifferentiableOn ℝ (V t) B:=fun x hx=>(hSpatial x hx).1.differentiableWithinAt
    have ha:=ExteriorComplexAnalytic.analyticOnNhd_conjugate Metric.isOpen_ball hDiff
      (fun x hx=>(hSpatial x hx).2.1) (fun x hx=>(hSpatial x hx).2.2)
    refine ⟨?_,?_⟩
    · intro x hx
      have hF:ContDiffAt ℝ (⊤:ℕ∞) (fun z=>star (V t z)) x:=(ha x hx).contDiffAt.restrict_scalars ℝ
      have hV:=Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x hF
      change ContDiffAt ℝ (⊤:ℕ∞) (fun z=>star (star (V t z))) x at hV
      simpa only [star_star] using hV.contDiffWithinAt
    · intro x hx
      simpa only [divergenceMap_apply] using (hSpatial x hx).2

end EulerLean.Patch.CanonicalPairCompanionClosedFieldC1
