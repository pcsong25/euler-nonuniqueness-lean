import EulerLean.Patch.CanonicalPairCompanionMaterialBoundC1
import EulerLean.Patch.ReferenceHierarchyFrozenMaterialBoundC1

/-!
# Actual total-minus-pair exterior material bound

Source PDF25--26,31--32. The field is DEFINED as the actual canonical
TOTAL minus the canonical signed PAIR density. Genuine current kernel
integrability precedes its global finite remote/complement identity.
Actual ambient spatial derivatives then identify its gradient; equality
on a TRUE spacetime neighborhood precedes its material Jacobian split.
Frozen i and receiving j in P remain independent. Whole-original-slab
geometry is retained, without stage extrapolation or endpoint time jets.

This proves gradient C1 and the material bound only. Velocity joint C1,
closed gradient continuity and actual concentration-cost integrability
remain separate qualitative/quantitative producers; none is inferred
from gradient C1 or supplied as a desired field certificate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairExteriorMaterialC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

def field (Γ:ℝ) (ε:Fin 4→ℝ) (μ:Fin 4→ℝ→Plane→ℝ)
    (Ω:ℝ→Plane→ℝ) (P:Finset (Fin 4)) (t:ℝ) (x:Plane):Plane :=
  canonicalVelocity (Ω t) x-canonicalVelocity (fun y=>∑l∈P,(Γ*ε l)*μ l t y) x

theorem canonical_split (q L:ℝ) {N n:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (P:Finset (Fin 4)) (x:Plane)
    (h1:∀k≤N,∀l,MemLp (μ k l) 1 volume) (hTop:∀k≤N,∀l,MemLp (μ k l) ⊤ volume) :
    (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l y • kernel (x-y)) volume) ∧
    Integrable (fun y:Plane=>(∑l∈P,(Scales.Gamma q L n*ε l)*μ n l y) • kernel (x-y)) volume ∧
    canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ) x-
      canonicalVelocity (fun y=>∑l∈P,(Scales.Gamma q L n*ε l)*μ n l y) x=
      HierarchyExteriorFiniteGradient.field q L N n ε μ x+
        ∑l∈Finset.univ\P,(Scales.Gamma q L n*ε l) • canonicalVelocity (μ n l) x := by
  have hTotal:=HierarchyVelocitySplitting.canonical_total q L N ε μ h1 hTop x
  have hI (l:Fin 4):Integrable (fun y:Plane=>((Scales.Gamma q L n*ε l)*μ n l y) • kernel (x-y)) volume:=
    integrable_vorticity_smul_kernel_of_memLp_one_top
      ((h1 n hnN l).const_mul (Scales.Gamma q L n*ε l))
      ((hTop n hnN l).const_mul (Scales.Gamma q L n*ε l)) x
  have hRow:(fun y:Plane=>(∑l∈P,(Scales.Gamma q L n*ε l)*μ n l y) • kernel (x-y))=
      fun y=>∑l∈P,((Scales.Gamma q L n*ε l)*μ n l y) • kernel (x-y):=by
    funext y
    exact Finset.sum_smul
  have hPair:canonicalVelocity (fun y=>∑l∈P,(Scales.Gamma q L n*ε l)*μ n l y) x=
      ∑l∈P,(Scales.Gamma q L n*ε l) • canonicalVelocity (μ n l) x:=by
    change (∫y:Plane,(∑l∈P,(Scales.Gamma q L n*ε l)*μ n l y) • kernel (x-y))=_
    rw [hRow,integral_finsetSum _ (fun l _=>hI l)]
    change (∑l∈P,canonicalVelocity (fun y=>(Scales.Gamma q L n*ε l)*μ n l y) x)=_
    simp only [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
  refine ⟨hTotal.1,by rw [hRow];exact integrable_finsetSum _ (fun l _=>hI l),?_⟩
  rw [hTotal.2,HierarchyVelocitySplitting.total_split q L hnN,hPair]
  have hFinite:=Finset.sum_sdiff (f:=fun l:Fin 4=>(Scales.Gamma q L n*ε l) • canonicalVelocity (μ n l) x)
    (Finset.subset_univ P)
  change (_+∑l:Fin 4,(Scales.Gamma q L n*ε l) • canonicalVelocity (μ n l) x)-_=_
  rw [←hFinite,←add_assoc,add_sub_cancel_right]

theorem at_time {T q L δ c r s ellCenter aPole ell:ℝ}
    (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hcGap:0<c) (hc1:c≤1) (hr:0<r) (hmargin:r+s<ellCenter) (ha:0<aPole) (hell:0<ell)
    {n N:ℕ} (hnN:n≤N) (hrmax:r≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (hPoint:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈P.erase i,
      c*Scales.d q L n≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hPatch:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i:Fin 4) (hi:i∈P) (j:Fin 4) (hj:j∈P)
    (x:Plane) (hx:x∈Metric.ball (centroid (μ n j) t) r)
    (hPointQ:∀l∈P.erase i,aPole≤‖centroid (μ n i) t-centroid (μ n l) t‖)
    (hPatchQ:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→aPole≤‖centroid (μ n i) t-y‖)
    (hSameComp:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
      ∀v∈Finset.univ.erase l,∀ᵐz∂(volume:Measure Plane),μ n v t z≠0→aPole≤‖y-z‖)
    (hgap:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→ell≤‖x-y‖)
    (hDistance:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
      ‖centroid (μ n i) t-y‖≤4*‖x-y‖) :
    let Γ:=Scales.Gamma q L n
    let F:=field Γ ε (μ n) Ω P
    let U:=CanonicalPairCompanionMaterialC1.domain T r (μ n) P
    let G:=MaterialStreamHessian.spatialJacobian (Function.uncurry F)
    let v:=FrozenComponentVelocity.physical q L N n ε (fun k l=>μ k l t)
      (fun l=>centroid (μ n l) t) P i
    (∀a∈Icc (0:ℝ) T,∀z:Plane,
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l a y • kernel (z-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l a y) • kernel (z-y)) volume ∧
      F a z=HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l a) z+
        CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P a z) ∧
    IsOpen U ∧ ContDiffOn ℝ 1 G U ∧
    (∀k∈(Finset.range (N+1)).erase n,∀l,
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Scales.Gamma q L k*ε l)*μ k l t y)
        x v (canonicalVelocity (Ω t))) volume) ∧
    (∀l∈Finset.univ\P,Integrable (ExteriorMaterialRate.materialDensity
      (fun y=>(Γ*ε l)*μ n l t y) x v (canonicalVelocity (Ω t))) volume) ∧
    fderiv ℝ G (t,x) (1,v)=PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (t,x) v+
      CanonicalPairCompanionMaterialC1.materialRate Γ ε (μ n) Ω P (t,x) v ∧
    ‖MaterialStreamHessian.materialJacobian (Function.uncurry F) v (t,x)‖≤
      ((Finset.univ\P).card:ℝ)*
        (2*(12*Γ/aPole)*Γ/ell^3+8*(64*Scales.h L^Scales.beta q)*Γ/ell^2+3*Γ^2/ell^4)+
      (131072/c)*Scales.h L^(2*Scales.beta q-1) := by
  dsimp only
  let Γ:=Scales.Gamma q L n
  let F:=field Γ ε (μ n) Ω P
  let U:=CanonicalPairCompanionMaterialC1.domain T r (μ n) P
  let G:=MaterialStreamHessian.spatialJacobian (Function.uncurry F)
  let VR:=fun a=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l a)
  let GR:=PhysicalHierarchyGradientC1.gradient q L N n ε μ
  let GC:=CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P
  let v:=FrozenComponentVelocity.physical q L N n ε (fun k l=>μ k l t)
    (fun l=>centroid (μ n l) t) P i
  have hCur1 (a:ℝ) (ha:a∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (l:Fin 4):MemLp (μ k l a) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (h1 k hk l) a ha).1
  have hCurTop (a:ℝ) (ha:a∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (l:Fin 4):MemLp (μ k l a) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (hTop k hk l) a ha).1
  have hClosed (a:ℝ) (ha:a∈Icc (0:ℝ) T) (z:Plane):
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l a y • kernel (z-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l a y) • kernel (z-y)) volume ∧
      F a z=VR a z+CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P a z:=by
    have hh:=canonical_split q L hnN ε (fun k l=>μ k l a) P z (hCur1 a ha) (hCurTop a ha)
    have hID:canonicalVelocity (Ω a) z=canonicalVelocity
        (HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l a)) z:=
      (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
        μ μ₀ htr hInit h1 hTop a ha z).2.2.2.1
    refine ⟨hh.1,hh.2.1,?_⟩
    change canonicalVelocity (Ω a) z-_=_
    rw [hID]
    exact hh.2.2
  have hCenters (a:ℝ) (ha:a∈Icc (0:ℝ) T) (l:Fin 4):
      centroid (μ n l) a∈Metric.closedBall (Z a+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at a ha)
      (htr n hnN l a ha) (memLp_one_iff_integrable.mp (h1 n hnN l)) (hpos n hnN l)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall (hCur1 a ha n hnN l) (hCurTop a ha n hnN l)
      hp.2.1 (hp.2.2.trans (hmass n hnN l)) (mul_nonneg hδ (Scales.R_pos L n).le)
      (hcarrier a ha n hnN l)).2.2
  have hActual (l:Fin 4):=ReferenceHierarchyVelocityC1.velocity_gradient_c1 hT hL hδ hδmax hr q N n hnN l ε
    hrmax hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hCS hμ (fun a ha=>hCenters a ha l) hcarrier
  have hComp:=CanonicalPairCompanionMaterialC1.gradient_c1_material hT hmargin hflow hΩtr hΩ1 hΩTop
    Γ ε P (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hCS n hnN) (hμ n hnN) hlocal hsep
  have hGR:ContDiffOn ℝ 1 GR U:=by
    exact ContDiffOn.iUnion_of_isOpen (fun l:P=>(hActual l).2.2.2.1) (fun l:P=>(hActual l).2.1)
  have hEq (p:ℝ×Plane) (hp:p∈U):G p=GR p+GC p:=by
    obtain ⟨l,hpl⟩:=mem_iUnion.mp hp
    have ha:p.1∈Icc (0:ℝ) T:=⟨hpl.1.1.le,hpl.1.2.le⟩
    have hDR:=((hActual l).2.2.1.contDiffAt ((hActual l).2.1.mem_nhds hpl)).differentiableAt (by norm_num)
    have hSlice:=hDR.hasFDerivAt.comp p.2 ((hasFDerivAt_const (𝕜:=ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2))
    have hR:DifferentiableAt ℝ (VR p.1) p.2:=hSlice.differentiableAt
    have hEach (k:Fin 4) (hk:k∈Finset.univ\P):HasFDerivAt (canonicalVelocity (μ n k p.1))
        (fderiv ℝ (canonicalVelocity (μ n k p.1)) p.2) p.2:=by
      have hGap:∀ᵐy∂(volume:Measure Plane),μ n k p.1 y≠0→ellCenter-r-s≤‖p.2-y‖:=by
        filter_upwards [hlocal p.1 ha k hk] with y hy hn
        have hymem:y∈Metric.closedBall (centroid (μ n k) p.1) s:=by
          by_contra ho
          exact hn (hy ho)
        have htri:=dist_triangle4 (centroid (μ n l) p.1) p.2 y (centroid (μ n k) p.1)
        have hxr:=Metric.mem_ball.mp hpl.2
        have hys:=Metric.mem_closedBall.mp hymem
        have hdist:=hsep p.1 ha l l.property k hk
        rw [dist_comm (centroid (μ n l) p.1) p.2] at htri
        simp only [dist_eq_norm] at htri hxr hys
        linarith only [htri,hxr,hys,hdist]
      exact (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hCur1 p.1 ha n hnN k))
        aemeasurable_id (by linarith only [hmargin]:0<ellCenter-r-s) hGap).2.2.differentiableAt.hasFDerivAt
    have hC:DifferentiableAt ℝ (CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P p.1) p.2:=by
      have hh:=HasFDerivAt.sum (fun k hk=>(hEach k hk).const_smul (Γ*ε k))
      have he:CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P p.1=
          ∑k∈Finset.univ\P,(Γ*ε k) • canonicalVelocity (μ n k p.1):=by
        funext z
        simp only [CanonicalPairCompanionMaterialC1.field,Finset.sum_apply,Pi.smul_apply]
      rw [he]
      exact hh.differentiableAt
    have hValue:F p.1=fun z=>VR p.1 z+CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P p.1 z:=
      funext (fun z=>(hClosed p.1 ha z).2.2)
    change fderiv ℝ (F p.1) p.2=_
    rw [hValue]
    exact (hR.hasFDerivAt.fun_add hC.hasFDerivAt).fderiv
  have hG:ContDiffOn ℝ 1 G U:=(hGR.add hComp.2.1).congr hEq
  have hp:(t,x)∈U:=mem_iUnion.mpr ⟨⟨j,hj⟩,ht,hx⟩
  have hDR:HasFDerivAt GR (fderiv ℝ GR (t,x)) (t,x):=
    (hGR.contDiffAt (hComp.1.mem_nhds hp)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hDC:HasFDerivAt GC (fderiv ℝ GC (t,x)) (t,x):=
    (hComp.2.1.contDiffAt (hComp.1.mem_nhds hp)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hDF:HasFDerivAt G (fderiv ℝ GR (t,x)+fderiv ℝ GC (t,x)) (t,x):=
    (hDR.fun_add hDC).congr_of_eventuallyEq (by
      filter_upwards [hComp.1.mem_nhds hp] with p hp
      exact hEq p hp)
  have hRemoteJet:=((hActual j).2.2.2.2 (t,x) ⟨ht,hx⟩ v)
  have hCompJet:=(hComp.2.2 (t,x) hp v)
  have hJac:fderiv ℝ G (t,x) (1,v)=PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (t,x) v+
      CanonicalPairCompanionMaterialC1.materialRate Γ ε (μ n) Ω P (t,x) v:=by
    have hRJ:fderiv ℝ GR (t,x) (1,v)=PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (t,x) v:=hRemoteJet.2
    have hCJ:fderiv ℝ GC (t,x) (1,v)=CanonicalPairCompanionMaterialC1.materialRate Γ ε (μ n) Ω P (t,x) v:=hCompJet.2
    rw [hDF.fderiv,add_apply,hRJ,hCJ]
  have hRemoteBound:=ReferenceHierarchyFrozenMaterialBoundC1.material_bound hT hq hL hScale hδ hδmax
    hcGap hc1 hr hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch hSameRemote t ht i hi j x hx
  have hbi:centroid (μ n i) t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=
    Metric.closedBall_subset_closedBall (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le])
      (hCenters t (Ioo_subset_Icc_self ht) i)
  have hCompBound:=CanonicalPairCompanionMaterialBoundC1.at_time hT hq hL hScale hδ hδmax hmargin ha hell hnN ε hε
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass (hCS n hnN) (hμ n hnN) P i hi hlocal hsep
    (t,x) hp (Z t) (hcarrier t (Ioo_subset_Icc_self ht)) hbi hPointQ hPatchQ hSameComp hgap hDistance
  refine ⟨hClosed,hComp.1,hG,hRemoteJet.1,hCompJet.1,hJac,?_⟩
  change ‖fderiv ℝ G (t,x) (1,v)‖≤_
  rw [hDF.fderiv,add_apply]
  exact (norm_add_le _ _).trans ((add_le_add hRemoteBound.2 hCompBound.2.2.2).trans_eq (add_comm _ _))

end EulerLean.Patch.CanonicalPairExteriorMaterialC1
