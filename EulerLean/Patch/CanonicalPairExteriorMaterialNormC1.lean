import EulerLean.Patch.CanonicalPairExteriorRegularityC1
import EulerLean.Patch.CanonicalPairSourcePointVelocity
import EulerLean.Patch.SourceExteriorMaterialNormC1
import EulerLean.Patch.TransportedClusterCanonicalRegularity

/-!
# Literal full-pair material norm from actual original transport

Source PDF25,30--32,41--42. Original initial partition and SAME transports
identify the actual canonical total-minus-pair field. Frozen labels are
the ACTUAL subtype of P, independent of receiving labels; weights remain
physical Gamma_n*epsilon. Genuine C1 and all active material rows supply
raw finite norms before toReal. Positive continuous geometric clearance
gives a true L1 envelope before integral comparison. No incoming field,
material derivative, current norm, B measurability/L1 or budget is used.
No endpoint material jet, temporal infinity or concentration is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairExteriorMaterialNormC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open scoped ENNReal Topology

theorem source_data {T q L δ c r s ellCenter aPole:ℝ}
    (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hcGap:0<c) (hc1:c≤1) (hr:0<r) (hmargin:3*r+s<ellCenter) (ha:0<aPole)
    {n N:ℕ} (hnN:n≤N) (hrmax:3*r≤δ*Scales.R L n)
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
    (hPoint:∀t∈Icc (0:ℝ) T,∀i∈P,∀j∈P.erase i,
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
    (hPointQ:∀t∈Ioo (0:ℝ) T,∀i∈P,∀l∈P.erase i,
      aPole≤‖centroid (μ n i) t-centroid (μ n l) t‖)
    (hPatchQ:∀t∈Ioo (0:ℝ) T,∀i∈P,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n l t y≠0→aPole≤‖centroid (μ n i) t-y‖)
    (hSameComp:∀t∈Ioo (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
      ∀v∈Finset.univ.erase l,∀ᵐz∂(volume:Measure Plane),μ n v t z≠0→aPole≤‖y-z‖)
    (ell:ℝ→ℝ) (hEll:ContinuousOn ell (Icc (0:ℝ) T))
    (hell:∀t∈Icc (0:ℝ) T,0<ell t)
    (hgap:∀t∈Ioo (0:ℝ) T,∀j∈P,∀x∈Metric.closedBall (centroid (μ n j) t) (2*r),
      ∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→ell t≤‖x-y‖)
    (hDistance:∀t∈Ioo (0:ℝ) T,∀i∈P,∀j∈P,
      ∀x∈Metric.closedBall (centroid (μ n j) t) (2*r),
      ∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
        ‖centroid (μ n i) t-y‖≤4*‖x-y‖) :
    let Γ:=Scales.Gamma q L n
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let b:=fun i:P=>centroid (μ n i)
    let w:=fun i:P=>Γ*ε i
    let B:=SourceExteriorNormIdentification.materialNorm (2*r) w b F
    let M:=fun t=>((Finset.univ\P).card:ℝ)*
      (2*(12*Γ/aPole)*Γ/(ell t)^3+8*(64*Scales.h L^Scales.beta q)*Γ/(ell t)^2+
        3*Γ^2/(ell t)^4)+(131072/c)*Scales.h L^(2*Scales.beta q-1)
    ContinuousOn B (Ioo (0:ℝ) T) ∧
    AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable B ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    Integrable M ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∫t in 0..T,B t)≤∫t in 0..T,M t ∧
    ∀t∈Ioo (0:ℝ) T,
      let R:=Finset.univ.sup (fun i:P=>eLpNorm (fun x=>materialJacobian (Function.uncurry F)
        (PrescribedExteriorTransport.sourcePointVelocity w b F t i) (t,x)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t)))
      R<⊤ ∧ R≤ENNReal.ofReal (M t) ∧ B t≤M t ∧
      (∀i:P,MemLp (fun x=>materialJacobian (Function.uncurry F)
        (PrescribedExteriorTransport.sourcePointVelocity w b F t i) (t,x)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) b t))) ∧
      ∀i j:P,∀x∈Metric.closedBall (b j t) (2*r),
        ‖materialJacobian (Function.uncurry F)
          (PrescribedExteriorTransport.sourcePointVelocity w b F t i) (t,x)‖≤B t :=by
  dsimp only
  let Γ:=Scales.Gamma q L n
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let b:=fun i:P=>centroid (μ n i)
  let w:=fun i:P=>Γ*ε i
  let B:=SourceExteriorNormIdentification.materialNorm (2*r) w b F
  let M:=fun t=>((Finset.univ\P).card:ℝ)*
      (2*(12*Γ/aPole)*Γ/(ell t)^3+8*(64*Scales.h L^Scales.beta q)*Γ/(ell t)^2+
        3*Γ^2/(ell t)^4)+(131072/c)*Scales.h L^(2*Scales.beta q-1)
  have hQual:=CanonicalPairExteriorRegularityC1.source_data hT hL hδ hδmax
    (by linarith only [hr]:0<3*r) hmargin hnN hrmax ε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
  let U:=CanonicalPairCompanionMaterialC1.domain T (3*r) (μ n) P
  have hb (i:P):ContinuousOn (b i) (Icc (0:ℝ) T):=by
    have hh:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop (htr n hnN i)
      (memLp_one_iff_integrable.mp (h1 n hnN i)) (hCS n hnN i) (hμ n hnN i)
    simpa only [uIcc_of_le hT.le] using hh.2.1.continuousOn
  have hSep (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:P) (hne:j≠i):
      c*Scales.d q L n≤‖b i t-b j t‖:=
    hPoint t ht i i.property j (Finset.mem_erase.mpr ⟨fun he=>hne (Subtype.ext he),j.property⟩)
  have hTube (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (j:P) (x:Plane)
      (hx:x∈Metric.closedBall (b j t) (2*r)):(t,x)∈U:=by
    apply mem_iUnion.mpr
    refine ⟨j,ht,?_⟩
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr]))
  have hTotal:= (TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)).1
  have hOne:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hOne] at hTotal
  have hPair:= (TransportedClusterCanonicalRegularity.source_field_inputs hT.le w
    (μ:=fun i:P=>μ n i) (μ₀:=fun i:P=>μ₀ n i) hflow
    (fun i=>htr n hnN i) (fun i=>h1 n hnN i) (fun i=>hTop n hnN i)).1
  have hPairEq:ClusterVarianceDynamics.clusterVorticity w (fun i:P=>μ n i)=
      (fun t y=>∑l∈P,(Γ*ε l)*μ n l t y):=by
    funext t y
    exact Finset.sum_coe_sort P (fun l=>(Γ*ε l)*μ n l t y)
  rw [hPairEq] at hPair
  have hFC:ContinuousOn (Function.uncurry F) (Icc (0:ℝ) T×ˢuniv):=hTotal.sub hPair
  have hPV (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:P):
      PrescribedExteriorTransport.sourcePointVelocity w b F t i=
        FrozenComponentVelocity.physical q L N n ε (fun k l=>μ k l t)
          (fun l=>centroid (μ n l) t) P i:=by
    have hCur1 (k:ℕ) (hk:k≤N) (l:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr k hk l) (h1 k hk l) t ht).1
    have hCurTop (k:ℕ) (hk:k≤N) (l:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr k hk l) (hTop k hk l) t ht).1
    have hh:=CanonicalPairSourcePointVelocity.pointVelocity_eq q L hnN ε μ
      (fun l=>centroid (μ n l)) P t i hCur1 hCurTop
    change (∑j∈Finset.univ.erase i,w j • kernel (b i t-b j t))+
      (canonicalVelocity (Ω t) (b i t)-canonicalVelocity (fun y=>∑l∈P,(Γ*ε l)*μ n l t y) (b i t))=_
    rw [(TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t ht (b i t)).2.2.2.1]
    exact hh
  have hProps:=SourceExteriorMaterialNormC1.properties (by linarith only [hr]:0<2*r)
    (mul_pos hcGap (Scales.d_pos q L n)) w hb hSep hFC
    (fun t ht _=>⟨ht,mem_univ _⟩) hQual.2.1 hQual.2.2.2.1 hTube
  have hM0 (t:ℝ) (ht:t∈Icc (0:ℝ) T):0≤M t:=by
    have hEll0:=hell t ht
    have hGamma:0<Γ:=Scales.Gamma_pos q L n
    have hBeta:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
    have hPower:0<Scales.h L^(2*Scales.beta q-1):=Real.rpow_pos_of_pos (Scales.h_pos L) _
    dsimp only [M]
    positivity
  have hActual (t:ℝ) (ht:t∈Ioo (0:ℝ) T) (i j:P) (x:Plane)
      (hx:x∈Metric.closedBall (b j t) (2*r)):
      ‖materialJacobian (Function.uncurry F)
        (PrescribedExteriorTransport.sourcePointVelocity w b F t i) (t,x)‖≤M t:=by
    rw [hPV t (Ioo_subset_Icc_self ht) i]
    have hxB:x∈Metric.ball (centroid (μ n j) t) (3*r):=by
      exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr]))
    exact (CanonicalPairExteriorMaterialC1.at_time hT hq hL hScale hδ hδmax hcGap hc1
      (by linarith only [hr]:0<3*r) hmargin ha (hell t (Ioo_subset_Icc_self ht)) hnN hrmax ε hε P hZ
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier
      (fun t ht=>hPoint t (Ioo_subset_Icc_self ht)) hPatch hSameRemote hlocal hsep t ht i i.property j j.property x hxB
      (hPointQ t ht i i.property) (hPatchQ t ht i i.property) (hSameComp t ht)
      (hgap t ht j j.property x hx) (hDistance t ht i i.property j j.property x hx)).2.2.2.2.2.2
  have hMC:ContinuousOn M (Icc (0:ℝ) T):=by
    have hInv (k:ℕ):ContinuousOn (fun t=>((ell t)^k)⁻¹) (Icc (0:ℝ) T):=
      (hEll.pow k).inv₀ (fun t ht=>pow_ne_zero k (hell t ht).ne')
    simpa only [M,div_eq_mul_inv,Pi.add_def] using
      (((((hInv 3).const_mul (2*(12*Γ/aPole)*Γ)).add
        ((hInv 2).const_mul (8*(64*Scales.h L^Scales.beta q)*Γ))).add
        ((hInv 4).const_mul (3*Γ^2))).const_mul ((Finset.univ\P).card:ℝ)).add
        (continuousOn_const (c:=(131072/c)*Scales.h L^(2*Scales.beta q-1)))
  have hMI:Integrable M ((volume:Measure ℝ).restrict (Icc 0 T)):=
    hMC.integrableOn_compact isCompact_Icc
  have hBI:Integrable B ((volume:Measure ℝ).restrict (Icc 0 T)):=
    SourceExteriorMaterialNormC1.integrable (by linarith only [hr]:0<2*r)
      (mul_pos hcGap (Scales.d_pos q L n)) w hb hSep hFC
      (fun t ht _=>⟨ht,mem_univ _⟩) hQual.2.1 hQual.2.2.2.1 hTube hMI
      ((ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hActual t ht))
  have hBound (t:ℝ) (ht:t∈Ioo (0:ℝ) T):B t≤M t:=by
    change SourceExteriorNormIdentification.materialNorm (2*r) w b F t≤M t
    rw [(hProps.2.2 t ht).2.2.1]
    apply SourceExteriorSourceNorms.coefficient_le (hM0 t (Ioo_subset_Icc_self ht))
    intro ij z hz
    apply hActual t ht ij.1 ij.2 (b ij.2 t+z)
    simpa only [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hz
  have hAE:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),B t≤M t:=by
    have hh:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),B t≤M t:=
      (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>hBound t ht)
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hh
  have hInt:=intervalIntegral.integral_mono_ae_restrict hT.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hBI)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hMI) hAE
  refine ⟨hProps.1,hProps.2.1,hBI,hMI,hInt,?_⟩
  intro t ht
  refine ⟨(hProps.2.2 t ht).1,?_,hBound t ht,(hProps.2.2 t ht).2.2.2.1,(hProps.2.2 t ht).2.2.2.2⟩
  rw [(hProps.2.2 t ht).2.1]
  apply ENNReal.ofReal_le_ofReal
  rw [←(hProps.2.2 t ht).2.2.1]
  exact hBound t ht
end EulerLean.Patch.CanonicalPairExteriorMaterialNormC1
