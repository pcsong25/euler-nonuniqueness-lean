import EulerLean.Patch.CanonicalPairExteriorRegularityC1
import EulerLean.Patch.CanonicalPairSourcePointVelocity
import EulerLean.Patch.SourceNormalizationNormsC1
import EulerLean.Patch.SourceNormReindex

/-!
# Actual normalized pair material cap at an honest outgoing query

PDF23--25,31--32,41--42. Original canonical total/tag transport and
INITIAL partition derive the true frozen physical velocities internally.
Only query-time companion clearances are used; outgoing D is NEVER
extrapolated before entry. Global original-slab qualitative geometry
remains explicit. Raw physical/normalized norms are finite before
conversion. The original unshifted normalization and physical Gamma
weights persist, with actual P-subtype to Fin2 reindexing.
No desired field/material/norm cap, budget, time infinity or endpoint
material jet is assumed. This is not concentration/nonexit.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairNormalizedMaterialBoundsC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem at_time {T q L δ c r s ellCenter aPole ell:ℝ}
    (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hcGap:0<c) (hc1:c≤1) (hr:0<r) (hmargin:3*r+s<ellCenter) (ha:0<aPole) (hell:0<ell)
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
    (tin σ:ℝ) (hTime:time tin (Scales.tau q L n) σ∈Ioo (0:ℝ) T)
    (e:Fin 2≃P)
    (hPointQ:∀i∈P,∀l∈P.erase i,aPole≤‖centroid (μ n i) (time tin (Scales.tau q L n) σ)-
      centroid (μ n l) (time tin (Scales.tau q L n) σ)‖)
    (hPatchQ:∀i∈P,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n l (time tin (Scales.tau q L n) σ) y≠0→
        aPole≤‖centroid (μ n i) (time tin (Scales.tau q L n) σ)-y‖)
    (hSameComp:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      μ n l (time tin (Scales.tau q L n) σ) y≠0→
      ∀v∈Finset.univ.erase l,∀ᵐz∂(volume:Measure Plane),
        μ n v (time tin (Scales.tau q L n) σ) z≠0→aPole≤‖y-z‖)
    (hgap:∀j∈P,∀x∈Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ)) (2*r),
      ∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
        μ n l (time tin (Scales.tau q L n) σ) y≠0→ell≤‖x-y‖)
    (hDistance:∀i∈P,∀j∈P,
      ∀x∈Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ)) (2*r),
      ∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
        μ n l (time tin (Scales.tau q L n) σ) y≠0→
          ‖centroid (μ n i) (time tin (Scales.tau q L n) σ)-y‖≤4*‖x-y‖) :
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ σ
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let b:=fun i:P=>centroid (μ n i)
    let εP:=fun i:P=>ε i
    let bn:=centers tin τ d b
    let Fn:=velocity tin τ d F
    let M:=((Finset.univ\P).card:ℝ)*
      (2*(12*Γ/aPole)*Γ/ell^3+8*(64*Scales.h L^Scales.beta q)*Γ/ell^2+3*Γ^2/ell^4)+
      (131072/c)*Scales.h L^(2*Scales.beta q-1)
    SourceNormReindex.materialRaw (2*r) (fun i:P=>Γ*εP i) b F t<⊤ ∧
    SourceNormReindex.materialRaw (2*(r/d)) (εP∘e) (bn∘e) Fn σ<⊤ ∧
    SourceNormReindex.materialRaw (2*r) (fun i:P=>Γ*εP i) b F t≤ENNReal.ofReal M ∧
    SourceNormReindex.materialRaw (2*(r/d)) (εP∘e) (bn∘e) Fn σ≤ENNReal.ofReal (τ^2*M) ∧
    SourceExteriorNormIdentification.materialNorm (2*(r/d)) (εP∘e) (bn∘e) Fn σ=
      τ^2*SourceExteriorNormIdentification.materialNorm (2*r) (fun i:P=>Γ*εP i) b F t ∧
    SourceExteriorNormIdentification.materialNorm (2*(r/d)) (εP∘e) (bn∘e) Fn σ≤τ^2*M :=by
  dsimp only
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ σ
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let b:=fun i:P=>centroid (μ n i)
  let εP:=fun i:P=>ε i
  let bn:=centers tin τ d b
  let Fn:=velocity tin τ d F
  let M:=((Finset.univ\P).card:ℝ)*
      (2*(12*Γ/aPole)*Γ/ell^3+8*(64*Scales.h L^Scales.beta q)*Γ/ell^2+3*Γ^2/ell^4)+
      (131072/c)*Scales.h L^(2*Scales.beta q-1)
  have hd:0<d:=Scales.d_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hRad:d*(2*(r/d))=2*r:=by field_simp [hd.ne']
  have hQual:=CanonicalPairExteriorRegularityC1.source_data hT hL hδ hδmax
    (by linarith only [hr]:0<3*r) hmargin hnN hrmax ε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
  have hTube (j:P) (x:Plane) (hx:x∈Metric.closedBall (b j t) (2*r)):
      (t,x)∈CanonicalPairCompanionMaterialC1.domain T (3*r) (μ n) P:=by
    exact mem_iUnion.mpr ⟨j,hTime,Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr]))⟩
  have hClock:=SourceNormalizationNormsC1.material_norm (τ:=τ) hd hΓ rfl
    (mul_pos (by norm_num:(0:ℝ)<2) (div_pos hr hd)) tin σ εP b F
    hQual.2.1 hQual.2.2.2.1 (fun j x hx=>hTube j x (by simpa only [hRad] using hx))
  dsimp only at hClock
  rw [hRad] at hClock
  have hPV (i:P):PrescribedExteriorTransport.sourcePointVelocity (fun j:P=>Γ*εP j) b F t i=
      FrozenComponentVelocity.physical q L N n ε (fun k l=>μ k l t)
        (fun l=>centroid (μ n l) t) P i:=by
    have hCur1 (k:ℕ) (hk:k≤N) (l:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr k hk l) (h1 k hk l) t (Ioo_subset_Icc_self hTime)).1
    have hCurTop (k:ℕ) (hk:k≤N) (l:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
      hflow (htr k hk l) (hTop k hk l) t (Ioo_subset_Icc_self hTime)).1
    have hh:=CanonicalPairSourcePointVelocity.pointVelocity_eq q L hnN ε μ
      (fun l=>centroid (μ n l)) P t i hCur1 hCurTop
    change (∑j∈Finset.univ.erase i,(Γ*εP j) • kernel (b i t-b j t))+
      (canonicalVelocity (Ω t) (b i t)-canonicalVelocity (fun y=>∑l∈P,(Γ*ε l)*μ n l t y) (b i t))=_
    rw [(TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t (Ioo_subset_Icc_self hTime) (b i t)).2.2.2.1]
    exact hh
  have hActual (i j:P) (x:Plane) (hx:x∈Metric.closedBall (b j t) (2*r)):
      ‖materialJacobian (Function.uncurry F)
        (PrescribedExteriorTransport.sourcePointVelocity (fun i:P=>Γ*εP i) b F t i) (t,x)‖≤M:=by
    rw [hPV i]
    exact (CanonicalPairExteriorMaterialC1.at_time hT hq hL hScale hδ hδmax hcGap hc1
      (by linarith only [hr]:0<3*r) hmargin ha hell hnN hrmax ε hε P hZ
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier
      hPoint hPatch hSameRemote hlocal hsep t hTime i i.property j j.property x
      (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx).trans_lt (by linarith only [hr])))
      (hPointQ i i.property) (hPatchQ i i.property) hSameComp
      (hgap j j.property x hx) (hDistance i i.property j j.property x hx)).2.2.2.2.2.2
  have hRaw:SourceNormReindex.materialRaw (2*r) (fun i:P=>Γ*εP i) b F t≤ENNReal.ofReal M:=by
    apply Finset.sup_le
    intro i _
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem (isOpen_iUnion (fun _:P=>Metric.isOpen_ball)).measurableSet] with x hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp hx
    exact hActual i j x (Metric.ball_subset_closedBall hj)
  have hM:0≤M:=by
    have hβ:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
    have hPow:0<Scales.h L^(2*Scales.beta q-1):=Real.rpow_pos_of_pos (Scales.h_pos L) _
    dsimp only [M]
    positivity
  have hPhys:SourceExteriorNormIdentification.materialNorm (2*r) (fun i:P=>Γ*εP i) b F t≤M:=
    ENNReal.toReal_le_of_le_ofReal hM hRaw
  have hNFinite:SourceNormReindex.materialRaw (2*(r/d)) εP bn Fn σ<⊤:=hClock.2.1
  have hRe:=SourceNormReindex.materialNorm_reindex e (2*(r/d)) εP bn Fn σ hNFinite
  have hEq:SourceExteriorNormIdentification.materialNorm (2*(r/d)) (εP∘e) (bn∘e) Fn σ=
      τ^2*SourceExteriorNormIdentification.materialNorm (2*r) (fun i:P=>Γ*εP i) b F t:=
    hRe.2.2.trans hClock.2.2.2.2.2
  have hBound:SourceExteriorNormIdentification.materialNorm (2*(r/d)) (εP∘e) (bn∘e) Fn σ≤τ^2*M:=
    hEq.trans_le (mul_le_mul_of_nonneg_left hPhys (sq_nonneg τ))
  have hNormRaw:SourceNormReindex.materialRaw (2*(r/d)) (εP∘e) (bn∘e) Fn σ≤ENNReal.ofReal (τ^2*M):=by
    rw [←ENNReal.ofReal_toReal hRe.1.ne]
    exact ENNReal.ofReal_le_ofReal hBound
  exact ⟨hClock.1,hRe.1,hRaw,hNormRaw,hEq,hBound⟩
end EulerLean.Patch.CanonicalPairNormalizedMaterialBoundsC1
