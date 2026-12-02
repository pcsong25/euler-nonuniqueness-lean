import EulerLean.Patch.CanonicalPairExteriorMaterialC1
import EulerLean.Patch.CanonicalPairCompanionConvexGradientC1
import EulerLean.Patch.HierarchyRemoteClockCapsC1

/-!
# Actual full-pair spatial A and H on an honest whole convex region

Source PDF25,31--32,41--42. The field remains DEFINED as actual canonical
TOTAL minus canonical ACTUAL signed pair density. Original transported
partition and genuine current K integrability precede its remote plus
complement identity. True ambient spatial derivatives on EVERY region
point and a genuine neighborhood gradient identity precede the Hessian.

Both raw receiving-union norms are measurable and finite BEFORE toReal.
Whole-region MVT bounds the literal cross-center quotient in pair A.
The entire region's macroball inclusion is honest geometry, not inferred
from individual receiving balls. No time derivative/integral, material
bound, centroid identification, phase or concentration claim is supplied.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairExteriorSpatialBoundsC1
open Set Filter MeasureTheory Euler MaterialStreamHessian
open scoped Topology ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

theorem at_time {T q L δ ell r:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hell:0<ell) (hr:0<r) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1) (P:Finset (Fin 4))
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
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z:Plane)
    (hcarrier:∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k l t y=0)
    (S:Set Plane) (hS:Convex ℝ S)
    (hMacro:S⊆Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hgap:∀x∈S,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→ell≤‖x-y‖)
    (b:Fin 2→ℝ→Plane) (hTube:∀j,Metric.closedBall (b j t) (2*r)⊆S) :
    let Γ:=Scales.Gamma q L n
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let A:=((Finset.univ\P).card:ℝ)*Γ/ell^2+64*Scales.h L^Scales.beta q
    let H:=((Finset.univ\P).card:ℝ)*(2*Γ)/ell^3+HierarchyRemoteClockCapsC1.hessianCap q L n
    let B:=SourceExteriorNormIdentification.neighborhood (2*r) b t
    let Araw:=eLpNorm (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict B)
    let Hraw:=eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict B)
    (∀z:Plane,
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l t y • kernel (z-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l t y) • kernel (z-y)) volume ∧
      F t z=HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l t) z+
        CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P t z) ∧
    (∀x∈S,ContDiffAt ℝ 2 (F t) x ∧ HasFDerivAt (F t) (fderiv ℝ (F t) x) x ∧
      HasFDerivAt (fderiv ℝ (F t)) (fderiv ℝ (fderiv ℝ (F t)) x) x ∧
      ‖fderiv ℝ (F t) x‖≤A ∧ ‖fderiv ℝ (fderiv ℝ (F t)) x‖≤H) ∧
    (∀x∈S,∀y∈S,‖F t x-F t y‖≤A*‖x-y‖) ∧
    MemLp (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict B) ∧
    MemLp (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict B) ∧
    Araw<⊤ ∧ Hraw<⊤ ∧ Araw≤ENNReal.ofReal A ∧ Hraw≤ENNReal.ofReal H ∧
    Araw.toReal≤A ∧ Hraw.toReal≤H ∧
    NeutralPairSourceNorms.spatialNorm r b F t≤A ∧ NeutralPairSourceNorms.hessianNorm r b F t≤H := by
  let Γ:=Scales.Gamma q L n
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let R:=HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l t)
  let C:=CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P t
  let A:=((Finset.univ\P).card:ℝ)*Γ/ell^2+64*Scales.h L^Scales.beta q
  let H:=((Finset.univ\P).card:ℝ)*(2*Γ)/ell^3+HierarchyRemoteClockCapsC1.hessianCap q L n
  let B:=SourceExteriorNormIdentification.neighborhood (2*r) b t
  let Araw:=eLpNorm (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict B)
  let Hraw:=eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict B)
  have hCur1 (k:ℕ) (hk:k≤N) (l:Fin 4):MemLp (μ k l t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (h1 k hk l) t ht).1
  have hCurTop (k:ℕ) (hk:k≤N) (l:Fin 4):MemLp (μ k l t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (hTop k hk l) t ht).1
  have hGlobal (z:Plane):
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l t y • kernel (z-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l t y) • kernel (z-y)) volume ∧
      F t z=R z+C z:=by
    have hh:=CanonicalPairExteriorMaterialC1.canonical_split q L hnN ε
      (fun k l=>μ k l t) P z hCur1 hCurTop
    have hID:canonicalVelocity (Ω t) z=canonicalVelocity
        (HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l t)) z:=
      (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
        μ μ₀ htr hInit h1 hTop t ht z).2.2.2.1
    refine ⟨hh.1,hh.2.1,?_⟩
    change canonicalVelocity (Ω t) z-_=_
    rw [hID]
    exact hh.2.2
  have hValue:F t=fun z=>R z+C z:=funext (fun z=>(hGlobal z).2.2)
  have hPoint (x:Plane) (hx:x∈S):ContDiffAt ℝ 2 (F t) x ∧
      HasFDerivAt (F t) (fderiv ℝ (F t) x) x ∧
      HasFDerivAt (fderiv ℝ (F t)) (fderiv ℝ (fderiv ℝ (F t)) x) x ∧
      ‖fderiv ℝ (F t) x‖≤A ∧ ‖fderiv ℝ (fderiv ℝ (F t)) x‖≤H:=by
    rcases HierarchyRemoteClockCapsC1.at_time hq hL hScale hδ hδmax hnN ε hε hflow hΩtr
      μ μ₀ htr hInit h1 hTop hpos hmass t ht Z x hcarrier (hMacro hx) with
      ⟨_,_,he,_,hR2,hRD,hRHD,hRA,hRH,_⟩
    rw [he] at hR2 hRD hRHD hRA hRH
    rcases CanonicalPairCompanionSpatialBoundsC1.at_time hflow (μ n) (μ₀ n) (htr n hnN)
      (h1 n hnN) (hTop n hnN) (hpos n hnN) (hmass n hnN) (Scales.Gamma_pos q L n).le hell
      ε hε P t ht x (hgap x hx) with ⟨_,hCSmooth,hCD,_,hCHD,hCA,hCH⟩
    have hC2:ContDiffAt ℝ 2 C x:=hCSmooth.of_le
      (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
    have hF2:ContDiffAt ℝ 2 (F t) x:=by rw [hValue];exact hR2.add hC2
    have hFirst:HasFDerivAt (F t) (fderiv ℝ R x+fderiv ℝ C x) x:=by
      rw [hValue]
      exact hRD.fun_add hCD.differentiableAt.hasFDerivAt
    have hGerm:fderiv ℝ (F t)=ᶠ[𝓝 x] (fun z=>fderiv ℝ R z+fderiv ℝ C z):=by
      have hR1:ContDiffAt ℝ 1 R x:=hR2.of_le (by norm_num)
      have hC1:ContDiffAt ℝ 1 C x:=hC2.of_le (by norm_num)
      filter_upwards [hR1.eventually (by norm_num),hC1.eventually (by norm_num)] with z hzR hzC
      rw [hValue]
      exact (hzR.differentiableAt (by norm_num)).hasFDerivAt.fun_add
        (hzC.differentiableAt (by norm_num)).hasFDerivAt |>.fderiv
    have hSecond:HasFDerivAt (fderiv ℝ (F t))
        (fderiv ℝ (fderiv ℝ R) x+fderiv ℝ (fderiv ℝ C) x) x:=
      (hRHD.fun_add hCHD.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hGerm
    refine ⟨hF2,hFirst.differentiableAt.hasFDerivAt,hSecond.differentiableAt.hasFDerivAt,?_,?_⟩
    · rw [hFirst.fderiv]
      exact (norm_add_le _ _).trans ((add_le_add hRA hCA).trans_eq (add_comm _ _))
    · rw [hSecond.fderiv]
      exact (norm_add_le _ _).trans ((add_le_add hRH hCH).trans_eq (add_comm _ _))
  have hGC:ContinuousOn (fderiv ℝ (F t)) S:=fun x hx=>
    ((hPoint x hx).1.continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hHC:ContinuousOn (fderiv ℝ (fderiv ℝ (F t))) S:=fun x hx=>
    (((hPoint x hx).1.fderiv_right (m:=1) (by norm_num)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hLip (x:Plane) (hx:x∈S) (y:Plane) (hy:y∈S):‖F t x-F t y‖≤A*‖x-y‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le (fun z hz=>(hPoint z hz).2.1.differentiableAt)
      (fun z hz=>(hPoint z hz).2.2.2.1) hy hx
  have hNonneg:0≤A ∧ 0≤H:=by
    have hΓPos:0<Scales.Gamma q L n:=Scales.Gamma_pos q L n
    have hPowPos:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
    have hRPowPos:0<Scales.R L n^(Scales.nu q-3):=Real.rpow_pos_of_pos (Scales.R_pos L n) _
    dsimp only [A,H,Γ,HierarchyRemoteClockCapsC1.hessianCap]
    constructor <;> positivity
  have hClosedG (j:Fin 2):ContinuousOn (fderiv ℝ (F t)) (Metric.closedBall (b j t) (2*r)):=hGC.mono (hTube j)
  have hClosedH (j:Fin 2):ContinuousOn (fderiv ℝ (fderiv ℝ (F t))) (Metric.closedBall (b j t) (2*r)):=hHC.mono (hTube j)
  have hFinite:Araw<⊤ ∧ Hraw<⊤:=by
    dsimp only [Araw,Hraw,B,SourceExteriorNormIdentification.neighborhood]
    constructor
    · rw [CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq (by positivity:0<2*r) hClosedG]
      exact ENNReal.coe_lt_top
    · rw [CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq (by positivity:0<2*r) hClosedH]
      exact ENNReal.coe_lt_top
  have hB:MeasurableSet B:=(isOpen_iUnion (fun _=>Metric.isOpen_ball)).measurableSet
  have hMemG:MemLp (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict B):=
    ⟨(ContinuousOn.iUnion_of_isOpen (fun j=>(hClosedG j).mono Metric.ball_subset_closedBall)
      (fun _=>Metric.isOpen_ball)).aestronglyMeasurable hB,hFinite.1⟩
  have hMemH:MemLp (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict B):=
    ⟨(ContinuousOn.iUnion_of_isOpen (fun j=>(hClosedH j).mono Metric.ball_subset_closedBall)
      (fun _=>Metric.isOpen_ball)).aestronglyMeasurable hB,hFinite.2⟩
  have hRaw:Araw≤ENNReal.ofReal A ∧ Hraw≤ENNReal.ofReal H:=by
    constructor
    · apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [ae_restrict_mem hB] with x hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact (hPoint x (hTube j (Metric.ball_subset_closedBall hj))).2.2.2.1
    · apply eLpNormEssSup_le_of_ae_bound
      filter_upwards [ae_restrict_mem hB] with x hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      exact (hPoint x (hTube j (Metric.ball_subset_closedBall hj))).2.2.2.2
  have hReal:Araw.toReal≤A ∧ Hraw.toReal≤H:=
    ⟨ENNReal.toReal_le_of_le_ofReal hNonneg.1 hRaw.1,ENNReal.toReal_le_of_le_ofReal hNonneg.2 hRaw.2⟩
  have hQuot:‖F t (b 0 t)-F t (b 1 t)‖/‖b 0 t-b 1 t‖≤A:=by
    by_cases he:b 0 t=b 1 t
    · simpa only [he,sub_self,norm_zero,div_zero] using hNonneg.1
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))).mpr
        (hLip _ (hTube 0 (Metric.mem_closedBall_self (by positivity)))
          _ (hTube 1 (Metric.mem_closedBall_self (by positivity))))
  exact ⟨hGlobal,hPoint,hLip,hMemG,hMemH,hFinite.1,hFinite.2,hRaw.1,hRaw.2,hReal.1,hReal.2,
    max_le hReal.1 hQuot,hReal.2⟩

end EulerLean.Patch.CanonicalPairExteriorSpatialBoundsC1
