import EulerLean.Patch.HierarchyOutgoingPairSpatialBoundsC1
import EulerLean.Patch.NeutralPairNormalizationNormsC1
import EulerLean.Patch.SourceOutgoingCompanionClock

/-!
# Actual outgoing normalized spatial coefficients

PDF23--25,41--42. Actual141 first derives original weighted moments,
WHOLE convex geometry and current finite spatial norms. Restricted planar
Lebesgue dilation and actual spatial jets then give BOTH normalized raw
norms finite BEFORE real conversion. Literal pair A includes its genuine
cross-center quotient, which scales by tau. The original unshifted
normalization and physical clock give exact32/D² and256/D³ companion
terms with the original remote remainders. No global original-time
outgoing separation, time jet, material cap or concentration is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairNormalizedSpatialBoundsC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField GeneralPairs
open SourceNormalizationJetsC1
open scoped Topology ENNReal

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

theorem at_time {T q L δ D r:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<r) (hrmax:r≤1/4) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1) (P:Finset (Fin 4))
    (hP:P={0,2}∨P={1,3}) (e:Fin 2→P)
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
    (tin σ:ℝ) (hTime:SourceNormalizationJetsC1.time tin (Scales.tau q L n) σ∈Icc (0:ℝ) T) (Z:Plane)
    (hcarrier:∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k l (SourceNormalizationJetsC1.time tin (Scales.tau q L n) σ) y=0)
    (hCore:∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportMoment.centroid (μ n l) (SourceNormalizationJetsC1.time tin (Scales.tau q L n) σ)) (Scales.d q L n*r)→μ n l (SourceNormalizationJetsC1.time tin (Scales.tau q L n) σ) y=0)
    (hMargin:2*Scales.d q L n≤δ*Scales.R L n) :
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ σ
    let BN:Configuration:=fun j=>d⁻¹ • TransportMoment.centroid (μ n j) t
    ∀(_hD:4≤D) (_hQ:D≤‖GeneralPairs.q BN‖)
      (_hFirst:‖d₁ BN‖≤2) (_hSecond:‖d₂ BN‖≤2),
    let b:Fin 2→ℝ→Plane:=fun j s=>TransportMoment.centroid (μ n (e j).val) s
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let bn:=centers tin τ d b
    let Fn:=velocity tin τ d F
    let Np:=SourceExteriorNormIdentification.neighborhood (2*(d*r)) b t
    let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) bn σ
    let Ap:=eLpNorm (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict Np)
    let Hp:=eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict Np)
    let An:=eLpNorm (fderiv ℝ (Fn σ)) ⊤ ((volume:Measure Plane).restrict Nn)
    let Hn:=eLpNorm (fderiv ℝ (fderiv ℝ (Fn σ))) ⊤ ((volume:Measure Plane).restrict Nn)
    Ap<⊤ ∧ Hp<⊤ ∧ An<⊤ ∧ Hn<⊤ ∧
    MemLp (fderiv ℝ (Fn σ)) ⊤ ((volume:Measure Plane).restrict Nn) ∧
    MemLp (fderiv ℝ (fderiv ℝ (Fn σ))) ⊤ ((volume:Measure Plane).restrict Nn) ∧
    NeutralPairSourceNorms.spatialNorm r bn Fn σ=τ*NeutralPairSourceNorms.spatialNorm (d*r) b F t ∧
    NeutralPairSourceNorms.hessianNorm r bn Fn σ=(τ*d)*NeutralPairSourceNorms.hessianNorm (d*r) b F t ∧
    NeutralPairSourceNorms.spatialNorm r bn Fn σ≤32*((D^2)⁻¹)+τ*(64*Scales.h L^Scales.beta q) ∧
    NeutralPairSourceNorms.hessianNorm r bn Fn σ≤256*((D^3)⁻¹)+
      τ*d*(256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))) := by
  dsimp only
  intro hD hQ hFirst hSecond
  let d:=Scales.d q L n
  let Γ:=Scales.Gamma q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ σ
  let b:Fin 2→ℝ→Plane:=fun j s=>TransportMoment.centroid (μ n (e j).val) s
  let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
  let bn:=centers tin τ d b
  let Fn:=velocity tin τ d F
  let Np:=SourceExteriorNormIdentification.neighborhood (2*(d*r)) b t
  let Nn:=SourceExteriorNormIdentification.neighborhood (2*r) bn σ
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have hD0:0<D:=lt_of_lt_of_le (by norm_num) hD
  have hData:=HierarchyOutgoingPairSpatialBoundsC1.at_time hq hL hScale hδ hδmax hr hrmax
    hnN ε hε P hP e hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    t hTime Z hcarrier hCore hMargin hD hQ hFirst hSecond
  obtain ⟨_,_,_,_,_,_,_,_,_,hAM,hHM,hAf,hHf,_,_,_,_,hAP,hHP⟩:=hData
  have hRad:d*(2*r)=2*(d*r):=by ring
  have hGeom:(fun y:Plane=>d • y) ⁻¹' Np=Nn:=by
    simpa only [Np,Nn,bn,t,SourceExteriorNormIdentification.neighborhood,centers,hRad] using
      RestrictedSpatialLpScaling.preimage_iUnion_balls hd (fun j=>b j t) (2*r)
  have hA:=RestrictedSpatialLpScaling.memLp_and_real_top_scaled hd τ Np hAM
  have hH:=RestrictedSpatialLpScaling.memLp_and_real_top_scaled hd (τ*d) Np hHM
  rw [hGeom,abs_of_pos hτ] at hA
  rw [hGeom,abs_of_pos (mul_pos hτ hd)] at hH
  have heA:fderiv ℝ (Fn σ)=(fun y:Plane=>τ • fderiv ℝ (F t) (d • y)):=by
    funext y
    exact spatialJacobian_velocity hd tin τ F (σ,y)
  have heH:fderiv ℝ (fderiv ℝ (Fn σ))=(fun y:Plane=>(τ*d) • fderiv ℝ (fderiv ℝ (F t)) (d • y)):=by
    funext y
    exact spatialHessian_velocity hd tin τ F (σ,y)
  have hAN:MemLp (fderiv ℝ (Fn σ)) ⊤ ((volume:Measure Plane).restrict Nn):=by rw [heA];exact hA.1
  have hHN:MemLp (fderiv ℝ (fderiv ℝ (Fn σ))) ⊤ ((volume:Measure Plane).restrict Nn):=by rw [heH];exact hH.1
  have hAEq:NeutralPairSourceNorms.spatialNorm r bn Fn σ=τ*NeutralPairSourceNorms.spatialNorm (d*r) b F t:=by
    change max (eLpNorm (fderiv ℝ (Fn σ)) ⊤ ((volume:Measure Plane).restrict Nn)).toReal
      (NeutralPairSourceNorms.crossRatio bn Fn σ)=
      τ*max (eLpNorm (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict Np)).toReal
        (NeutralPairSourceNorms.crossRatio b F t)
    rw [heA,hA.2,NeutralPairNormalizationNormsC1.crossRatio hd hτ.le]
    exact (mul_max_of_nonneg _ _ hτ.le).symm
  have hHEq:NeutralPairSourceNorms.hessianNorm r bn Fn σ=(τ*d)*NeutralPairSourceNorms.hessianNorm (d*r) b F t:=by
    change (eLpNorm (fderiv ℝ (fderiv ℝ (Fn σ))) ⊤ ((volume:Measure Plane).restrict Nn)).toReal=_
    rw [heH,hH.2]
    rfl
  have hClocks:=SourceOutgoingCompanionClock.spatial_clocks (τ:=τ) hd hΓ hD0 rfl
  refine ⟨hAf,hHf,hAN.2,hHN.2,hAN,hHN,hAEq,hHEq,?_,?_⟩
  · rw [hAEq]
    calc
      _≤τ*(2*Γ/(d*(D/4))^2+64*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left hAP hτ.le
      _=_:=by rw [mul_add,hClocks.1]
  · rw [hHEq]
    calc
      _≤τ*d*(4*Γ/(d*(D/4))^3+HierarchyRemoteClockCapsC1.hessianCap q L n):=
        mul_le_mul_of_nonneg_left hHP (mul_pos hτ hd).le
      _=_:=by rw [mul_add,hClocks.2.1];rfl

end EulerLean.Patch.HierarchyOutgoingPairNormalizedSpatialBoundsC1
