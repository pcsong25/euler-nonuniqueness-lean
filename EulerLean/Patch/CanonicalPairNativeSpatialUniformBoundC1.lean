import EulerLean.Patch.HierarchyOutgoingPairSpatialUniformBoundC1
import EulerLean.Patch.CanonicalPairNormalizedExteriorC1
import EulerLean.Patch.SourceNormalizedCentroidC1

/-!
# Closed uniform spatial cap for the actual native pair

Source PDF23--25. The SAME actual original transports derive BOTH
weighted first integrals and true native centroid scaling before exact
whole-slice field/gradient congruence. Actual109 is called once, so its
literal full quotient-containing A cap66 holds for native probabilities.
Only interior outgoing geometry is used, with genuine closed continuity;
no endpoint outgoing/material jet, current certificate or time infinity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairNativeSpatialUniformBoundC1
open Set MeasureTheory Euler TransportMoment MaterialStreamHessian SourceNormalizationJetsC1
open scoped ENNReal

private theorem spatial_congr {r t:ℝ} {b c:Fin 2→ℝ→Plane} {V W:ℝ→Plane→Plane}
    (hb:∀i,b i t=c i t) (hV:V t=W t):
    NeutralPairSourceNorms.spatialNorm r b V t=NeutralPairSourceNorms.spatialNorm r c W t:=by
  dsimp only [NeutralPairSourceNorms.spatialNorm,SourceExteriorNormIdentification.spatialNorm,
    NeutralPairSourceNorms.crossRatio,SourceExteriorNormIdentification.neighborhood,
    spatialJacobian,Function.uncurry]
  simp only [hV,hb]

theorem closed_bound {T q L δ rNorm s ellCenter ell₀ S:ℝ} {n N:ℕ}
    (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<rNorm) (hmargin:3*(Scales.d q L n*rNorm)+s<ellCenter)
    (hnN:n≤N) (hrmax:3*(Scales.d q L n*rNorm)≤δ*Scales.R L n)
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
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (tin:ℝ) (htin:0≤tin) (hS:0<S) (hEnd:tin+Scales.tau q L n*S≤T)
    (e:Fin 2≃P) (hSigns:∀i,ε (e i)=NeutralPairCentroidDynamics.strengths i) (hell₀:0<ell₀)
    (hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖)
    (hP:P={0,2}∨P={1,3}) (hrSmall:rNorm≤1/4)
    (hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (D:ℝ→ℝ)
    (hD4:∀σ∈Ioo (0:ℝ) S,4≤D σ)
    (hCore:∀σ∈Ioo (0:ℝ) S,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*rNorm)→μ n j (time tin (Scales.tau q L n) σ) y=0)
    (hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D σ≤‖Vortex.GeneralPairs.q BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
    let b:=ClusterCorrectedTransport.centers ν
    let A:=NeutralPairSourceNorms.spatialNorm rNorm b Vn
    ContinuousOn A (Icc (0:ℝ) S) ∧ ∀σ∈Icc (0:ℝ) S,A σ≤66 :=by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
  let b:=ClusterCorrectedTransport.centers ν
  let A:=NeutralPairSourceNorms.spatialNorm rNorm b Vn
  let bp:=fun i:Fin 2=>centroid (μ n (e i))
  let bn:=centers tin τ d bp
  let Fn:=velocity tin τ d (CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):time tin τ σ∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hMom (i:Fin 2):=SourceNormalizedCentroidC1.source_data hT hd hτ hS.le htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN (e i)) (h1 n hnN (e i)) (hTop n hnN (e i))
    (hCS n hnN (e i)) (hμ n hnN (e i))
  have hCenter (σ:ℝ) (hs:σ∈Icc (0:ℝ) S) (i:Fin 2):b i σ=bn i σ:=
    ((hMom i).2.2.1 σ hs).2.2
  have hField (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):Vn σ=Fn σ:=by
    funext y
    exact (CanonicalPairNormalizedExteriorC1.transported_exterior (τ:=τ) hd
      (Scales.Gamma_pos q L n) rfl tin ε P e hSigns hflow (μ n) (μ₀ n)
      (fun l _=>htr n hnN l) (fun l _=>h1 n hnN l) (fun l _=>hTop n hnN l)
      σ (hTime σ hs) y).2.2
  have hEq (σ:ℝ) (hs:σ∈Icc (0:ℝ) S):A σ=NeutralPairSourceNorms.spatialNorm rNorm bn Fn σ:=
    spatial_congr (hCenter σ hs) (hField σ hs)
  have hBound:=HierarchyOutgoingPairSpatialUniformBoundC1.closed_bound hT hq hL hScale
    hδ hδmax hr hmargin hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit
    h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep tin htin hS hEnd e hell₀ hPair
    hP hrSmall hMargin D hD4 hCore hOutgoing
  exact ⟨hBound.1.congr (fun σ hs=>hEq σ hs),fun σ hs=>(hEq σ hs).trans_le (hBound.2 σ hs)⟩

end EulerLean.Patch.CanonicalPairNativeSpatialUniformBoundC1
