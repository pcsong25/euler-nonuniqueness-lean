import EulerLean.Patch.HierarchyOutgoingPairNormalizedSpatialBoundsC1
import EulerLean.Patch.CanonicalPairNormalizedNormRegularityC1
import EulerLean.Scales.OutgoingCompanionClockBound
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Actual outgoing spatial coefficient bound at both stage endpoints

Source PDF23--25,31--32,41--42. Actual closed spatial-norm continuity
comes from the SAME original canonical transported data. Only interior
outgoing geometry produces the numerical cap. Positive stage duration
and density of Ioo extend that cap to both endpoints; endpoint outgoing
geometry or endpoint material jets are not assumed. Literal A retains
the cross-center quotient. The constant66 is independent of variance,
cutoff, stage and the ONE large scale. No concentration is concluded.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairSpatialUniformBoundC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open scoped ENNReal Topology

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
    (e:Fin 2≃P) (hell₀:0<ell₀)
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
    let b:=fun i:Fin 2=>centroid (μ n (e i))
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
    let A:=NeutralPairSourceNorms.spatialNorm rNorm (centers tin τ d b) (velocity tin τ d F)
    ContinuousOn A (Icc (0:ℝ) S) ∧ ∀σ∈Icc (0:ℝ) S,A σ≤66 :=by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun i:Fin 2=>centroid (μ n (e i))
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
  let A:=NeutralPairSourceNorms.spatialNorm rNorm (centers tin τ d b) (velocity tin τ d F)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hRadius:(d*rNorm)/d=rNorm:=by field_simp [hd.ne']
  have hReg:=CanonicalPairNormalizedNormRegularityC1.source_data hT hL hδ.le hδmax
    (mul_pos hd hr) hmargin hnN hrmax ε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep e hell₀ hPair
    tin S htin hS.le hEnd
  dsimp only at hReg
  rw [hRadius] at hReg
  have hAC:ContinuousOn A (Icc (0:ℝ) S):=hReg.1
  have hClock:τ*Scales.h L^Scales.beta q≤1:=
    (Scales.OutgoingCompanionClockBound.bound hq
      ((Real.log_nonneg (by norm_num:(1:ℝ)≤8)).trans hL) n).2
  have hInterior (σ:ℝ) (hs:σ∈Ioo (0:ℝ) S):A σ≤66:=by
    have hTime:time tin τ σ∈Icc (0:ℝ) T:=
      ⟨add_nonneg htin (mul_nonneg hτ.le hs.1.le),
        (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2.le hτ.le)).trans hEnd⟩
    have hOut:=hOutgoing σ hs
    have hAH:=HierarchyOutgoingPairNormalizedSpatialBoundsC1.at_time hq hL hScale hδ hδmax hr
      hrSmall hnN ε hε P hP e hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
      tin σ hTime (Z (time tin τ σ)) (hcarrier _ hTime) (hCore σ hs) hMargin
      (hD4 σ hs) hOut.1 hOut.2.1 hOut.2.2
    have hCap:A σ≤32*((D σ)^2)⁻¹+τ*(64*Scales.h L^Scales.beta q):=hAH.2.2.2.2.2.2.2.2.1
    have hDpos:0<(D σ)^2:=by nlinarith [hD4 σ hs]
    have hRec:((D σ)^2)⁻¹≤(1/16:ℝ):=by
      apply (inv_le_iff_one_le_mul₀ hDpos).2
      nlinarith [hD4 σ hs]
    nlinarith only [hCap,hRec,hClock]
  refine ⟨hAC,fun σ hs=>?_⟩
  exact le_on_closure hInterior
    (by simpa only [closure_Ioo hS.ne] using hAC) continuousOn_const
    (by simpa only [closure_Ioo hS.ne] using hs)

end EulerLean.Patch.HierarchyOutgoingPairSpatialUniformBoundC1
