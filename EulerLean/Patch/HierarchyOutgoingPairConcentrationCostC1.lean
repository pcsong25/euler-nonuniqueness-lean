import EulerLean.Patch.CanonicalPairOutgoingMaterialBoundsC1
import EulerLean.Patch.HierarchyOutgoingPairNormalizedSpatialBoundsC1
import EulerLean.Patch.CanonicalPairNormalizedNormRegularityC1
import EulerLean.Patch.OutgoingPairCombinedConcentrationCost
import EulerLean.Scales.OutgoingCompanionClockBound

/-!
# Actual outgoing pair technical cost on the original stage

Source PDF23--25,31--32,41--42. SAME original canonical histories and
honest original qualitative/remote guards derive actual normalized
coefficient measurability. Actual outgoing annuli/cores occur ONLY on
the contained outgoing stage. Whole-region spatial and all-frozen-label
material producers establish the literal coefficients' caps internally.
The real companion clock is bounded uniformly before integrating the
FULL A+B+H+H²; no Hessian cross term or companion field is dropped.
This proves a genuine technical budget, not concentration or nonexit.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairConcentrationCostC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem cost_bound {T q L δ c rNorm s ellCenter ell₀ ap K S:ℝ} {n N:ℕ}
    (hT:0<T) (hT1:T≤1) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hcGap:0<c) (hc1:c≤1) (hr:0<rNorm) (hmargin:3*(Scales.d q L n*rNorm)+s<ellCenter)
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
    (tin:ℝ) (htin:0≤tin) (hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤T)
    (e:Fin 2≃P) (hP:P={0,2}∨P={1,3}) (hell₀:0<ell₀)
    (hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖)
    (hap:0<ap) (hapmax:ap≤1/2) (hSmall:rNorm≤min (1/4) (ap/8))
    (hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (hK:1≤K) (D:ℝ→ℝ) (hD:ContinuousOn D (Icc (0:ℝ) S))
    (hLower:∀σ∈Icc (0:ℝ) S,c*(K+σ)≤D σ)
    (hD4:∀σ∈Ioo (0:ℝ) S,4≤D σ)
    (hCore:∀σ∈Ioo (0:ℝ) S,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*rNorm)→μ n j (time tin (Scales.tau q L n) σ) y=0)
    (hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D σ≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖Vortex.GeneralPairs.d₂ BN‖ ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let b:=fun i:Fin 2=>centroid (μ n (e i))
    let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
    let bn:=centers tin τ d b
    let Fn:=velocity tin τ d F
    let w:=fun i:Fin 2=>ε (e i)
    let A:=NeutralPairSourceNorms.spatialNorm rNorm bn Fn
    let B:=SourceExteriorNormIdentification.materialNorm (2*rNorm) w bn Fn
    let H:=NeutralPairSourceNorms.hessianNorm rNorm bn Fn
    let C:=2*((67360+6144/ap+16384)/(c^6*K))+
      2*((64+131072/c+256+256^2)*Scales.h L^Scales.beta q)
    0≤C ∧
    Integrable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable B ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable (fun σ=>H σ^2) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable (NeutralPairVarianceConcentration.budget A B H) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∫σ in 0..S,NeutralPairVarianceConcentration.budget A B H σ)≤C :=by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun i:Fin 2=>centroid (μ n (e i))
  let F:=CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P
  let bn:=centers tin τ d b
  let Fn:=velocity tin τ d F
  let w:=fun i:Fin 2=>ε (e i)
  let A:=NeutralPairSourceNorms.spatialNorm rNorm bn Fn
  let B:=SourceExteriorNormIdentification.materialNorm (2*rNorm) w bn Fn
  let H:=NeutralPairSourceNorms.hessianNorm rNorm bn Fn
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hL0:0≤L:=(Real.log_nonneg (by norm_num:(1:ℝ)≤8)).trans hL
  have hTime (σ:ℝ) (hs:σ∈Ioo (0:ℝ) S):time tin τ σ∈Ioo (0:ℝ) T:=by
    exact ⟨lt_of_le_of_lt htin (lt_add_of_pos_right tin (mul_pos hτ hs.1)),
      (add_lt_add_of_le_of_lt (le_refl tin) (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd⟩
  have hClock:τ*S≤1:=by linarith only [hEnd,htin,hT1]
  have hRadius:(d*rNorm)/d=rNorm:=by field_simp [hd.ne']
  have hReg:=CanonicalPairNormalizedNormRegularityC1.source_data hT hL hδ.le hδmax
    (mul_pos hd hr) hmargin hnN hrmax ε P hZ hflow hΩtr hΩ1 hΩTop
    μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep e hell₀ hPair
    tin S htin hS hEnd
  dsimp only at hReg
  rw [hRadius] at hReg
  obtain ⟨_,_,_,hAM,hBM,hHM,_,_,_,hNonneg,_,_⟩:=hReg
  have hCapsO:∀ᵐσ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      A σ≤32*((D σ)^2)⁻¹+τ*(64*Scales.h L^Scales.beta q) ∧
      B σ≤(6144/ap*((D σ)^3)⁻¹+16384*(1:ℝ)*((D σ)^2)⁻¹+1536*((D σ)^4)⁻¹)+
        τ^2*((131072/c)*Scales.h L^(2*Scales.beta q-1)) ∧
      H σ≤256*((D σ)^3)⁻¹+τ*d*(256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hs
    have hOut:=hOutgoing σ hs
    have hAH:=HierarchyOutgoingPairNormalizedSpatialBoundsC1.at_time hq hL hScale hδ hδmax hr
      (le_min_iff.mp hSmall).1 hnN ε hε P hP e hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit
      h1 hTop hpos hmass tin σ (Ioo_subset_Icc_self (hTime σ hs)) (Z (time tin τ σ))
      (hcarrier _ (Ioo_subset_Icc_self (hTime σ hs))) (hCore σ hs) hMargin (hD4 σ hs)
      hOut.1 hOut.2.2.1 hOut.2.2.2.2
    have hB:=CanonicalPairOutgoingMaterialBoundsC1.at_time hT hq hL hScale hδ.le hδmax hcGap hc1
      hr hmargin hnN hrmax ε hε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
      hCS hμ hcarrier hPoint hPatch hSameRemote hlocal hsep tin σ (hTime σ hs) e hP hap hapmax
      (hD4 σ hs) hSmall (hCore σ hs) hOut
    have hBcap:=hB.2.2.2.2.2
    have hClockBound:τ*Scales.h L^Scales.beta q≤1:=
      (Scales.OutgoingCompanionClockBound.bound hq hL0 n).2
    have hMid:16384*(τ*Scales.h L^Scales.beta q)*((D σ)^2)⁻¹≤16384*1*((D σ)^2)⁻¹:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hClockBound (by norm_num)) (inv_nonneg.mpr (sq_nonneg _))
    refine ⟨hAH.2.2.2.2.2.2.2.2.1,?_,hAH.2.2.2.2.2.2.2.2.2⟩
    exact hBcap.trans (add_le_add (add_le_add (add_le_add le_rfl hMid) le_rfl) le_rfl)
  have hCaps:∀ᵐσ∂((volume:Measure ℝ).restrict (Icc 0 S)),
      A σ≤32*((D σ)^2)⁻¹+τ*(64*Scales.h L^Scales.beta q) ∧
      B σ≤(6144/ap*((D σ)^3)⁻¹+16384*(1:ℝ)*((D σ)^2)⁻¹+1536*((D σ)^4)⁻¹)+
        τ^2*((131072/c)*Scales.h L^(2*Scales.beta q-1)) ∧
      H σ≤256*((D σ)^3)⁻¹+τ*d*(256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))):=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hCapsO
  simpa only [mul_one] using OutgoingPairCombinedConcentrationCost.bound hq hL0 n hK hS hcGap hc1 hap (by norm_num)
    (by norm_num) (div_nonneg (by norm_num) hcGap.le) (by norm_num) hClock D hD hLower
    hAM hBM hHM (Eventually.of_forall hNonneg) hCaps

end EulerLean.Patch.HierarchyOutgoingPairConcentrationCostC1
