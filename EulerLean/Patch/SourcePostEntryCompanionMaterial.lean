import EulerLean.Patch.SourcePostEntryCompanionC1
import EulerLean.Patch.CanonicalPairCompanionMaterialBoundC1

/-! Genuine post-entry material rows; no pre-entry pair clearance is required. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePostEntryCompanionMaterial
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem at_time {T tin duration q L δ r s ellCenter aPole ell ap sep:ℝ}
    (htin:0≤tin) (hDuration:0≤duration) (hEnd:tin+duration≤T) (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hmargin:r+s<ellCenter) (ha:0<aPole) (hell:0<ell)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit:Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (hμ:∀j,AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (P:Finset (Fin 4)) (i:Fin 4) (_hi:i∈P)
    (hlocal:∀t∈Icc tin (tin+duration),∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc tin (tin+duration),∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (p:ℝ×Plane) (hp:p∈SourcePostEntryCompanionC1.domain tin duration r (μ n) P) (Z:Plane)
    (hcarrier:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j p.1 y=0)
    (hbi:centroid (μ n i) p.1∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,aPole≤‖centroid (μ n i) p.1-centroid (μ n j) p.1‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n j p.1 y≠0→
      aPole≤‖centroid (μ n i) p.1-y‖)
    (hsame:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l p.1 y≠0→
      ∀j∈Finset.univ.erase l,∀ᵐz∂(volume:Measure Plane),μ n j p.1 z≠0→aPole≤‖y-z‖)
    (hgap:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l p.1 y≠0→ell≤‖p.2-y‖)
    (hDistance:∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l p.1 y≠0→
      ‖centroid (μ n i) p.1-y‖≤4*‖p.2-y‖)
    (hap:0<ap) (hsepPos:0<sep) (hPole:aPole=ap*Scales.d q L n/2) (hGap:ell=sep/4)
    (hCard:(Finset.univ\P).card=2) :
    let Γ:=Scales.Gamma q L n
    let ν:=fun k j=>μ k j p.1
    let b:=fun j=>centroid (μ n j) p.1
    let v:=FrozenComponentVelocity.physical q L N n ε ν b P i
    ContDiffOn ℝ 1 (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P)
      (SourcePostEntryCompanionC1.domain tin duration r (μ n) P) ∧
      (∀l∈Finset.univ\P,Integrable (ExteriorMaterialRate.materialDensity
        (fun y=>(Γ*ε l)*μ n l p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
      fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P) p (1,v)=
        CanonicalPairCompanionMaterialC1.materialRate Γ ε (μ n) Ω P p v ∧
      ‖fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P) p (1,v)‖≤
        1536*Γ^2/sep^4+(6144/ap)*Γ*(Γ/Scales.d q L n)/sep^3+16384*Scales.h L^Scales.beta q*Γ/sep^2 := by
  let Γ:=Scales.Gamma q L n
  let ν:=fun k j=>μ k j p.1
  let b:=fun j=>centroid (μ n j) p.1
  let v:=FrozenComponentVelocity.physical q L N n ε ν b P i
  let J:Finset (Fin 4):=Finset.univ\P
  let C:=2*(12*Γ/aPole)*Γ/ell^3+8*(64*Scales.h L^Scales.beta q)*Γ/ell^2+3*Γ^2/ell^4
  have ht:p.1∈Icc (0:ℝ) T:=⟨htin.trans hp.1.1.le,hp.1.2.le.trans hEnd⟩
  have hCur1 (k:ℕ) (hk:k≤N) (l:Fin 4):MemLp (ν k l) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (h1 k hk l) p.1 ht).1
  have hCurTop (k:ℕ) (hk:k≤N) (l:Fin 4):MemLp (ν k l) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (hTop k hk l) p.1 ht).1
  have hProb (k:ℕ) (hk:k≤N) (l:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at p.1 ht)
      (htr k hk l p.1 ht) (memLp_one_iff_integrable.mp (h1 k hk l)) (hpos k hk l)
  have hMass (k:ℕ) (hk:k≤N) (l:Fin 4):(∫y:Plane,ν k l y)=1:=
    (hProb k hk l).2.2.trans (hmass k hk l)
  have hU:canonicalVelocity (Ω p.1)=canonicalVelocity (HierarchyVelocitySplitting.density q L N ε ν):=by
    funext y
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop p.1 ht y).2.2.2.1
  have hSingle (l:Fin 4) (hl:l∈J):
      Integrable (ExteriorMaterialRate.materialDensity (fun y=>(Γ*ε l)*ν n l y)
        p.2 v (canonicalVelocity (Ω p.1))) volume ∧
      ‖∫y,ExteriorMaterialRate.materialDensity (fun z=>(Γ*ε l)*ν n l z)
        p.2 v (canonicalVelocity (Ω p.1)) y‖≤C:=by
    have hRel:=SameIndexFrozenRelativeNonselfSpeed.active_relative_bound hq hL hScale hδ hδmax ha hnN
      ε hε ν b P i l Z hCur1 (fun k hk l=>(hProb k hk l).2.1) hMass
      hcarrier hbi hpoint hpatch (hsame l hl)
    have hsgap:∀ᵐy∂(volume:Measure Plane),(Γ*ε l)*ν n l y≠0→ell≤‖p.2-y‖:=
      (hgap l hl).mono (fun y hy hn=>hy (right_ne_zero_of_mul hn))
    have hsrel:∀ᵐy∂(volume:Measure Plane),(Γ*ε l)*ν n l y≠0→
        ‖v-HierarchyVelocitySplitting.nonself q L N n l ε ν y‖≤
          12*Γ/aPole+64*Scales.h L^Scales.beta q*‖b i-y‖:=
      hRel.2.mono (fun y hy hn=>hy (right_ne_zero_of_mul hn))
    have hsdist:∀ᵐy∂(volume:Measure Plane),(Γ*ε l)*ν n l y≠0→‖b i-y‖≤4*‖p.2-y‖:=
      (hDistance l hl).mono (fun y hy hn=>hy (right_ne_zero_of_mul hn))
    have hField:∀ᵐy∂(volume:Measure Plane),(Γ*ε l)*ν n l y≠0→
        canonicalVelocity (Ω p.1) y=canonicalVelocity (fun z=>(Γ*ε l)*ν n l z) y+
          HierarchyVelocitySplitting.nonself q L N n l ε ν y:=by
      rw [hU]
      exact Filter.Eventually.of_forall (fun y _=>
        (CanonicalHierarchyComponent.canonical_total_eq_component q L hnN l ε ν hCur1 hCurTop y).2)
    have hBound:=ObserverWeightedMaterialRate.bound
      ((hCur1 n hnN l).const_mul (Γ*ε l)) ((hCurTop n hnN l).const_mul (Γ*ε l))
      (CanonicalHierarchyComponent.nonself_aestronglyMeasurable q L hnN l ε ν
        (fun k hk l=>(hCur1 k hk l).aestronglyMeasurable)) hell
      (div_nonneg (mul_nonneg (by norm_num) (Scales.Gamma_pos q L n).le) ha.le)
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hsgap hsrel hsdist hField
    have hTV:(∫y:Plane,‖(Γ*ε l)*ν n l y‖)=Γ:=(SignedProbabilityMaterial.norm_mass (memLp_one_iff_integrable.mp (hCur1 n hnN l))
      (hProb n hnN l).2.1 (hMass n hnN l) (Scales.Gamma_pos q L n).le (hε l)).2
    exact ⟨hBound.2.2.1,by simpa only [hTV,C] using hBound.2.2.2.2⟩
  have hQual:=SourcePostEntryCompanionC1.properties htin hDuration hEnd hmargin
    hflow hΩtr hΩ1 hΩTop Γ ε P (μ n) (μ₀ n) (htr n hnN) (h1 n hnN) (hTop n hnN) hμ hlocal hsep
  have hJet:=(hQual.2.2 p hp v).2
  refine ⟨hQual.2.1,fun l hl=>(hSingle l hl).1,hJet,?_⟩
  rw [hJet]
  have hBound : ‖∑l∈J,∫y,ExteriorMaterialRate.materialDensity (fun z=>(Γ*ε l)*ν n l z)
      p.2 v (canonicalVelocity (Ω p.1)) y‖≤(J.card:ℝ)*C:=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l hl=>(hSingle l hl).2)).trans_eq
      (by simp only [Finset.sum_const,nsmul_eq_mul]))
  exact hBound.trans_eq (by
    dsimp only [J,C,Γ]
    rw [hCard,hPole,hGap]
    norm_num only [Nat.cast_ofNat]
    field_simp [hap.ne',hsepPos.ne',(Scales.d_pos q L n).ne']
    ring)

end EulerLean.Patch.SourcePostEntryCompanionMaterial
