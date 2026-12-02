import EulerLean.Patch.CanonicalPairCompanionMaterialBoundC1

/-! The literal companion material powers on the ORIGINAL physical frame. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceSharpCompanionMaterial
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem at_time {T q L δ r s ellCenter aPole ell ap sep:ℝ}
    (hT:0<T) (hq:3≤q) (hL:Real.log 8≤L)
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
    (hc:∀j,HasCompactSupport (μ₀ n j))
    (hμ:∀j,AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (P:Finset (Fin 4)) (i:Fin 4) (_hi:i∈P)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,
      ∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ellCenter≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (p:ℝ×Plane) (hp:p∈CanonicalPairCompanionMaterialC1.domain T r (μ n) P) (Z:Plane)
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
    (hap:0<ap) (hsepPos:0<sep)
    (hPole:aPole=ap*Scales.d q L n/2) (hGap:ell=sep/4)
    (hCard:(Finset.univ\P).card=2) :
    (let Γ:=Scales.Gamma q L n
    let ν:=fun k j=>μ k j p.1
    let b:=fun j=>centroid (μ n j) p.1
    let v:=FrozenComponentVelocity.physical q L N n ε ν b P i
    ContDiffOn ℝ 1 (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P)
      (CanonicalPairCompanionMaterialC1.domain T r (μ n) P) ∧
      (∀l∈Finset.univ\P,Integrable (ExteriorMaterialRate.materialDensity
        (fun y=>(Γ*ε l)*μ n l p.1 y) p.2 v (canonicalVelocity (Ω p.1))) volume) ∧
      fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P) p (1,v)=
        CanonicalPairCompanionMaterialC1.materialRate Γ ε (μ n) Ω P p v ∧
      ‖fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P) p (1,v)‖≤
        ((Finset.univ\P).card:ℝ)*
          (2*(12*Γ/aPole)*Γ/ell^3+8*(64*Scales.h L^Scales.beta q)*Γ/ell^2+3*Γ^2/ell^4)) ∧
    let Γ:=Scales.Gamma q L n
    let b:=fun j=>centroid (μ n j) p.1
    let v:=FrozenComponentVelocity.physical q L N n ε (fun k j=>μ k j p.1) b P i
    ‖fderiv ℝ (CanonicalPairCompanionMaterialC1.gradient Γ ε (μ n) P) p (1,v)‖≤
      1536*Γ^2/sep^4+(6144/ap)*Γ*(Γ/Scales.d q L n)/sep^3+16384*Scales.h L^Scales.beta q*Γ/sep^2 := by
  have hOld:=CanonicalPairCompanionMaterialBoundC1.at_time hT hq hL hScale hδ hδmax
    hmargin ha hell hnN ε hε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    P i _hi hlocal hsep p hp Z hcarrier hbi hpoint hpatch hsame hgap hDistance
  refine ⟨hOld,hOld.2.2.2.trans_eq ?_⟩
  rw [hCard,hPole,hGap]
  norm_num only [Nat.cast_ofNat]
  field_simp [hap.ne',hsepPos.ne',(Scales.d_pos q L n).ne']
  ring

end EulerLean.Patch.SourceSharpCompanionMaterial
