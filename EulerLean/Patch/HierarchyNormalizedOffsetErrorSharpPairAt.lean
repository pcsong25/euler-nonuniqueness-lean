import EulerLean.Patch.HierarchyNormalizedOffsetErrorSharpAt
import EulerLean.Patch.HierarchyVarianceFactorScaling

/-! Two ORIGINAL histories and the literal eight-variance factor.
Source printed23,(3.11);55,(5.24);75,(7.1). Both histories use one q/L/n
and physical clock, retaining each OWN horizon and cutoff. The single-history
packets are produced internally and retained in full. No variance cap,
relative PDE certificate, new stop, selector or threshold is assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedOffsetErrorSharpPairAt
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex.ConfigurationField Vortex.SourceOffsetProjection CorrectedEnergyStatic MaterialStreamHessian
open scoped ENNReal Topology

theorem bound_at {q L tin s : ℝ} (hq : 3≤q) (hL : Real.log 8≤L)
    (T δ r S : Fin 2 → ℝ) (N : Fin 2 → ℕ) (n : ℕ)
    (hT : ∀ h, 0<T h) (hδ : ∀ h, 0<δ h) (hδmax : ∀ h, δ h≤1/64)
    (hr : ∀ h, 0<r h) (hnN : ∀ h, n≤N h)
    (hMargin : ∀ h, 4*(Scales.d q L n*r h)<δ h*Scales.R L n)
    (hS : ∀ h, 0≤S h) (htin : 0≤tin)
    (hEnd : ∀ h, tin+Scales.tau q L n*S h≤T h) (hs : ∀ h, s∈Ioo (0 : ℝ) (S h))
    (Ω : Fin 2 → ℝ→Plane→ℝ) (Ω₀ : Fin 2 → Plane→ℝ)
    (X Y : Fin 2 → ℝ→Plane→Plane)
    (hflow : ∀ h, Flow.IsInvertibleRegularLagrangianFlowOn (T h)
      (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h))
    (hΩtr : ∀ h, Flow.ExactTransportOn (T h) (Ω h) (Ω₀ h) (X h))
    (hΩ1 : ∀ h, MemLp (Ω₀ h) 1 volume) (hΩTop : ∀ h, MemLp (Ω₀ h) ⊤ volume)
    (μ : Fin 2 → ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 2 → ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ h k, k≤N h → ∀ i, Flow.ExactTransportOn (T h) (μ h k i) (μ₀ h k i) (X h))
    (hInit : ∀ h, Ω₀ h =ᵐ[volume] HierarchyVelocitySplitting.density q L (N h) strength (μ₀ h))
    (h1 : ∀ h k, k≤N h → ∀ i, MemLp (μ₀ h k i) 1 volume)
    (hTop : ∀ h k, k≤N h → ∀ i, MemLp (μ₀ h k i) ⊤ volume)
    (hpos : ∀ h k, k≤N h → ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0≤μ₀ h k i x)
    (hmass : ∀ h k, k≤N h → ∀ i, (∫ x : Plane, μ₀ h k i x)=1)
    (hc : ∀ h i, HasCompactSupport (μ₀ h n i))
    (hμ : ∀ h i, AEStronglyMeasurable (Function.uncurry (μ h n i))
      (((volume : Measure ℝ).restrict (Icc 0 (T h))).prod (volume : Measure Plane)))
    (Z : Fin 2 → Plane)
    (hMacro : ∀ h k, k≤N h → ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k : Plane)) (δ h*Scales.R L k) →
        μ h k i (time tin (Scales.tau q L n) s) x=0)
    (hCore : ∀ h i, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (centers (μ h n) i (time tin (Scales.tau q L n) s))
        (Scales.d q L n*r h) → μ h n i (time tin (Scales.tau q L n) s) x=0) :
    let d:=Scales.d q L n
    let Γ:=Scales.Gamma q L n
    let τ:=Scales.tau q L n
    let p:=Scales.positionRatio q L n
    let t:=time tin τ s
    let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
    let un:=fun h=>velocity tin τ d (fun t=>canonicalVelocity (Ω h t))
    let Vp:=fun h=>ClusterVarianceDynamics.exteriorField (fun i=>Γ*strength i) (μ h n)
      (fun t=>canonicalVelocity (Ω h t))
    let Vn:=fun h=>velocity tin τ d (Vp h)
    let e:=fun h i=>deriv (centroid (ν h i)) s-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s i
    let ext:=fun h i=>CentroidDynamics.exteriorError (ν h i) (Vn h) s
    let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r h) (centers (ν h)) (Vn h) s
    let Nn:=fun h=>SourceExteriorNormIdentification.neighborhood (2*r h) (centers (ν h)) s
    let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    (∀ h : Fin 2,
      let μ:=μ h
      let ν:=ν h
      let un:=un h
      let Vn:=Vn h
      let e:=e h
      let ext:=ext h
      let Hn:=Hn h
      let Nn:=Nn h
      ((∀ y, ClusterVarianceDynamics.exteriorField strength ν un s y=Vn s y) ∧
      (∀ i,
        Integrable (fun x : Plane => (μ n) i (time tin τ s) x • x) volume ∧
        Integrable (fun y : Plane => ν i s y • y) volume ∧
        MemLp (ν i s) 1 volume ∧ MemLp (ν i s) ⊤ volume ∧
        (∀ᵐ y ∂(volume : Measure Plane), 0≤ν i s y) ∧ (∫ y : Plane, ν i s y)=1 ∧
        Integrable (fun y : Plane => ν i s y • un s y) volume ∧
        Integrable (fun y : Plane => ν i s y • Vn s y) volume ∧
        Integrable (fun y : Plane => ν i s y • (Vn s y-Vn s (centroid (ν i) s))) volume ∧
        HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
        e i=CentroidDynamics.internalError strength ν i s+ext i) ∧
      Loff e=Loff ext) ∧
      (∀ i,
        Integrable (fun x : Plane=>μ n i (time tin τ s) x*‖x-center (μ n i (time tin τ s))‖^2) volume ∧
        Integrable (fun y : Plane=>ν i s y*‖y-center (ν i s)‖^2) volume ∧
        variance (ν i s)=(d⁻¹)^2*variance (μ n i (time tin τ s)) ∧
        0≤variance (μ n i (time tin τ s)) ∧ 0≤variance (ν i s)) ∧
      (eLpNorm (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict Nn)<⊤ ∧
        MemLp (fun y=>spatialHessian (Function.uncurry Vn) (s,y)) ⊤
          ((volume : Measure Plane).restrict Nn) ∧
        0≤Hn ∧ Hn≤256*(Scales.h L)^3 ∧ Hn≤256*(Scales.positionRatio q L n)^3) ∧
      ‖Loff e‖≤128*(Scales.positionRatio q L n)^3*∑ i:Fin 4,variance (ν i s) ) ∧
    (∑ i:Fin 4,variance (ν 1 i s))+(∑ i:Fin 4,variance (ν 0 i s))=(Scales.eta q L n)^2*Vf ∧
    0≤Vf ∧ ‖p⁻¹ • Loff (e 1-e 0)‖≤128*p^2*(Scales.eta q L n)^2*Vf := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let p:=Scales.positionRatio q L n
  let t:=time tin τ s
  let ν:=fun h=>SourceNormalizationExteriorC1.components tin τ d (μ h n)
  let Vp:=fun h=>ClusterVarianceDynamics.exteriorField (fun i=>Scales.Gamma q L n*strength i)
    (μ h n) (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>velocity tin τ d (Vp h)
  let e:=fun h i=>deriv (centroid (ν h i)) s-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) s i
  let A:=fun h=>∑ i:Fin 4,variance (ν h i s)
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  have hp : 0<p:=Scales.positionRatio_pos q L n
  have hData (h : Fin 2) := HierarchyNormalizedOffsetErrorSharpAt.bound_at
    (hT h) hq hL (hδ h) (hδmax h) (hr h) (hnN h) (hMargin h) (hS h) htin (hEnd h)
    (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h) (μ h) (μ₀ h) (htr h) (hInit h)
    (h1 h) (hTop h) (hpos h) (hmass h) (hc h) (hμ h) s (hs h) (Z h) (hMacro h) (hCore h)
  have hFirst (h : Fin 2) (i : Fin 4) : Integrable (fun x : Plane=>μ h n i t x • x) volume:=
    ((hData h).1.2.1 i).1
  have hSquare (h : Fin 2) (i : Fin 4) :
      Integrable (fun x : Plane=>μ h n i t x*‖x-center (μ h n i t)‖^2) volume:=
    ((hData h).2.1 i).1
  have hScale:=HierarchyVarianceFactorScaling.variance_factor_dilation q L n
    (fun h i=>μ h n i t) hFirst hSquare
  have hAN : A 1+A 0=(Scales.eta q L n)^2*Vf:=by
    simpa only [A,ν,t,SourceNormalizationExteriorC1.components] using hScale.2
  have hVf : 0≤Vf:=by
    apply div_nonneg _ (sq_nonneg _)
    exact add_nonneg
      (Finset.sum_nonneg (fun i _=>((hData 0).2.1 i).2.2.2.1))
      (Finset.sum_nonneg (fun i _=>((hData 1).2.1 i).2.2.2.1))
  have hBound (h : Fin 2) : ‖Loff (e h)‖≤128*p^3*A h:=(hData h).2.2.2
  refine ⟨hData,hAN,hVf,?_⟩
  calc
    ‖p⁻¹ • Loff (e 1-e 0)‖=p⁻¹*‖Loff (e 1)-Loff (e 0)‖:=by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),map_sub]
    _≤p⁻¹*(128*p^3*A 1+128*p^3*A 0):=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (hBound 1) (hBound 0))) (inv_nonneg.mpr hp.le)
    _=128*p^2*(A 1+A 0):=by field_simp [hp.ne']
    _=128*p^2*(Scales.eta q L n)^2*Vf:=by rw [hAN];ring

end EulerLean.Patch.HierarchyNormalizedOffsetErrorSharpPairAt
