import EulerLean.Patch.CanonicalOutgoingPairNormInequalitiesC1
import EulerLean.Vortex.SourceOutgoingPairScalarBounds
import EulerLean.Foundation.OutgoingCoupledGrowth

/-!
# Actual outgoing pair growth UNDER PROVISIONAL BUDGETS

Source PDF41--42, the outgoing bootstrap estimate behind (5.7).
ONE constant depends only on fixed K/ap/c/V before every original
flow, reference, clock, error allowance and forcing query. Original
canonical transport gives actual norm AC and AE rows internally.
Genuine query moment integrability/nonnegativity and actual remote
cap nonnegativity precede scalar coarsening and coupled growth.

Variance/remote/separation budgets and initial matching are honest
explicit PROVISIONAL bootstrap guards here. This theorem does not
derive them, close stopped geometry or claim unconditional Lemma5.3.
The allowance E is not a change to the raw density scale or clock.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalOutgoingPairGrowthUnderBudgetsC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem exists_constant (K ap c V:ℝ) (hK:16≤K) (hap:0<ap) (hapmax:ap≤1/2)
    (hcGap:0<c) (hV:0≤V):
    ∃Cstar:ℝ,1≤Cstar ∧
    ∀{T d Γ τ S tin:ℝ} (_hT:0<T) (_hd:0<d) (_hΓ:0<Γ)
    (_hτ:τ=d^2/Γ) (_hS:0≤S) (_htin:0≤tin) (_hEnd:tin+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (_htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1:∀i,MemLp (μ₀ i) 1 volume) (_hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (_hc:∀i,HasCompactSupport (μ₀ i))
    (_hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (_hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {a:ℝ} (_ha:a<0) (u:ℝ→VortexState)
    (_hu:∀t∈Ioi a,u t∈Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t)
    (_hA₀:Intrinsic.A (u 0).1 (u 0).2=1) (_hV₀:ActualSaddle.V (u 0).1 (u 0).2=0)
    (_hU₀:0<ActualSaddle.U (u 0).1 (u 0).2) (_hC₀:0<Intrinsic.C (u 0).1 (u 0).2)
    (_hR₀:Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (_hDir:OutgoingAsymptotics.outDirection u=1) (qrot:Circle)
    (r D A H:ℝ→ℝ)
    (_hSizes:∀s∈Ioo (0:ℝ) S,0<r s ∧ r s≤ap/8 ∧ 4≤D s ∧ D s≤(K+s)/2)
    (_hPair:∀s∈Ioo (0:ℝ) S,
      let ν:=SourceNormalizationExteriorC1.components tin τ d μ
      let y:=fun v i=>TransportMoment.centroid (ν i) v
      (ap≤‖GeneralPairs.d₁ (y s)‖ ∧ ‖GeneralPairs.d₁ (y s)‖≤2) ∧
      (ap≤‖GeneralPairs.d₂ (y s)‖ ∧ ‖GeneralPairs.d₂ (y s)‖≤2) ∧ D s≤‖GeneralPairs.q (y s)‖)
    (_hCarrier:∀s∈Ioo (0:ℝ) S,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (TransportMoment.centroid (μ i) (time tin τ s)) (d*r s)→μ i (time tin τ s) x=0)
    (W:ℝ→Set Plane) (_hW:∀s∈Ioo (0:ℝ) S,Convex ℝ (W s))
    (_hObs:∀s∈Ioo (0:ℝ) S,∀i:Fin 4,
      Metric.closedBall (TransportMoment.centroid (μ i) (time tin τ s)) (2*(d*r s))⊆W s)
    (_hRefMem:∀s∈Ioo (0:ℝ) S,
      CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin (time tin τ s)∈W s)
    (_hSmooth:∀s∈Ioo (0:ℝ) S,∀x∈W s,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x)
    (_hA:∀s∈Ioo (0:ℝ) S,∀x∈W s,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s)) x‖≤A s)
    (_hH:∀s∈Ioo (0:ℝ) S,∀x∈W s,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t)) (time tin τ s))) x‖≤H s),
    ∀(E M:ℝ),0≤E→E≤1→0≤M→M*S≤1→
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let z:=SourceArcCenteredReference.reference qrot u
    let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
    let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
    let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
    let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
    let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
    let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
    (∀s∈Ioo (0:ℝ) S,c*(K+s)≤D s ∧
      (∑i,CorrectedEnergyStatic.variance (ν i s))≤V*E ∧ τ*A s≤M ∧ τ*d*H s≤M)→
    Ev 0≤E→(0≤Em 0 ∧ Em 0≤E)→
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>ν i s x • x) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ i) (time tin τ s)) ∧
    (∀f∈({δd₁,δd₂,δm₁,δm₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt f (deriv f s) s) ∧
    AbsolutelyContinuousOnInterval Ev 0 S ∧ AbsolutelyContinuousOnInterval Em 0 S ∧
    (∀s:ℝ,0≤Ev s ∧ 0≤Em s) ∧
    ∀s∈Icc (0:ℝ) S,
      Ev s≤Cstar*(E+M*s) ∧ Em s≤Cstar*(E*(1+s)+M*(s+s^2)):=by
  obtain ⟨C,hC,_,hCoarse⟩:=SourceOutgoingPairScalarBounds.exists_constant ap c V hap hcGap hV
  let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
  let C₂:=1+C*(2+C₁)
  let Cx:=C₂*Real.exp (C₂*(1/(2*K^2)+1))
  let Cy:=C₁*(1+Cx)
  let Cstar:=Cx+Cy
  have hK1:1≤K:=(by norm_num:(1:ℝ)≤16).trans hK
  have hKN:0≤K:=zero_le_one.trans hK1
  have hCN:0≤C:=zero_le_one.trans hC
  have hC₁:0≤C₁:=mul_nonneg (mul_nonneg hCN hKN) (Real.exp_pos _).le
  have hC₂:1≤C₂:=le_add_of_nonneg_right (mul_nonneg hCN (add_nonneg (by norm_num) hC₁))
  have hC₂N:0≤C₂:=zero_le_one.trans hC₂
  have hExp:1≤Real.exp (C₂*(1/(2*K^2)+1)):=Real.one_le_exp_iff.mpr (by positivity)
  have hCx:1≤Cx:=one_le_mul_of_one_le_of_one_le hC₂ hExp
  have hCy:0≤Cy:=mul_nonneg hC₁ (add_nonneg zero_le_one (zero_le_one.trans hCx))
  have hCstar:1≤Cstar:=hCx.trans (le_add_of_nonneg_right hCy)
  refine ⟨Cstar,hCstar,?_⟩
  intro T d Γ τ S tin hT hd hΓ hτ hS htin hEnd Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀
    htr h1 hTop hc hμ hpos hmass a ha u hu hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot
    r D A H hSizes hPair hCarrier W hW hObs hRefMem hSmooth hA hH E M hE hEmax hM hSmall
  dsimp only
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c_:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let z:=SourceArcCenteredReference.reference qrot u
  let δd₁:=fun s=>GeneralPairs.d₁ (y s)-GeneralPairs.d₁ (z s)
  let δd₂:=fun s=>GeneralPairs.d₂ (y s)-GeneralPairs.d₂ (z s)
  let δm₁:=fun s=>GeneralPairs.m₁ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₁ (z s)
  let δm₂:=fun s=>GeneralPairs.m₂ (y s)-d⁻¹ • c_ (time tin τ s)-GeneralPairs.m₂ (z s)
  let Ev:=fun s=>‖δd₁ s‖+‖δd₂ s‖
  let Em:=fun s=>‖δm₁ s‖+‖δm₂ s‖
  let Vsum:=fun s=>∑i,CorrectedEnergyStatic.variance (ν i s)
  let BV:=fun s=>(192/(D s)^3)*Ev s+(768/(D s)^4)*Em s+
    (67584/(D s)^4)*Vsum s+2*(τ*A s)+(τ*d*H s)*Vsum s
  let BM:=fun s=>(1/ap^2+20/(D s)^2)*Ev s+(64/(D s)^3)*Em s+
    (1024/ap^3+τ*d*H s/2)*Vsum s+(τ*A s)*(4*(K+s)+Em s)
  intro hBudgets hX₀ hY₀
  have hReg:=CanonicalOutgoingPairNormInequalitiesC1.source_data hT hd hΓ hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hpos hmass hK ha u hu
    hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot hap hapmax r D A H hSizes hPair hCarrier W hW hObs
    hRefMem hSmooth hA hH
  have htau:0<τ:=by rw [hτ];exact div_pos (sq_pos_of_pos hd) hΓ
  have hRows (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      2*BV s≤C*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+E*((K+s)^4)⁻¹+M*(1+Ev s)) ∧
      2*BM s≤C*(Ev s+E+M*(K+s))+C*(((K+s)^3)⁻¹+M)*Em s:=by
    have hp:=CanonicalOutgoingPairComparisonC1.at_time hT hd hΓ hτ hS htin hEnd
      hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hpos hmass hK ha u hu
      hA₀ hV₀ hU₀ hC₀ hR₀ hDir qrot hs (hSizes s hs).1 hap hapmax
      (hSizes s hs).2.1 (hSizes s hs).2.2.1 (hSizes s hs).2.2.2 (hPair s hs)
      (hCarrier s hs) (hW s hs) (hObs s hs) (hRefMem s hs) (hSmooth s hs) (hA s hs) (hH s hs)
    have hv:0≤Vsum s:=Finset.sum_nonneg (fun i _=>(hp.1 i).2.2.2.2.2)
    let F:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ
      (fun t=>canonicalVelocity (Ω t)) (time tin τ s)
    have hAN:0≤A s:=(norm_nonneg (fderiv ℝ F (c_ (time tin τ s)))).trans (hA s hs _ (hRefMem s hs))
    have hHN:0≤H s:=(norm_nonneg (fderiv ℝ (fderiv ℝ F) (c_ (time tin τ s)))).trans (hH s hs _ (hRefMem s hs))
    exact hCoarse hK1 hs.1.le (hBudgets s hs).1 hE hEmax hM (hReg.2.2.2.2.1 s).1
      (hReg.2.2.2.2.1 s).2 hv (mul_nonneg htau.le hAN)
      (mul_nonneg (mul_nonneg htau.le hd.le) hHN) (hBudgets s hs).2.1
      (hBudgets s hs).2.2.1 (hBudgets s hs).2.2.2
  have hDX:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      deriv Ev s≤C*(((K+s)^3)⁻¹*Ev s+((K+s)^4)⁻¹*Em s+E*((K+s)^4)⁻¹+M*(1+Ev s)):=by
    filter_upwards [hReg.2.2.2.2.2.1,ae_restrict_mem measurableSet_Ioo] with s hds hs
    exact hds.trans (hRows s hs).1
  have hDY:∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      deriv Em s≤C*(Ev s+E+M*(K+s))+C*(((K+s)^3)⁻¹+M)*Em s:=by
    filter_upwards [hReg.2.2.2.2.2.2,ae_restrict_mem measurableSet_Ioo] with s hds hs
    exact hds.trans (hRows s hs).2
  have hGrowth:=OutgoingCoupledGrowth.bound hK1 hC hE hM hS hSmall hReg.2.2.1 hReg.2.2.2.1
    (fun s _=>(hReg.2.2.2.2.1 s).1) hX₀ hY₀ hDX hDY
  exact ⟨hReg.1,hReg.2.1,hReg.2.2.1,hReg.2.2.2.1,hReg.2.2.2.2.1,hGrowth.2⟩

end EulerLean.Patch.CanonicalOutgoingPairGrowthUnderBudgetsC1
