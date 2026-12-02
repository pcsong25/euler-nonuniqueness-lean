import EulerLean.Patch.HierarchySourceShapeDynamicsC1
import EulerLean.Vortex.SourceSaddleRateDifference

/-!
# A genuine expanding-coordinate difference for TWO original histories

Source PDF p.53, Proposition5.5, before the proportional forcing estimates.
History 0 is quiet and history 1 is triggered. BOTH use the SAME q,L,n,
physical entry tin and clock t=tin+tau*s. Each original canonical/tag flow
and actual chart path feeds the proved absolute shape producer separately;
no desired coordinate jet, difference equation or weighted bound is input.
The source-box averaged coefficient is continuous and integrable because
the ACTUAL A/U/V paths are AC, not because its values happen to be bounded.

The exact factorization retains Uquiet*(B_V*DeltaV+B_A*DeltaA) and the TWO
actual residuals. Both residuals have the derived absolute hierarchy bound.
This does not prove the proportional larger-index/patch difference bound,
adjacent smaller-index strain projection, (5.22), phase selection, lower-patch
agreement, weighted growth or positive crossing. Those later comparisons
must use their genuine original initial agreement; it is unneeded here.
No phase continuity, reset disk/age or per-step retuning is assumed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceUnstableDifferenceC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport SourceNormalizationJetsC1
open Vortex ConfigurationField SourceSaddleRateDifference
open scoped ENNReal Topology

/-- Actual scalar residual, with differentiability and its bound proved below. -/
def residual (A U V : ℝ  →  ℝ) (s : ℝ) : ℝ :=
  deriv U s-coordinateRate (A s,U s,V s)*U s

theorem exists_bound : ∃ C : ℝ,0<C ∧∃ Ccoef:ℝ,1≤Ccoef ∧
    ∀ {T q L δ S : ℝ} (_hT:0<T) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    {n N:ℕ} (_hnN:n≤N) (_hS:0≤S) {tin:ℝ} (_htin:0≤tin)
    (_hEnd:tin+Scales.tau q L n*S≤T)
    (Ω:Fin 2 → ℝ → Plane → ℝ) (Ω₀:Fin 2 → Plane → ℝ) (X Y:Fin 2 → ℝ → Plane → Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn T (Ω κ) (Ω₀ κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω₀ κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω₀ κ) ⊤ volume)
    (μ:Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀:Fin 2 → ℕ → Fin 4 → Plane → ℝ)
    (_htr:∀κ,∀k≤N,∀j,Flow.ExactTransportOn T (μ κ k j) (μ₀ κ k j) (X κ))
    (_hInit:∀κ,Ω₀ κ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ₀ κ))
    (_h1:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) 1 volume)
    (_hTop:∀κ,∀k≤N,∀j,MemLp (μ₀ κ k j) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),0≤μ₀ κ k j x)
    (_hmass:∀κ,∀k≤N,∀j,(∫x:Plane,μ₀ κ k j x)=1)
    (_hCS:∀κ,∀k≤N,∀j,HasCompactSupport (μ₀ κ k j))
    (_hμ:∀κ,∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ κ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let ν:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
    let un:=fun κ=>velocity tin τ d (fun t=>canonicalVelocity (Ω κ t))
    let Vn:=fun κ=>ClusterVarianceDynamics.exteriorField strength (ν κ) (un κ)
    ∀ A U V θ:Fin 2 → ℝ → ℝ,∀ξ:Fin 2 → ℝ → Plane,
    (∀κ,∀s∈Icc (0:ℝ) S,|A κ s-1|≤1/16)  →
    (∀κ,∀s∈Icc (0:ℝ) S,|U κ s|≤1/16)  →
    (∀κ,∀s∈Icc (0:ℝ) S,|V κ s|≤1/16)  →
    (∀κ,∀s∈Icc (0:ℝ) S,‖ξ κ s‖≤1/16)  →
    (∀κ,∀s∈Icc (0:ℝ) S,CenteredChart.axesCLM (fun j=>centers (ν κ) j s)=
      FullChartSmooth.inverseTuple ((A κ s,U κ s,V κ s),(θ κ s,ξ κ s)))  →
    let p : Fin 2 → ℝ → Shape := fun κ s=>(A κ s,U κ s,V κ s)
    let Δ:=fun s=>U 1 s-U 0 s
    let eff:=fun s=>effectiveRate (p 1 s) (p 0 s)
    (∀κ,AbsolutelyContinuousOnInterval (A κ) 0 S ∧AbsolutelyContinuousOnInterval (U κ) 0 S ∧
      AbsolutelyContinuousOnInterval (V κ) 0 S) ∧
    AbsolutelyContinuousOnInterval Δ 0 S ∧ContinuousOn eff (Icc (0:ℝ) S) ∧
    Integrable eff ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀s∈Icc (0:ℝ) S,Ccoef*|U 0 s|≤1/16  → lambda/2≤eff s) ∧
    ∀s∈Ioo (0:ℝ) S,∀Z:Fin 2 → Plane,
    (∀κ,∀k≤N,∀j,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z κ+(Scales.R L k:Plane)) (δ*Scales.R L k)  → μ κ k j (time tin τ s) x=0)  →
    (∀κ,∀j,centers (μ κ n) j (time tin τ s)∈
      Metric.closedBall (Z κ+(Scales.R L n:Plane)) (δ*Scales.R L n))  →
    ∀r ell:ℝ,0<r  → 0<ell  → r≤ell/8  → 4*(d*r)<δ*Scales.R L n  →
    (∀κ,∀j,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers (ν κ) j s) r  → ν κ j s x=0)  →
    (∀κ,∀i j,j≠i  → ell≤‖centers (ν κ) i s-centers (ν κ) j s‖)  →
    HasDerivAt Δ (eff s*Δ s+
      U 0 s*(coefficientV (p 1 s) (p 0 s)*(V 1 s-V 0 s)+
        coefficientA (p 1 s) (p 0 s)*(A 1 s-A 0 s))+
      residual (A 1) (U 1) (V 1) s-residual (A 0) (U 0) (V 0) s) s ∧
    |residual (A 1) (U 1) (V 1) s|+|residual (A 0) (U 0) (V 0) s|≤
      C*((‖ξ 1 s‖^2+τ*Scales.h L^Scales.beta q+
        (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν 1)) (Vn 1) s)*
          (∑j,CorrectedEnergyStatic.variance (ν 1 j s)))+
        (‖ξ 0 s‖^2+τ*Scales.h L^Scales.beta q+
        (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν 0)) (Vn 0) s)*
          (∑j,CorrectedEnergyStatic.variance (ν 0 j s)))) := by
  obtain ⟨C,hC,hDynamics⟩:=HierarchySourceShapeDynamicsC1.exists_bound
  obtain ⟨Cb,hCb,hCoeff⟩:=SourceSaddleRateDifference.exists_bound
  refine ⟨C,hC,Cb,hCb,?_⟩
  intro T q L δ S hT hq hL hScale hδ hδmax n N hnN hS tin htin hEnd Ω Ω₀ X Y
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let ν:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
  intro A U V θ ξ hA hU hV hξ hchart
  let p : Fin 2 → ℝ → Shape := fun κ s=>(A κ s,U κ s,V κ s)
  have hData (κ:Fin 2):=hDynamics hT hq hL hScale hδ hδmax hnN hS htin hEnd
    (hflow κ) (hΩtr κ) (hΩ1 κ) (hΩTop κ) (μ κ) (μ₀ κ) (htr κ) (hInit κ)
    (h1 κ) (hTop κ) (hpos κ) (hmass κ) (hCS κ) (hμ κ)
    (A κ) (U κ) (V κ) (θ κ) (ξ κ) (hA κ) (hU κ) (hV κ) (hξ κ) (hchart κ)
  have hBox (κ:Fin 2) (s:ℝ) (hs:s∈Icc (0:ℝ) S) : p κ s∈smallSaddleBox := by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith [(abs_le.mp (hA κ s hs)).1,(abs_le.mp (hA κ s hs)).2,
        (abs_le.mp (hU κ s hs)).1,(abs_le.mp (hU κ s hs)).2,
        (abs_le.mp (hV κ s hs)).1,(abs_le.mp (hV κ s hs)).2]
  have hpC (κ:Fin 2) : ContinuousOn (p κ) (Icc (0:ℝ) S) :=
    ((hData κ).1.continuousOn.mono Icc_subset_uIcc).prodMk
      (((hData κ).2.1.continuousOn.mono Icc_subset_uIcc).prodMk
        ((hData κ).2.2.1.continuousOn.mono Icc_subset_uIcc))
  have hPair : ContinuousOn (fun s => (p 1 s,p 0 s)) (Icc (0:ℝ) S) := (hpC 1).prodMk (hpC 0)
  have hMap : MapsTo (fun s => (p 1 s,p 0 s)) (Icc (0:ℝ) S) (smallSaddleBox×ˢsmallSaddleBox) :=
    fun s hs => ⟨hBox 1 s hs,hBox 0 s hs⟩
  have hh : ContinuousOn ((Function.uncurry effectiveRate) ∘ (fun s => (p 1 s,p 0 s))) (Icc (0:ℝ) S) :=
    continuousOn_effectiveRate.comp hPair hMap
  have hEffC : ContinuousOn (fun s=>effectiveRate (p 1 s) (p 0 s)) (Icc (0:ℝ) S) := by
    simpa only [Function.comp_def,Function.uncurry] using! hh
  refine ⟨fun κ=>⟨(hData κ).1,(hData κ).2.1,(hData κ).2.2.1⟩,
    ((hData 1).2.1.sub (hData 0).2.1),hEffC,hEffC.integrableOn_compact isCompact_Icc,?_,?_⟩
  · intro s hs hQuiet
    exact (hCoeff (p 1 s) (hBox 1 s hs) (p 0 s) (hBox 0 s hs)).2.2.2 hQuiet
  · intro s hs Z hcarrier hCenters r ell hr hell hrl hMargin hsupp hsep
    obtain ⟨AD₁,UD₁,VD₁,hAD₁,hUD₁,hVD₁,hE₁⟩:=
      (hData 1).2.2.2 s hs (Z 1) (hcarrier 1) (hCenters 1) r ell hr hell hrl hMargin (hsupp 1) (hsep 1)
    obtain ⟨AD₀,UD₀,VD₀,hAD₀,hUD₀,hVD₀,hE₀⟩:=
      (hData 0).2.2.2 s hs (Z 0) (hcarrier 0) (hCenters 0) r ell hr hell hrl hMargin (hsupp 0) (hsep 0)
    have he:=expanding_difference (hBox 1 s (Ioo_subset_Icc_self hs)) (hBox 0 s (Ioo_subset_Icc_self hs))
    refine ⟨?_,?_⟩
    · apply (hUD₁.sub hUD₀).congr_deriv
      dsimp only [residual,p] at he ⊢
      rw [hUD₁.deriv,hUD₀.deriv]
      linarith only [he]
    · have hR₁ : |residual (A 1) (U 1) (V 1) s|≤
          C*(‖ξ 1 s‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν 1))
              (ClusterVarianceDynamics.exteriorField strength (ν 1)
                (velocity tin τ d (fun t=>canonicalVelocity (Ω 1 t)))) s)*
              (∑j,CorrectedEnergyStatic.variance (ν 1 j s))) := by
        dsimp only [residual]
        rw [hUD₁.deriv]
        linarith only [hE₁,abs_nonneg AD₁,abs_nonneg (VD₁+coordinateRate (p 1 s)*V 1 s)]
      have hR₀ : |residual (A 0) (U 0) (V 0) s|≤
          C*(‖ξ 0 s‖^2+τ*Scales.h L^Scales.beta q+
            (1024/ell^3+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν 0))
              (ClusterVarianceDynamics.exteriorField strength (ν 0)
                (velocity tin τ d (fun t=>canonicalVelocity (Ω 0 t)))) s)*
              (∑j,CorrectedEnergyStatic.variance (ν 0 j s))) := by
        dsimp only [residual]
        rw [hUD₀.deriv]
        linarith only [hE₀,abs_nonneg AD₀,abs_nonneg (VD₀+coordinateRate (p 0 s)*V 0 s)]
      linarith only [hR₁,hR₀]

end EulerLean.Patch.HierarchySourceUnstableDifferenceC1
