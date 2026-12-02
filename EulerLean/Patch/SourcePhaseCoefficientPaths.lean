import EulerLean.Patch.SourceQuietChartPaths
import EulerLean.Vortex.SourcePhaseRateDifference

/-! Source54: continuity of the literal phase columns along genuine source
axes paths. No phase choice or time derivative of a column is required.
An actual Euler consumer must supply its proved axes continuity and chart
membership; this analytic lemma constructs no history or stopped interval. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourcePhaseCoefficientPaths
open Set Vortex FullChartSmooth SourceQuietChartClosure

/-- Actual source coordinates, rather than a chosen inverse-chart witness. -/
theorem continuousOn_shape {X:Type*} [TopologicalSpace X] {J:Set X}
    (γ:X→AxesOffset) (hγ:ContinuousOn γ J) (hBox:∀t∈J,γ t∈sourceBox):
    ContinuousOn (fun t=>(Intrinsic.A (γ t).1.1 (γ t).1.2,
      ActualSaddle.U (γ t).1.1 (γ t).1.2,ActualSaddle.V (γ t).1.1 (γ t).1.2)) J:=by
  have hA:ContinuousOn (fun t=>Intrinsic.A (γ t).1.1 (γ t).1.2) J:=by
    unfold Intrinsic.A
    exact (Complex.continuous_normSq.comp_continuousOn hγ.fst.fst).sub
      (Complex.continuous_normSq.comp_continuousOn hγ.fst.snd)
  have hU:ContinuousOn (fun t=>ActualSaddle.U (γ t).1.1 (γ t).1.2) J:=by
    apply (ContinuousUnstableObservable.continuous_value.comp_continuousOn hγ.fst).congr
    intro t ht
    exact (SourceQuietChartPaths.coordinates (hBox t ht)).1.symm
  have hStable:Continuous CanonicalQuietStopMonitorsC1.stableValue:=
    ContinuousUnstableObservable.continuous_value.comp
      (continuous_fst.prodMk continuous_snd.neg)
  have hV:ContinuousOn (fun t=>ActualSaddle.V (γ t).1.1 (γ t).1.2) J:=by
    apply (hStable.comp_continuousOn hγ.fst).congr
    intro t ht
    exact (SourceQuietChartPaths.coordinates (hBox t ht)).2.1.symm
  exact hA.prodMk (hU.prodMk hV)

/-- All three genuine segment-average columns are continuous on the same
query set, with no common phase window and no column derivative. -/
theorem continuousOn_coefficients {X:Type*} [TopologicalSpace X] {J:Set X}
    (γ₁ γ₀:X→AxesOffset) (hγ₁:ContinuousOn γ₁ J) (hγ₀:ContinuousOn γ₀ J)
    (hBox₁:∀t∈J,γ₁ t∈sourceBox) (hBox₀:∀t∈J,γ₀ t∈sourceBox):
    let a:=fun h:X→AxesOffset=>fun t=>(Intrinsic.A (h t).1.1 (h t).1.2,
      ActualSaddle.U (h t).1.1 (h t).1.2,ActualSaddle.V (h t).1.1 (h t).1.2)
    ContinuousOn (fun t=>SourcePhaseRateDifference.coefficientA (a γ₁ t) (a γ₀ t)) J ∧
    ContinuousOn (fun t=>SourcePhaseRateDifference.coefficientU (a γ₁ t) (a γ₀ t)) J ∧
    ContinuousOn (fun t=>SourcePhaseRateDifference.coefficientV (a γ₁ t) (a γ₀ t)) J:=by
  dsimp only
  let a:=fun h:X→AxesOffset=>fun t=>(Intrinsic.A (h t).1.1 (h t).1.2,
    ActualSaddle.U (h t).1.1 (h t).1.2,ActualSaddle.V (h t).1.1 (h t).1.2)
  have hSmall (γ:X→AxesOffset) (hBox:∀t∈J,γ t∈sourceBox) (t:X) (ht:t∈J):
      a γ t∈smallSaddleBox:=by
    obtain ⟨p,hp,_,he⟩:=hBox t ht
    have hC:=SourceShapePathRegularity.coordinates_eq p hp he
    change (Intrinsic.A (γ t).1.1 (γ t).1.2,
      ActualSaddle.U (γ t).1.1 (γ t).1.2,ActualSaddle.V (γ t).1.1 (γ t).1.2)∈smallSaddleBox
    rw [hC.1,hC.2.1,hC.2.2]
    exact hp
  have hPair:ContinuousOn (fun t=>(a γ₁ t,a γ₀ t)) J:=
    (continuousOn_shape γ₁ hγ₁ hBox₁).prodMk (continuousOn_shape γ₀ hγ₀ hBox₀)
  have hAvg:ContinuousOn (fun t=>SourcePhaseRateDifference.average (a γ₁ t) (a γ₀ t)) J:=
    SourcePhaseRateDifference.continuousOn_average.comp hPair
      (fun t ht=>⟨hSmall γ₁ hBox₁ t ht,hSmall γ₀ hBox₀ t ht⟩)
  exact ⟨hAvg.clm_apply continuousOn_const,hAvg.clm_apply continuousOn_const,
    hAvg.clm_apply continuousOn_const⟩

end EulerLean.Patch.SourcePhaseCoefficientPaths
