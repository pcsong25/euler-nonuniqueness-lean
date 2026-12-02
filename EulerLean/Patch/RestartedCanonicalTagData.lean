import EulerLean.Euler.RestartedCanonicalScaling
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Patch.SourceInitialRearrangement

/-!
# Actual canonical restart data with an honest compact representative

Source PDF pp.23--24 and28--32: a later stage uses the SAME original
physical flow at t0, not a new origin-zero reference. Original inverse
measure preservation supplies all current L1/Top memberships. An honest
AE compact carrier at t0 supplies an explicit indicator representative
for the restarted tag datum; arbitrary values on spatial null sets do
not imply pointwise compact support of the original current function.

BOTH original maps are genuinely restarted. Total/tag transport and
joint tag AE measurability are derived, not postulated. The physical
velocity has no spatial translation or time factor. No initial disk,
new concentration estimate, localization reference, elapsed-age reset,
stage history or endpoint material derivative is asserted here.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.RestartedCanonicalTagData
open Set MeasureTheory Euler
open scoped ENNReal

theorem properties {T t0 S : ℝ} (ht0 : 0 ≤ t0) (hS : 0 ≤ S) (hEnd : t0+S ≤ T)
    {Ω μ : ℝ → Plane → ℝ} {Ω₀ μ₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {K : Set Plane} (hK : IsCompact K)
    (hcarrier : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ t0 x=0) :
    let ν₀ := SourceInitialRearrangement.compactRepresentative K (μ t0)
    Flow.IsInvertibleRegularLagrangianFlowOn S
        (fun s => canonicalVelocity (Ω (t0+s)))
        (Flow.RestartedIntervalFlow.forward t0 X Y) (Flow.RestartedIntervalFlow.inverse t0 X Y) ∧
      Flow.ExactTransportOn S (fun s => Ω (t0+s)) (Ω t0)
        (Flow.RestartedIntervalFlow.forward t0 X Y) ∧
      MemLp (Ω t0) 1 volume ∧ MemLp (Ω t0) ⊤ volume ∧
      Flow.ExactTransportOn S (fun s => μ (t0+s)) ν₀
        (Flow.RestartedIntervalFlow.forward t0 X Y) ∧
      ν₀ =ᵐ[volume] μ t0 ∧ MemLp ν₀ 1 volume ∧ MemLp ν₀ ⊤ volume ∧
      HasCompactSupport ν₀ ∧
      AEStronglyMeasurable (fun p : ℝ × Plane => μ (t0+p.1) p.2)
        (((volume : Measure ℝ).restrict (Icc 0 S)).prod (volume : Measure Plane)) := by
  have ht : t0 ∈ Icc (0 : ℝ) T := ⟨ht0, by linarith only [hS,hEnd]⟩
  have hCurrentΩ1 := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩ1 t0 ht).1
  have hCurrentΩTop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow hΩtr hΩTop t0 ht).1
  have hCurrent1 := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr h1 t0 ht).1
  have hCurrentTop := (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr hTop t0 ht).1
  have he := SourceInitialRearrangement.compactRepresentative_ae_eq hcarrier
  have hRest := Flow.RestartedIntervalFlow.exactTransport hflow ht0 hS hEnd htr
  have hRestCompact := (SourceInitialRearrangement.exactTransportOn_congr_initial he).mpr hRest
  have hProd := MeasureTheory.QuasiMeasurePreserving.prodMap
    (RestartedCanonicalScaling.quasiMeasurePreserving_shift ht0 hEnd)
    (Measure.QuasiMeasurePreserving.id (volume : Measure Plane))
  exact ⟨Flow.RestartedIntervalFlow.regularFlow hflow ht0 hS hEnd,
    Flow.RestartedIntervalFlow.exactTransport hflow ht0 hS hEnd hΩtr,
    hCurrentΩ1,hCurrentΩTop,hRestCompact,he,(memLp_congr_ae he).mpr hCurrent1,(memLp_congr_ae he).mpr hCurrentTop,
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative hK (μ t0),
    hμ.comp_quasiMeasurePreserving hProd⟩

end EulerLean.Patch.RestartedCanonicalTagData
