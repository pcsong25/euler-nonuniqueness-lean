import EulerLean.Patch.SourceCommonPhasePaths
import EulerLean.Patch.SourceNormalizedCentroidC1
import EulerLean.Patch.SourceShapePathRegularity
import EulerLean.Vortex.SourceQuietChartClosure

/-!
# Genuine common phase of original transported source axes

Source PDF12,23--24,46--47. The SAME original canonical-total/tag flow,
initial L1/Top/compact data and joint measurability derive both physical
and normalized first moments BEFORE actual normalized centroid identities.
Their genuine closed AC and interior C1 give the actual labeled axes.

Membership in the genuine rotation-saturated source box retains positive
C; global cutoff-coordinate bounds alone would not suffice. The actual
common-phase producer then gives ONE closed AC/C0, interior C1 real phase,
BOTH exact labeled polar identities and the true averaged angular jet.
Its initial value is the explicit initial principal-axis argument minus
half the genuine relative argument, with no phase/jet/AC oracle supplied.

The original physical clock remains tin+tau*s and the spatial origin is
unchanged. This constructs no new Euler family, orbit, physical rotation,
reference trajectory, stopping geometry or prescribed rigid frequency.
The per-curve result asserts no joint parameter continuity, endpoint jet,
relative phase estimate or positive crossing. S is genuinely positive.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalSourceCommonPhaseC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open Vortex SourceCommonPhasePaths
open scoped ENNReal Topology

theorem source_data {T d τ S : ℝ} (hT : 0 < T) (hd : 0 < d) (hτ : 0 < τ)
    (hS : 0 < S) {tin : ℝ} (htin : 0 ≤ tin) (hEnd : tin+τ*S ≤ T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : Fin 4→ℝ→Plane→ℝ) (μ₀ : Fin 4→Plane→ℝ)
    (htr : ∀j,Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (h1 : ∀j,MemLp (μ₀ j) 1 volume) (hTop : ∀j,MemLp (μ₀ j) ⊤ volume)
    (hc : ∀j,HasCompactSupport (μ₀ j))
    (hμ : ∀j,AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) :
    let y:=fun s j=>CorrectedEnergyStatic.center
      (CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)))
    let γ:=fun s=>CenteredChart.axesCLM (y s)
    (∀s∈Icc (0:ℝ) S,γ s∈SourceQuietChartClosure.sourceBox) →
    (∀s∈Icc (0:ℝ) S,∀j,
      Integrable (fun x:Plane=>μ j (time tin τ s) x • x) volume ∧
      Integrable (fun x:Plane=>CanonicalSpatialRescaling.density d 1
        (μ j (time tin τ s)) x • x) volume ∧ y s j=d⁻¹ • centroid (μ j) (time tin τ s)) ∧
    AbsolutelyContinuousOnInterval γ 0 S ∧ ContDiffOn ℝ 1 γ (Ioo 0 S) ∧
    ∃θ:ℝ→ℝ,AbsolutelyContinuousOnInterval θ 0 S ∧ ContinuousOn θ (Icc 0 S) ∧
      θ 0=Complex.arg (γ 0).1.1-relativePhase (γ 0).1/2 ∧
      ContDiffOn ℝ 1 θ (Ioo 0 S) ∧
      (∀s∈Icc (0:ℝ) S,
        (γ s).1.1=(‖(γ s).1.1‖:ℂ)*Reconstruction.phase (θ s+relativePhase (γ s).1/2) ∧
        (γ s).1.2=(‖(γ s).1.2‖:ℂ)*Reconstruction.phase (θ s-relativePhase (γ s).1/2)) ∧
      ∀s∈Ioo (0:ℝ) S,HasDerivAt θ
        (((deriv (fun u=>(γ u).1.1) s/(γ s).1.1).im+
          (deriv (fun u=>(γ u).1.2) s/(γ s).1.2).im)/2) s := by
  dsimp only
  let y:=fun s j=>CorrectedEnergyStatic.center
    (CanonicalSpatialRescaling.density d 1 (μ j (time tin τ s)))
  let γ:=fun s=>CenteredChart.axesCLM (y s)
  intro hBox
  have hData (j:Fin 4):=SourceNormalizedCentroidC1.source_data hT hd hτ hS.le htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr j) (h1 j) (hTop j) (hc j) (hμ j)
  have hAC : AbsolutelyContinuousOnInterval γ 0 S :=
    SourceShapePathRegularity.axes_ac (fun j=>(hData j).1)
  have hyD : ContDiffOn ℝ 1 y (Ioo 0 S) := contDiffOn_pi.mpr (fun j=>(hData j).2.1)
  have hD : ContDiffOn ℝ 1 γ (Ioo 0 S) := CenteredChart.axesCLM.contDiff.comp_contDiffOn hyD
  have hPairAC := Flow.absolutelyContinuousOnInterval_continuousLinearMap hAC
    (ContinuousLinearMap.fst ℝ (Plane×Plane) Plane)
  have hzAC := Flow.absolutelyContinuousOnInterval_continuousLinearMap hPairAC
    (ContinuousLinearMap.fst ℝ Plane Plane)
  have hwAC := Flow.absolutelyContinuousOnInterval_continuousLinearMap hPairAC
    (ContinuousLinearMap.snd ℝ Plane Plane)
  have hC (s:ℝ) (hs:s∈Icc (0:ℝ) S) : 0<((γ s).1.1*star (γ s).1.2).im := by
    obtain ⟨a,ha⟩:=SourceQuietChartClosure.physical_anchor (hBox s hs)
    have hh:=ha.2.1
    change 0<2*((γ s).1.1*star (γ s).1.2).im at hh
    exact pos_of_mul_pos_right hh (by norm_num : (0:ℝ)≤2)
  let θ₀:=Complex.arg (γ 0).1.1-relativePhase (γ 0).1/2
  have hBase : (γ 0).1.1=(‖(γ 0).1.1‖:ℂ)*
      Reconstruction.phase (θ₀+relativePhase (γ 0).1/2) := by
    dsimp only [θ₀]
    rw [sub_add_cancel]
    simpa only [Reconstruction.phase,mul_comm Complex.I] using
      (Complex.norm_mul_exp_arg_mul_I (γ 0).1.1).symm
  obtain ⟨θ,hθ⟩:=exists_common_phase hS hzAC hwAC hD.fst.fst hD.fst.snd hC hBase
  exact ⟨fun s hs j=>(hData j).2.2.1 s hs,hAC,hD,θ,hθ⟩

end EulerLean.Patch.CanonicalSourceCommonPhaseC1
