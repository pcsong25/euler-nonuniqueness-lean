import EulerLean.Patch.BootstrapReceiverNativeSystem
import EulerLean.Patch.BootstrapCoarserIntegral
import EulerLean.Patch.ReceiverFineWeightedIntegral
import Batteries.Tactic.OpenPrivate

/-! The signed action, stable and phase equations on the stopped chart,
with the three bounded phase columns and closed-time integral identities. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapTriangularIntegrals
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1
open BootstrapChartMaterial SelectedFineTriangularComparisonHelper SelectedFinePhaseComparisonHelper
open BootstrapReceiverEquation BootstrapReceiverNativeSystem SourcePhaseRateDifference
open scoped Topology
open private fine_phase_jet_at from EulerLean.Patch.SelectedFinePhaseComparisonC1
open private packet_integrals from EulerLean.Patch.ReceiverFineWeightedIntegral

def Coordinates {q L : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq) (Ccol : ℝ)
    (n : ℕ) (te S : ℝ) (Φ : Phases n) : Prop :=
  let μ := canonicalTags h
  let Ω := fun mode=>(h.evolution mode).vorticity
  let t := time te (tau q L n)
  (∀s∈Icc (0:ℝ) S,
    let p := fun mode=>(actualParameters q L (μ mode) n (Φ (Fin.last n) mode) (t s)).1
    |coefficientA (p 1) (p 0)|+|coefficientU (p 1) (p 0)|+|coefficientV (p 1) (p 0)|≤Ccol) ∧
    (∀s∈Ioo (0:ℝ) S, FinePhaseJetData q L (t s) te s n N Ω μ Φ) ∧
    ReceiverFineWeightedIntegral.IntegralData q L te S n N Ω μ Φ ∧ BootstrapCoarserIntegral.Rows h n te S Φ

theorem on_prefix :
    ∃ Ccol≥(1:ℝ),∀ {q L H te S : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
      {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference},
      Regime C B r h H → Real.log 8≤L → Real.log 2≤3*alpha q*L →
      2*C.hStar≤1/16 → C.δstar≤1/16 → 0≤te → 0≤S →
      let T := time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      ∀ {Φ : Phases n}, PhaseData h n Φ T → Coordinates h Ccol n te S Φ := by
  obtain ⟨Ccol,hcol,hbound⟩ := SourcePhaseRateDifference.exists_bound
  refine ⟨Ccol,hcol,?_⟩
  intro q L H te S N n hq h C B r hg hL hscale hU hδ hte hS T hEnd hc Φ hΦ
  let μ:=canonicalTags h
  let Ω:=fun mode=>(h.evolution mode).vorticity
  let τ:=tau q L n
  have hτ:=tau_pos q L n
  have hT : 0≤T := add_nonneg hte (mul_nonneg hτ.le hS)
  have hn:=((hc.resolve_left (by decide)).1).le
  obtain ⟨hrow,hd,hj⟩:=BootstrapNativeParameterJets.on_chart hg hL hscale hU hδ ⟨hT,hEnd⟩ hc hΦ
  have ht {s : ℝ} (hs:s∈Icc (0:ℝ) S) : time te τ s∈Icc (0:ℝ) T :=
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have ht' {s : ℝ} (hs:s∈Ioo (0:ℝ) S) : time te τ s∈Ioo (0:ℝ) T :=
    ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hs.1),add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)⟩
  have hp (s : ℝ) (hs:s∈Ioo (0:ℝ) S) : FinePhaseJetData q L (time te τ s) te s n N Ω μ Φ :=
    (fine_phase_jet_at hn Ω μ Φ hj (ht' hs) rfl (fun mode=>(hrow (Fin.last n) _ (ht (Ioo_subset_Icc_self hs)) mode).2)).2
  have htri (s : ℝ) (hs:s∈Ioo (0:ℝ) S) : FineTriangularData q L T (time te τ s) te s n N Ω μ Φ :=
    (fine_triangular_comparison_at hn Ω μ Φ hj (ht' hs) rfl
      (fun mode=>(hrow (Fin.last n) _ (ht (Ioo_subset_Icc_self hs)) mode).2)).2
  refine ⟨?_,hp,packet_integrals Ω μ Φ hd hte hS (le_rfl:T≤T)
    (fun s hs mode=>(hrow (Fin.last n) _ (ht hs) mode).2.1) htri hp,
    BootstrapCoarserIntegral.on_prefix hg hL hscale hU hδ hte hS hEnd hc hΦ⟩
  intro s hs
  exact (hbound _ (hrow (Fin.last n) _ (ht hs) 1).2.1 _ (hrow (Fin.last n) _ (ht hs) 0).2.1).2

end EulerLean.Patch.BootstrapTriangularIntegrals
