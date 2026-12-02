import EulerLean.Patch.BootstrapNativeParameterJets
import EulerLean.Patch.ActualCoarseParameterDifferenceIntegral

/-! Material integral rows on the receiver's clock. Every coarser
Euler velocity here uses its own disk scale and original physical age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserIntegral
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapRetainedParameters SourceNormalizationJetsC1
open ActualCoarseParameterDifferenceIntegral
open scoped Topology

def Rows {q L : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq) (n : ℕ)
    (te S : ℝ) (Φ : Phases n) : Prop :=
  let μ := canonicalTags h
  let Ω := fun mode=>(h.evolution mode).vorticity
  ∀ j : Fin (n+1),
    let D := difference q L μ j (Φ j)
    let V := fun mode s=>parameterVelocity q L N (Ω mode) (μ mode) j (time te (tau q L n) s)
    let F := fun s=>(tau q L n/tau q L j) • (V 1 s-V 0 s)
    ∀ s∈Icc (0:ℝ) S, IntervalIntegrable F volume 0 s ∧
      D (time te (tau q L n) s)=D te+∫ v in 0..s,F v ∧
      ‖D (time te (tau q L n) s)‖≤‖D te‖+∫ v in 0..s,‖F v‖

theorem on_prefix {q L H te S : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hL : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L)
    (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (hte : 0≤te) (hS : 0≤S)
    (hEnd : time te (tau q L n) S≤H)
    (hc : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S))
    {Φ : Phases n} (hΦ : PhaseData h n Φ (time te (tau q L n) S)) :
    Rows h n te S Φ := by
  let τ := tau q L n
  let T := time te τ S
  let μ := canonicalTags h
  let Ω := fun mode=>(h.evolution mode).vorticity
  have hτ := tau_pos q L n
  have hT : 0≤T := add_nonneg hte (mul_nonneg hτ.le hS)
  obtain ⟨_,hclosed,hjets⟩ := BootstrapNativeParameterJets.on_chart hg hL hscale hU hδ ⟨hT,hEnd⟩ hc hΦ
  dsimp only [Rows]
  intro j s hs
  let D := difference q L μ j (Φ j)
  let R := fun v=>ActualCoarseParameterDifferenceIntegral.rate q L μ n j (Φ j) (time te τ v)
  let V := fun mode v=>parameterVelocity q L N (Ω mode) (μ mode) j (time te τ v)
  let F := fun v=>(τ/tau q L j) • (V 1 v-V 0 v)
  have ha := common_clock_row hT hclosed hjets j hte hS (le_rfl:T≤T) s hs
  change IntervalIntegrable R volume 0 s ∧ D (time te τ s)=D te+∫ v in 0..s,R v ∧
    ‖D (time te τ s)‖≤‖D te‖+∫ v in 0..s,‖R v‖ at ha
  have he {v:ℝ} (hv : v∈Ioo (0:ℝ) s) : R v=F v := by
    have ht : time te τ v∈Ioo (0:ℝ) T := ⟨add_pos_of_nonneg_of_pos hte (mul_pos hτ hv.1),
      add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (hv.2.trans_le hs.2) hτ)⟩
    have h1 := observed_jet (tin:=te) (s:=v) hjets j ht
    have h2 := ((hjets j _ ht).2 te v rfl).2.1
    exact h1.unique h2
  have he' : R=ᵐ[(volume : Measure ℝ).restrict (Icc 0 s)] F := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with v hv
    exact he hv
  have hIoc : uIoc (0:ℝ) s ⊆ Icc 0 s := by rw [uIoc_of_le hs.1];exact Ioc_subset_Icc_self
  have hI := he'.filter_mono (ae_mono (Measure.restrict_mono hIoc le_rfl))
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mp ha.1).congr he'),?_,?_⟩
  · exact ha.2.1.trans (congrArg (D te+·) (intervalIntegral.integral_congr_ae_restrict hI))
  · exact ha.2.2.trans_eq (congrArg (‖D te‖+·)
      (intervalIntegral.integral_congr_ae_restrict (hI.mono (fun _ h'=>congrArg norm h'))))

end EulerLean.Patch.BootstrapCoarserIntegral
