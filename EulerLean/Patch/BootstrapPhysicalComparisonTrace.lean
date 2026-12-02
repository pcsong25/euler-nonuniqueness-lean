import EulerLean.Patch.BootstrapRetainedComparisonTrace
import EulerLean.Patch.BootstrapSectionRestriction

/-! Replacing a retained lift and boundary graphs by genuine extensions preserves
all six original norms at every old endpoint. Each graph is compared at the
physical fast time for its own disk scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPhysicalComparisonTrace
open BootstrapRetainedComparisonTrace BootstrapSectionRestriction BootstrapSectionTimes Definition41
open Set Filter MeasureTheory Scales Vortex BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors CurrentWeightedDifferenceIntegral SourceNormalizationJetsC1
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral ReceiverMaterialSupremum

variable {q L:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {B:Constants} {C:BootstrapRegimeGeometry.Constants}
variable {te H:ℝ} {Φ Ψ:Phases n} {G F:Graphs n}

def OnInterval (q L te H:ℝ) (Φ Ψ:Phases n) (G F:Graphs n):Prop:=
  (∀j m,EqOn (Ψ j m) (Φ j m) (Icc te H)) ∧ ∀t∈Icc te H,∀j i m,
    F j i m ((t/tau q L j)/(eta q L j)^2)=G j i m ((t/tau q L j)/(eta q L j)^2)

theorem physical_maximum (same:OnInterval q L te H Φ Ψ G F) {t:ℝ} (ht:t∈Icc te H):
    coordinateMaximum q L B.κ B.Λ (tags h) n Ψ F t=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t:=by
  simp only [coordinateMaximum,actualParameters,same.1 _ _ ht,same.2 t ht]

theorem traces (same:OnInterval q L te H Φ Ψ G F) {t:ℝ} (ht:t≤H):
    EqOn (diff h te Ψ) (diff h te Φ) (Icc 0 ((t-te)/tau q L n)) ∧
    EqOn (maximal B h te Ψ F) (maximal B h te Φ G) (Icc 0 ((t-te)/tau q L n)):=by
  constructor
  · intro z hz
    simp only [diff,actualDifference,actualParameters,same.1 _ _ (clock_mem ht hz)]
  · exact fun z hz=>physical_maximum same (clock_mem ht hz)

theorem running_errors (same:OnInterval q L te H Φ Ψ G F) {t:ℝ} (ht:t≤H):
    err B h te Ψ F ((t-te)/tau q L n)=err B h te Φ G ((t-te)/tau q L n):=by
  obtain ⟨hd,hc⟩:=traces (B:=B) (h:=h) same ht
  have hr:EqOn (rate h te n Ψ) (rate h te n Φ) (Icc 0 ((t-te)/tau q L n)):=fun _ _=>rfl
  have part {E:Type} [SeminormedAddCommGroup E] (f:FullChartSmooth.Parameters→E):=
    BootstrapRunningWeightedNorm.congr hr (show EqOn (fun z=>f (diff h te Ψ z)) (fun z=>f (diff h te Φ z))
      (Icc 0 ((t-te)/tau q L n)) from fun _ hv=>congrArg f (hd hv))
  have h1:=part (fun p=>p.1.1)
  have h2:=part (fun p=>p.1.2.1)
  have h3:=part (fun p=>p.1.2.2)
  have h4:=part (fun p=>p.2.1)
  have h5:=part (fun p=>(positionRatio q L n)⁻¹ • p.2.2)
  have h6:=BootstrapRunningWeightedNorm.congr hr hc
  exact congrArg (errors (epsilon q L n)) congr(Components.mk $h1 $h2 $h3 $h4 $h5 $h6)

theorem old_at (same:OnInterval q L te H Φ Ψ G F) {t:ℝ} (ht:t∈Icc te H) (old:At C B h n Φ G te t)
    (hΨ:PhaseData h n Ψ t) (hF:∀v∈Icc te t,GraphData B h n F v):At C B h n Ψ F te t:=by
  let s:=(t-te)/tau q L n
  have hs:s∈Icc 0 s:=⟨div_nonneg (sub_nonneg.mpr ht.1) (tau_pos ..).le,le_rfl⟩
  obtain ⟨hD,hM⟩:=traces (B:=B) (h:=h) same ht.2
  have eqD:diff h te Ψ s=diff h te Φ s:=hD hs
  have eqE:=running_errors (B:=B) (h:=h) same ht.2
  obtain ⟨_,_,ha,hd,hm,more⟩:=old
  refine ⟨hΨ,hF,ha,hd.congr hD,hm.congr hM,?_⟩
  dsimp only [err] at eqE
  dsimp only [diff,s] at eqD
  rw [eqE,eqD]
  exact more


end EulerLean.Patch.BootstrapPhysicalComparisonTrace
