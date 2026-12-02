import EulerLean.Patch.BootstrapReceiverEquation

/-! On every closed receiver prefix the actual upper fields sampled at the
four centroids vary continuously. This separates the integrability of the
inner and comparison errors in the signed receiver equation. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapUpperSamplingContinuity
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapOutgoingPairReference ActualReceiverCenteredPaths
open SourceNormalizationJetsC1 DifferingReceiverCenteredFields
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open scoped ENNReal Topology

open private actual_sampling shape_continuous centered_spacetime from EulerLean.Patch.ActualReceiverCenteredPaths

theorem on_prefix {q L H te S : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {C : BootstrapRegimeGeometry.Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}
    (hg : Regime C B r h H) (hL : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L)
    (hK : 16≤C.Kout) (hu : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16)
    (hte : 0≤te) (hS : 0≤S) (hend : time te (tau q L n) S≤H)
    (hc : inStage q L N n H C.hStar C.Rout (tags h) 1 .chart (time te (tau q L n) S))
    {Φ : Phases n} (hΦ : PhaseData h n Φ (time te (tau q L n) S)) (θ : ℝ) :
    let μ := canonicalTags h
    let φ := Φ (Fin.last n)
    let Ω := fun mode=>(h.evolution mode).vorticity
    ContinuousOn (ActualReceiverInnerForcing.upperDifference q L te N n μ φ) (Icc 0 S) ∧
    ContinuousOn (ActualReceiverInnerForcing.inner q L te N n μ φ (normalizedShift r) θ (φ 0)) (Icc 0 S) ∧
    IntegrableOn (MaterialReceiverExpandingEquation.comparison q L te n Ω μ φ) (Icc 0 S) := by
  let τ:=tau q L n
  let t:=time te τ
  let T:=t S
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  have hτ:0<τ:=tau_pos q L n
  have hT:0≤T:=add_nonneg hte (mul_nonneg hτ.le hS)
  have ht:MapsTo t (Icc (0:ℝ) S) (Icc 0 T):=fun _ hs=>
    ⟨add_nonneg hte (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have htc:Continuous t:=by change Continuous (time te τ);unfold time;fun_prop
  obtain ⟨rows,closed,_⟩:=BootstrapNativeParameterJets.on_chart hg hL hscale hu hδ ⟨hT,hend⟩ hc hΦ
  have sampled (mode:Fin 2):ContinuousOn (fun s=>(sampledUpper q L (t s) N n (μ mode) (φ mode)).2.1) (Icc (0:ℝ) S):=by
    have hflow:=on_unit h hg.1 mode
    have hf:=centered_spacetime (S:=S) (hc.resolve_left (by decide)).1.le hte
      (hend.trans hg.2.2.choose_spec.2.1.1.2) hflow.1 hflow.2.1
      (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
      (μ mode) (initial h mode) (fun j i=>(hflow.2.2 j i).1)
      (fun j _ i=>⟨(disk_properties h mode j i).1 1,(disk_properties h mode j i).1 ⊤,
        Eventually.of_forall (disk_properties h mode j i).2.1,(disk_properties h mode j i).2.2.1,
        (disk_properties h mode j i).2.2.2,(hflow.2.2 j i).2.1⟩)
    have hp:=((closed (Fin.last n)).1 mode).2.comp htc.continuousOn ht
    have hr (s:ℝ) (hs:s∈Icc (0:ℝ) S):=(rows (Fin.last n) _ (ht hs) mode).2
    have hproj:=shape_continuous (H:=fun s=>centeredField q L (t s) N n (μ mode))
      hp (fun s hs=>(hr s hs).1) (fun s hs=>(hr s hs).2.1) hf
    exact hproj.snd.fst.congr (fun s hs=>congrArg (fun z:ℝ×ℝ×ℝ=>z.2.1)
      (actual_sampling (N:=N) (rows (Fin.last n)) _ (ht hs) mode).2.symm)
  have hUpper:= (sampled 1).sub (sampled 0)
  have ho:=normalized_shift hg.2.1 hK
  have hF:ContinuousOn (ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n)
      (MaterialReceiverSectionPhase.relative (μ 1) n te θ (φ 0))) (Icc (0:ℝ) S):=
    (ReceiverCoefficient.continuousOn_actualForcing ho.1 (timeRatio_pos q L n)
      (fun v hv=>(ho.2.1 v hv).2) _).mono (fun _ hs=>hs.1)
  have hInner:=hUpper.sub (hF.const_mul (epsilon q L n))
  have hBoth:=(BootstrapReceiverEquation.on_prefix hg hL hscale hK hu hδ hte hS hend hc hΦ θ).2.2.2.1
  exact ⟨hUpper,hInner,(hBoth.sub (hInner.integrableOn_compact isCompact_Icc)).congr
    (Eventually.of_forall fun _=>add_sub_cancel_right _ _)⟩

end EulerLean.Patch.BootstrapUpperSamplingContinuity
