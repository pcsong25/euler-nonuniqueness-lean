import EulerLean.Patch.BootstrapReceiverEquation
import EulerLean.Patch.BootstrapOutgoingPairGeometry
import EulerLean.Patch.StoppedWeightedReceiverCrossing

/-! The original rotating donor and the stored phases determine the signed
forcing. The integrating factor retains the physical entrance discrepancy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverNativeSystem
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapOutgoingPairReference SourceNormalizationJetsC1
open BootstrapChartMaterial BootstrapReceiverEquation CurrentWeightedDifferenceIntegral
open scoped Topology

def Weighted {q L : ℝ} {N : ℕ} {hq : 1<q} (h : Pair q L N hq) (r : Reference)
    (n : ℕ) (te S θ : ℝ) (Φ : Phases n) : Prop :=
  let μ := canonicalTags h
  let φ := Φ (Fin.last n)
  let u := normalizedShift r
  let ψ := MaterialReceiverSectionPhase.relative (μ 1) n te θ (φ 0)
  let f := ReceiverCoefficient.actualForcing u (timeRatio q L n) ψ
  let R := fun v => MaterialReceiverExpandingEquation.comparison q L te n
    (fun mode=>(h.evolution mode).vorticity) μ φ v+ActualReceiverInnerForcing.inner q L te N n μ φ u θ (φ 0) v
  let w := weight (nativeRate h n te)
  ContinuousOn w (Icc (0:ℝ) S) ∧ IntegrableOn (fun v=>w v*f v) (Icc 0 S) ∧
    IntegrableOn (fun v=>w v*R v) (Icc 0 S) ∧
    ∀ s∈Icc (0:ℝ) S, w s * physical h n te s = physical h n te 0+
      epsilon q L n*(∫ v in 0..s,w v*f v)+(∫ v in 0..s,w v*R v)

theorem integrate {q L te S θ : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
    {r : Reference} {Φ : Phases n} (hS : 0≤S) (he : Equation h r n te S θ Φ) :
    Weighted h r n te S θ Φ := by
  let μ := canonicalTags h
  let φ := Φ (Fin.last n)
  let u := normalizedShift r
  let ε := epsilon q L n
  let f := ReceiverCoefficient.actualForcing u (timeRatio q L n)
    (MaterialReceiverSectionPhase.relative (μ 1) n te θ (φ 0))
  let R := fun v => MaterialReceiverExpandingEquation.comparison q L te n
    (fun mode=>(h.evolution mode).vorticity) μ φ v+ActualReceiverInnerForcing.inner q L te N n μ φ u θ (φ 0) v
  let w := weight (nativeRate h n te)
  obtain ⟨hac,ha,hf,hR,hd,_⟩ := he
  have hforce : IntegrableOn (fun v=>ε*f v+R v) (Icc (0:ℝ) S) := (hf.const_mul ε).add hR
  obtain ⟨hw,_,hv⟩ := StoppedWeightedReceiverCrossing.weighted_identity hS hac
    (ha.integrableOn_compact isCompact_Icc) hforce ((hd S ⟨hS,le_rfl⟩).mono (fun _ h'=>by
      simpa only [add_assoc] using h'))
  have hwf : IntegrableOn (fun v=>w v*f v) (Icc (0:ℝ) S) := hf.continuousOn_mul hw isCompact_Icc
  have hwr : IntegrableOn (fun v=>w v*R v) (Icc (0:ℝ) S) := hR.continuousOn_mul hw isCompact_Icc
  refine ⟨hw,hwf,hwr,?_⟩
  intro s hs
  have sub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  have hif := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hwf.mono_set sub)
  have hir := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hwr.mono_set sub)
  have split : (fun v=>w v*(ε*f v+R v))=(fun v=>ε*(w v*f v)+w v*R v) :=
    funext fun v=>by ring
  change w s*physical h n te s=physical h n te 0+ε*(∫ v in 0..s,w v*f v)+(∫ v in 0..s,w v*R v)
  rw [hv s hs,split,intervalIntegral.integral_add (hif.const_mul ε) hir,intervalIntegral.integral_const_mul,add_assoc]

/-- A single matched rotation family and one phase and graph family for
each receiver work on every available prefix, including the entrance. -/
theorem eventually_on_regime {q : ℝ} (h3 : 3≤q) (C : BootstrapRegimeGeometry.Constants)
    (hC : C.positive) (hK : 16≤C.Kout) (hU : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) :
    ∀ᶠ L:ℝ in atTop, ∀ {N : ℕ} {hq : 1<q} {h : Pair q L N hq} {H : ℝ}
      {B : BootstrapRegimeComparison.Constants} {r : Reference}, Regime C B r h H →
      ∃ turn : ℕ→Circle, Matched C r h H turn ∧ Geometry C h H r.orbit (fun j=>turn j*r.baseDirection) ∧
      ∀ n<N, ∃ (Φ : Phases n) (G : Graphs n), ∀ te S,
        outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
        let T := time te (tau q L n) S
        T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
        let e := turn (n+1)*r.baseDirection
        let θ := Complex.arg (e:Plane)
        At C B h n Φ G te T ∧ Circle.exp θ=e ∧ Equation h r n te S θ Φ ∧ Weighted h r n te S θ Φ ∧
        ∀ s∈Icc (0:ℝ) S,
          let p := fun mode=>ActualReceiverShapeBounds.state q L n (canonicalTags h mode) (time te (tau q L n) s)
          lambda/2 ≤ nativeRate h n te s ∧ lambda/2 ≤ SourceStableRateDifference.stableRate (p 1) (p 0) := by
  filter_upwards [BootstrapComparisonRateFloor.eventually_rates h3 C hC hU hδ,eventually_scale_admissible h3] with L hr hscale
  intro N hq h H B r hg
  obtain ⟨turn,hm,geo,hcomp⟩ := hg.2.2
  refine ⟨turn,hm,geo,?_⟩
  intro n hn
  obtain ⟨Φ,G,huse⟩ := hcomp.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te S hit hS
  dsimp only
  intro htH hc
  have he := BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hit
  have hτ := (tau_pos q L n).le
  have hte : te≤time te (tau q L n) S := le_add_of_nonneg_right (mul_nonneg hτ hS)
  have hA := huse te _ ⟨he.1.trans hte,htH⟩ ⟨hn,hit,hte,hc⟩
  let e := turn (n+1)*r.baseDirection
  let θ := Complex.arg (e:Plane)
  have hEq := on_prefix hg hscale.1 hscale.2 hK hU hδ he.1 hS htH hc hA.1 θ
  refine ⟨hA,Circle.exp_arg e,hEq,integrate hS hEq,?_⟩
  intro s hs
  have hst : time te (tau q L n) s ≤ time te (tau q L n) S :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)
  exact hr hg ⟨add_nonneg he.1 (mul_nonneg hτ hs.1),hst.trans htH⟩
    (BootstrapCoarserCharts.charts_on_prefix hc le_rfl hst 1)

end EulerLean.Patch.BootstrapReceiverNativeSystem
