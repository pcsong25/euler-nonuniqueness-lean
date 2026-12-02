import EulerLean.Patch.BootstrapReceiverSignedRows
import EulerLean.Patch.BootstrapMeasuredReceiverSystem

/-! Proposition 5.5 on the common stopped interval. Both physical histories use their
actual fields, independent initial rotations and original elapsed age. The donor's measured
scattering coordinate fixes the signed forcing at every real lift. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapChartMaterial SourceNormalizationJetsC1 BootstrapScatteringDirection
open BootstrapReceiverEquation BootstrapReceiverNativeSystem BootstrapTriangularIntegrals BootstrapReceiverSignedRows
open HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral BootstrapAdjacentLine
namespace Proposition55

def Rows {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (r:Reference) (B:BootstrapRegimeComparison.Constants)
    (Mc Mr Ccol:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te S:ℝ) : Prop :=
  let d:=turn h (n+1) te
  let μ:=canonicalTags h
  let line:=mean h 1 n te-mean h 1 (n+1) te
  let φQ:=Φ (Fin.last n) 0
  (∀θ:ℝ,Circle.exp θ=d → (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
    MaterialReceiverSectionPhase.relative (μ 1) n te θ φQ=θ+φQ te+Real.pi/4-2*Complex.arg line ∧
    Equation h r n te S θ Φ ∧ Weighted h r n te S θ Φ) ∧
  Coordinates h Ccol n te S Φ ∧
  (∀s∈Icc (0:ℝ) S,lambda/2≤nativeRate h n te s ∧ lambda/2≤ -stableCoefficient q L te n μ Φ s) ∧
  ∀s∈Ioo (0:ℝ) S,Jets h n te s Φ ∧ BootstrapPhysicalComparison.Estimate h B Mc n Φ G te s ∧
    BootstrapReceiverTriangularBounds.Auxiliary h B Mr n Φ G te s ∧ Printed h B Mc Mr n Φ G te s

/-- The signed laws and true residual estimates for any already retained phases and graphs. -/
theorem on_paths_ordered {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      C.cstar=1/8 → 1024≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∃Mc≥(1:ℝ),∃Mr≥(1:ℝ),∃Ccol≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,B.admissible →
      B.κ=κ → B.Λ=K.Λ → ∀ᶠ L:ℝ in atTop,
      ∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) → Rows h r B Mc Mr Ccol n Φ G te S := by
  dsimp only
  intro q h3 C r hr hcs hK hu hδ ha hk
  obtain ⟨Mc,hMc,Mr,hMr,price⟩:=BootstrapReceiverTriangularBounds.eventually_on_charts_ordered hκ hκmax h3 C r hr
    hcs hu hδ ha hk
  obtain ⟨Ccol,hCol,coordinates⟩:=BootstrapTriangularIntegrals.on_prefix
  have h16:16≤C.Kout:=by linarith only [hK]
  refine ⟨Mc,hMc,Mr,hMr,Ccol,hCol,?_⟩
  intro B hB hκeq hΛ
  filter_upwards [price B hB hκeq hΛ,BootstrapComparisonRateFloor.eventually_rates h3 C hr.1 hu hδ,
    BootstrapMeasuredOutgoingSection.at_outgoing h3 hr B hu hδ ha hk hK zero_lt_one,
    eventually_scale_admissible h3] with L price floor hit hl
  intro N n hq h H te S Φ G hg hz hn hd hS hend hc hats
  let τ:=tau q L n
  let t:=time te τ
  let T:=t S
  let μ:=canonicalTags h
  have hτ:0<τ:=tau_pos q L n
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd
  have heq:=(hit hg (Nat.succ_le_of_lt hn) hd hg.2.2.choose hg.2.2.choose_spec.1).2.1
  have hAt:=hats S ⟨hS,le_rfl⟩
  have hT:T∈Icc (0:ℝ) H:=⟨add_nonneg he.1 (mul_nonneg hτ.le hS),hend⟩
  have ht {s:ℝ} (hs:s∈Icc (0:ℝ) S):t s∈Icc te T:=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have hH {s:ℝ} (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) H:=⟨he.1.trans (ht hs).1,(ht hs).2.trans hend⟩
  have hEq (θ:ℝ):Equation h r n te S θ Φ:=BootstrapReceiverEquation.on_prefix hg hl.1 hl.2 h16 hu hδ he.1 hS hend hc hAt.1 θ
  have hCoords:=coordinates hg hl.1 hl.2 hu hδ he.1 hS hend hc hAt.1
  refine ⟨?_,hCoords,?_,?_⟩
  · intro θ hθ
    refine ⟨(congrArg Subtype.val hθ).trans heq,?_,hEq θ,integrate hS (hEq θ)⟩
    rw [MaterialReceiverSectionPhase.relative,BootstrapMeasuredReceiverSystem.true_line]
  · intro s hs
    have charts:=BootstrapCoarserCharts.charts_on_prefix hc le_rfl (ht hs).2
    have hh:=floor hg (hH hs) (charts 1)
    refine ⟨hh.1,?_⟩
    let p:=fun b=>actualParameters q L (μ b) n (Φ (Fin.last n) b) (t s)
    have ht1:(t s)∈Icc (0:ℝ) 1:=⟨(hH hs).1,(hH hs).2.trans hg.2.2.choose_spec.2.1.1.2⟩
    have hp (b:Fin 2):(p b).1=ActualReceiverShapeBounds.state q L n (μ b) (t s):=by
      rw [show p b=actualParameters q L (tags h b) n (Φ (Fin.last n) b) (t s) from
        BootstrapCoarserParameterFlow.parameters_eq h h3 ht1 b n _]
      exact (canonical_shape_parameters h h3 b n (Φ (Fin.last n) b) ht1
        ((hg.2.2.choose_spec.2.1.2.2 b n hn.le _ (hH hs)).2.2.2.2.1 (charts b)).1).symm
    change lambda/2≤ - -SourceStableRateDifference.stableRate (p 1).1 (p 0).1
    rw [neg_neg,hp 1,hp 0]
    exact hh.2
  · intro s hs
    have htime:t s∈Ioo (0:ℝ) T:=⟨add_pos_of_nonneg_of_pos he.1 (mul_pos hτ hs.1),
      add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)⟩
    have bound:=price hg hz hT hc hAt.1 te s htime (hAt.2.1 (t s) (ht (Ioo_subset_Icc_self hs)))
    exact ⟨jets (hEq 0) hCoords hs,bound.1,bound.2,printed h3 hl.1 htime.1.le (zero_le_one.trans hMc)
      (zero_le_one.trans hMr) bound.1 bound.2⟩

theorem on_paths {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      ∀B:BootstrapRegimeComparison.Constants,B.admissible → C.cstar=1/8 → 1024≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∃Mc≥(1:ℝ),∃Mr≥(1:ℝ),∃Ccol≥(1:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H te S:ℝ} {Φ:Phases n} {G:Graphs n},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) → Rows h r B Mc Mr Ccol n Φ G te S := by
  dsimp only
  intro q h3 C r hr B hB hcs hK hu hδ ha hk hw hΛ
  obtain ⟨Mc,hMc,Mr,hMr,Ccol,hCol,rows⟩:=on_paths_ordered hκ hκmax h3 C r hr hcs hK hu hδ ha hk
  exact ⟨Mc,hMc,Mr,hMr,Ccol,hCol,rows B hB hw hΛ⟩

end Proposition55

/-- Proposition 5.5, using the same physical phase and graph paths for all donor hits and
every closed receiver prefix. The measured angle can be replaced by any of its real lifts. -/
theorem proposition_5_5 {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    let K:=BootstrapCommonGraphs.selected hκ hκmax
    ∀{q:ℝ},3≤q → ∀(C:BootstrapRegimeGeometry.Constants) (r:Reference),r.valid C →
      ∀B:BootstrapRegimeComparison.Constants,B.admissible → C.cstar=1/8 → 1024≤C.Kout →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout → B.κ=κ → B.Λ=K.Λ →
      ∃Mc≥(1:ℝ),∃Mr≥(1:ℝ),∃Ccol≥(1:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
      ∀n<N,∃(Φ:Phases n) (G:Graphs n),∀te S,
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S →
      let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) ∧
        Proposition55.Rows h r B Mc Mr Ccol n Φ G te S := by
  dsimp only
  intro q h3 C r hr B hB hcs hK hu hδ ha hk hκeq hΛ
  obtain ⟨Mc,hMc,Mr,hMr,Ccol,hCol,rows⟩:=Proposition55.on_paths hκ hκmax h3 C r hr B hB hcs hK hu hδ ha hk hκeq hΛ
  refine ⟨Mc,hMc,Mr,hMr,Ccol,hCol,?_⟩
  filter_upwards [rows] with L rows
  intro N hq h H hg hz n hn
  obtain ⟨Φ,G,huse⟩:=hg.2.2.choose_spec.2.2.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te S hd hS hend hc
  have he:=(BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hd).1
  have hats (s:ℝ) (hs:s∈Icc (0:ℝ) S):At C B h n Φ G te (time te (tau q L n) s):=by
    have hτ:0≤tau q L n:=(tau_pos q L n).le
    have hstart:te≤time te (tau q L n) s:=le_add_of_nonneg_right (mul_nonneg hτ hs.1)
    have hstop:time te (tau q L n) s≤time te (tau q L n) S:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ)
    exact huse te _ ⟨he.trans hstart,hstop.trans hend⟩ ⟨hn,hd,hstart,
      BootstrapCoarserCharts.charts_on_prefix hc le_rfl hstop 1⟩
  exact ⟨hats,rows hg hz hn hd hS hend hc hats⟩

end EulerLean.Patch
