import EulerLean.Patch.BootstrapDirectionalUpper
import EulerLean.Patch.BootstrapMeasuredOutgoingSection
import EulerLean.Patch.Proposition52

/-! Proposition 5.2 at the intrinsic scattering coordinate of the actual
outgoing centroids. The allowance for the shape error is arbitrary and
precedes the common scale, all cutoffs and all stopped histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapAdjacentLine SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapMeasuredOutgoingSection

namespace Proposition52Measured
variable {q L H:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
variable {r:Reference} {h:Pair q L N hq}

def At (hg:Regime C B r h H) (k:ℕ) (tin S A δout:ℝ) : Prop :=
  let n:=k+1
  let τ:=tau q L k
  let ρ:=timeRatio q L k
  let s₀:=tin/τ
  let e:=turn h n tin
  let θ:=angle h n tin
  let ζ:=error h r n tin e
  let E:=ζ+(eta q L n)^2
  Near r (centered h 1 n tin) (hg.2.2.choose n*r.baseDirection) δout ∧
    BootstrapOutgoingPairEntry.measured h n tin (referenceState r e)=ζ ∧
    (∀j∈Finset.Ico (n+1) (N+1),∃te∈Icc (0:ℝ) tin,
      outgoing q L N j H C.hStar C.Rout (tags h)=some te ∧
        ∀t∈Icc tin H,inStage q L N j H C.hStar C.Rout (tags h) 1 .pair t) ∧
    ∀s∈Icc (0:ℝ) S,let t:=time tin τ s
      let m:=fun b=>mean h b k t
      let radius:=r.Cstar*d q L k
      t=τ*(s₀+s) ∧ time tin (tau q L n) (s/ρ)=t ∧
      BootstrapUpperGradientDifference.Expansion h r k t s₀ s θ E A (m 1) (m 0) ∧
      (∀XT∈Metric.closedBall (m 1) radius,∀XQ∈Metric.closedBall (m 0) radius,
        BootstrapUpperGradientDifference.Expansion h r k t s₀ s θ E A XT XQ) ∧
      ∀X∈Metric.closedBall (reference h 1 t+(R L k:Plane)) (2*C.δloc*R L k),
        BootstrapAdjacentMomentOrigin.Change h C r k tin (s/ρ) X

end Proposition52Measured

/-- Proposition 5.2 for the actual outgoing direction and shape error of the measured donor,
with zero initial physical impulses for the prescribed disks in both histories. -/
theorem proposition_5_2_measured_of_zero {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference}
    (hr:r.valid C) (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,∀δout>(0:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H:ℝ},
      (hg:Regime C B r h H) → BootstrapDonorImpulse.InitiallyZero h → Proposition52.Impulses h C r H ∧
      ∀k<N,∀{tin S:ℝ},outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
        0≤S → tin+tau q L k*S≤H → Proposition52Measured.At hg k tin S A δout := by
  have h16:16≤C.Kout:=by linarith only [hK]
  have hCstar:0<r.Cstar:=hr.2.2.2.2.1
  obtain ⟨A,hA,za,hza,hupper⟩:=BootstrapDirectionalUpper.exists_bound_of_zero h3 C hr.1 h16 hU hδ hArc hcone
    r r.Cstar hCstar.le
  obtain ⟨_,_,zb,hzb,hbase⟩:=proposition_5_2_of_zero h3 C hr.1 h16 hU hδ hArc hcone r
  refine ⟨A,hA,?_⟩
  intro B δout hδout
  let loc:=BootstrapOutgoingEntryLocalization.eventually_all_entries h3 hr B hU hδ hArc hcone (half_pos hzb)
  filter_upwards [hupper,hbase,loc,at_outgoing h3 hr B hU hδ hArc hcone hK hza,
    at_outgoing h3 hr B hU hδ hArc hcone hK hδout] with L hu hb hl hs hd
  intro N hq h H hg hzero
  have hbase:=hb hg hzero
  refine ⟨hbase.1,?_⟩
  intro k hk tin S hout hS hend
  let n:=k+1
  let e:=turn h n tin
  let p:=hg.2.2.choose
  have hm:Matched C r h H p:=hg.2.2.choose_spec.1
  have hadd:=hd hg hk hout p hm
  have herr:error h r n tin e<za:=(hs hg hk hout p hm).2.2.2.2.2
  have hmatched:BootstrapAdjacentGrowth.error hg n tin≤zb:=by
    have hclose:=hl hg hk hout p hm
    exact (discrepancy_le _ _).trans (by linarith only [hclose])
  have base:=hbase.2 k hk hout hmatched hS hend
  let τ:=tau q L k
  let τD:=tau q L n
  let ρ:=timeRatio q L k
  have hτ:0<τ:=tau_pos q L k
  have hτD:0<τD:=tau_pos q L n
  have hρ:0<ρ:=timeRatio_pos q L k
  have htime (s:ℝ):time tin τD (s/ρ)=time tin τ s:=by
    change tin+τD*(s/(τD/τ))=tin+τ*s
    field_simp
  have hGrad:=hu hg hzero hk hout (div_nonneg hS hρ.le) ((htime S).le.trans hend) e herr.le
  have hangle:Complex.arg (e:Plane)=angle h n tin:=congrArg Complex.arg hadd.2.1
  refine ⟨hadd,BootstrapOutgoingPairEntry.measured_eq hg hk hout _,base.1,?_⟩
  intro s hs
  have hh:=hGrad (s/ρ) ⟨div_nonneg hs.1 hρ.le,div_le_div_of_nonneg_right hs.2 hρ.le⟩
  dsimp only at hh
  rw [htime,mul_div_cancel₀ _ hρ.ne',hangle] at hh
  have hb:=base.2 s hs
  have hball:0≤r.Cstar*d q L k:=mul_nonneg hCstar.le (d_pos q L k).le
  exact ⟨hb.1,hb.2.1,hh _ (Metric.mem_closedBall_self hball) _ (Metric.mem_closedBall_self hball),
    hh,hb.2.2.2.2⟩

theorem proposition_5_2_measured {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference}
    (hr:r.valid C) (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (hArc:C.δarc≤1/128) (hcone:4≤C.c₀*C.Kout) :
    ∃A≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,∀δout>(0:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {H P ψ:ℝ} {w:VortexState},
      (hg:Regime C B r h H) → Prepared h P w ψ → Proposition52.Impulses h C r H ∧
      ∀k<N,∀{tin S:ℝ},outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin →
        0≤S → tin+tau q L k*S≤H → Proposition52Measured.At hg k tin S A δout := by
  obtain ⟨A,hA,hall⟩:=proposition_5_2_measured_of_zero h3 hr hK hU hδ hArc hcone
  refine ⟨A,hA,?_⟩
  intro B δout hδout
  filter_upwards [hall B δout hδout] with L applied
  intro N hq h H P ψ w hg hp
  exact applied hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp)

end EulerLean.Patch
