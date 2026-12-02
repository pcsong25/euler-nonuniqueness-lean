import EulerLean.Patch.BootstrapPresectionIntegral

/-! The discrepancy inherited at a donor hit. On an ordinary positive-duration
prehistory use its original graph family. A finest hit at physical zero gives
zero directly from equality of the labeled receiver disks. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionInheritance
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory BootstrapPresectionClock
open BootstrapPresectionIntegral BootstrapReceiverEquation
open scoped Topology

theorem from_coarse_row {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q → ∀{C:BootstrapRegimeGeometry.Constants} {r:Reference},r.valid C →
      ∀(B:BootstrapRegimeComparison.Constants),B.admissible → C.cstar=1/8 →
      2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      ∀D≥(0:ℝ),∀tol>(0:ℝ),∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h n → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      (∀(Φ:Phases n) (G:Graphs n),0<te → PhaseData h n Φ te → Data h hκ K n te G →
        CoarseSlope h κ K.Λ D n Φ G te) → |physical h n te 0|/epsilon q L n≤tol := by
  obtain ⟨K,hK,hgraphs⟩:=eventually_histories hκ hκmax
  refine ⟨K,hK,?_⟩
  intro q h3 C r hr B hB hcs hu hδ ha hk D hD tol htol
  obtain ⟨A,hA,hent⟩:=eventually_on_tracks h3 hr (hcs.le.trans (by norm_num)) hu hδ ha hk B hB hκ K hK hD
  filter_upwards [eventually_scale_admissible h3,hgraphs h3 C hr.1 hcs hu hδ ha hk,hent tol htol] with L hl hgph hint
  intro H te N n hq h hg hz hm hn hd hslope
  obtain ⟨ht,hc,_⟩:=schedule hg hl.1 hn hd
  rcases eq_or_lt_of_le ht.1 with he | hp
  · subst te
    rw [zero_origin h3 hm,abs_zero,zero_div]
    exact htol.le
  · obtain ⟨G,hG⟩:=hgph hg hp ht.2 hc
    obtain ⟨Φ,_,hcmp⟩:=hg.2.2.choose_spec.2.2.2 n hn
    have hΦ:PhaseData h n Φ te:=(hcmp te te ht ⟨hn,hd,le_rfl,hc⟩).1
    exact (hint hg hz hm hn hd hΦ hG (hslope Φ G hp hΦ hG)).2.2.2.2.2

end EulerLean.Patch.BootstrapPresectionInheritance
