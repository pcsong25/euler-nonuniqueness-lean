import EulerLean.Patch.BootstrapPresectionInheritance

/-! At receiver zero the coarser maximum is the supremum on an empty
finite set. At the other end, the finest donor enters at the original
time and matching physical disks give exactly zero inherited difference. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionBoundary
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory BootstrapPresectionIntegral BootstrapReceiverEquation
open HierarchyQuietSelectedLowerCoordinateC1
open scoped Topology

theorem bottom_slope {q L κ Λ te:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (Φ:Phases 0) (G:Graphs 0) :
    CoarseSlope h κ Λ 0 0 Φ G te := by
  intro s hs δ hδ
  filter_upwards [] with u
  simpa [coordinateMaximum] using hδ.le

theorem eventually_bottom {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hcs:C.cstar=1/8)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {tol:ℝ} (htol:0<tol) :
    ∀ᶠ L:ℝ in atTop,∀{H te:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → BootstrapOriginalLowerData.Matching h 0 → 0<N →
      outgoing q L N 1 H C.hStar C.Rout (tags h)=some te → |physical h 0 te 0|/epsilon q L 0≤tol := by
  obtain ⟨_,_,hpre⟩:=BootstrapPresectionInheritance.from_coarse_row (κ:=1/4) (by norm_num) le_rfl
  filter_upwards [hpre h3 hr B hB hcs hu hδ ha hk 0 le_rfl tol htol] with L hL
  intro H te N hq h hg hz hm hn hd
  exact hL hg hz hm hn hd (fun Φ G _ _ _=>bottom_slope h Φ G)

theorem finest_donor {q L H hStar Rout te:ℝ} {n:ℕ} {hq:1<q} {h:Pair q L (n+1) hq}
    (h3:3≤q) (hm:BootstrapOriginalLowerData.Matching h n)
    (hd:outgoing q L (n+1) (n+1) H hStar Rout (tags h)=some te) :
    te=0 ∧ physical h n te 0=0 := by
  have ht:=@top_pair q L H hStar Rout 0 (n+1) (tags h) le_rfl
  have he:=Option.some.inj (hd.symm.trans ht.2.1)
  refine ⟨he,?_⟩
  rw [he]
  exact zero_origin h3 hm

end EulerLean.Patch.BootstrapPresectionBoundary
