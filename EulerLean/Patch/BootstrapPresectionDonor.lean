import EulerLean.Patch.BootstrapCoarserSourceWeights
import EulerLean.Patch.BootstrapDonorSections
import EulerLean.Scales.PresectionTailWeights
import EulerLean.Scales.PresectionComparisonClock

/-! Physical source moments before the actual adjacent outgoing section on p. 55.
The adjacent source is compact through the section itself. Its signed impulse
grows from original physical zero on the combined chart and compact-arc history. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPresectionDonor
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchyQuietSelectedNeutralUpperC1
open private integrate from EulerLean.Patch.BootstrapDonorImpulseGrowth
variable {q L H te t : ℝ} {N n : ℕ} {hq : 1<q} {h : Pair q L N hq}
variable {C : Constants} {B : BootstrapRegimeComparison.Constants} {r : Reference}

theorem compact (hg : Regime C B r h H) (hu : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16)
    (ha : C.δarc≤1/128) (hk : 4≤C.c₀*C.Kout) (hn : n≤N)
    (hd : outgoing q L N n H C.hStar C.Rout (tags h)=some te)
    (ht : t∈Icc (0:ℝ) te) (mode : Fin 2) :
    groupedCost (canonicalTags h mode) n t ≤ BootstrapDonorCost.coefficient C r*(d q L n)^2 := by
  have hH : t∈Icc (0:ℝ) H := ⟨ht.1,ht.2.trans (BootstrapOutgoingPairGeometry.entry_mem hg hn hd).2⟩
  have hd2 := sq_nonneg (d q L n)
  obtain ⟨st,hs⟩:=covers (q:=q) (L:=L) (H:=H) (hStar:=C.hStar) (Rout:=C.Rout) hn (tags h) mode ht.1
  cases st with
  | chart =>
    exact (BootstrapDonorCost.chart hg hu hδ ha hk mode hn hH hs).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) hd2)
  | arc =>
    have hm:=hs.1
    subst mode
    exact (BootstrapDonorCost.arc hg ha hk hH hs).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) hd2)
  | pair =>
    obtain ⟨rfl,s,hs,hout⟩:=hs
    have hst : s=t := le_antisymm hs (ht.2.trans_eq (Option.some.inj (hd.symm.trans hout)))
    subst s
    have hp:=BootstrapDonorCost.pair hg ha hk hn hH le_rfl hout
    simp only [sub_self,mul_zero,add_zero] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hd2)

theorem moments (hg : Regime C B r h H) (hz : BootstrapDonorImpulse.InitiallyZero h)
    (hu : 2*C.hStar≤1/16) (hδ : C.δstar≤1/16) (ha : C.δarc≤1/128) (hk : 4≤C.c₀*C.Kout)
    (hl : Real.log 8≤L) (hscale : Real.log 2≤3*alpha q*L) (hn : n+1≤N)
    (hd : outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te)
    (ht : t∈Icc (0:ℝ) te) (mode : Fin 2) :
    let j:=n+1
    let μ:=canonicalTags h mode
    let CI:=BootstrapDonorTails.impulseCoefficient C r
    let CB:=BootstrapDonorCost.coefficient C r
    groupedCost μ j t ≤ CB*(d q L j)^2 ∧
    ‖impulse q L μ j t‖ ≤ CI*Scales.h L^beta q*R L n^(nu q-3)*(Gamma q L j*(d q L j)^2*t) ∧
    ∀k∈Finset.Ico (n+2) (N+1),groupedCost μ k t≤CB*((d q L k)^2+Gamma q L k*t) ∧
      ‖impulse q L μ k t‖≤CI*Scales.h L^beta q*R L (k-1)^(nu q-3)*
        (Gamma q L k*(d q L k)^2*t+(Gamma q L k)^2*t^2) := by
  let CB:=BootstrapDonorCost.coefficient C r
  have htH : t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans (BootstrapOutgoingPairGeometry.entry_mem hg hn hd).2⟩
  have hi:=integrate hg hz hl hscale mode hn htH (D:=CB*(d q L (n+1))^2)
    (mul_nonneg (BootstrapDonorCost.coefficient_pos C r).le (sq_nonneg _))
    (fun s hs=>compact hg hu hδ ha hk hn hd ⟨hs.1,hs.2.trans ht.2⟩ mode)
  dsimp only
  refine ⟨compact hg hu hδ ha hk hn hd ht mode,hi.trans_eq ?_,?_⟩
  · dsimp only [BootstrapDonorTails.impulseCoefficient,BootstrapDonorImpulse.hessian,CB,Nat.add_one_sub_one]
    ring
  · intro k hmem
    have hkn:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hmem).2
    exact ⟨BootstrapDonorCost.all hg hu hδ ha hk mode hkn htH,
      (BootstrapDonorImpulse.growth_of_zero hg hz hu hδ ha hk hl hscale mode hkn htH).trans_eq
        (by dsimp only [BootstrapDonorTails.impulseCoefficient,BootstrapDonorImpulse.hessian];ring)⟩

end EulerLean.Patch.BootstrapPresectionDonor
