import EulerLean.Patch.BootstrapPairConeNeighborhood
import EulerLean.Patch.BootstrapInitialGeometry

/-! The finest triggered level starts in its separated-pair stage at
physical zero. Both actual dipoles, the fixed outgoing direction, the
original patch quantity and its material support persist together. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapInitialPairNeighborhood
open Set Filter Euler Vortex Scales CorrectedEnergyStatic BootstrapRegimeGeometry BootstrapFinitePair
open Definition41 BootstrapSectionTimes BootstrapStageNeighborhood HierarchySourceCurrentWeightedDefectC1
open scoped Topology

theorem eventually_finest {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (hε:C.ε₀≤1) (hpair:1≤C.Cpair):
    ∀ᶠL:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq} {turn:ℕ→Circle},
    Regime C B r h 0 → Matched C r h 0 turn →
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] 0,Patches C h 1 N .pair (pairRadius h N 0*d q L N) t ∧
      PairBounds C h (turn N*r.baseDirection) N 0 t:=by
  filter_upwards [BootstrapOutgoingEntryMargins.eventually_actual h3 hr B hu hd ha hk hK hε,
    SourceEtaSmall.eventually_all_small h3 zero_lt_one,eventually_ge_atTop (0:ℝ)] with L margin small hL
  intro N hq h turn reg matched
  have pos:=hr.1
  obtain ⟨_,_,_,_,_,_,hKpos,_,_,_,hCp,_,_,hχ,_,_,hc₀,hC₀,he₀⟩:=pos
  have unit:(0:ℝ)∈Icc 0 1:=⟨le_rfl,zero_le_one⟩
  have at0:(0:ℝ)∈Icc 0 0:=⟨le_rfl,le_rfl⟩
  have top:=top_pair (q:=q) (L:=L) (H:=0) (hStar:=C.hStar) (Rout:=C.Rout) N (tags h) (le_refl (0:ℝ))
  have geo:=reg.2.2.choose_spec.2.1
  have core:=((geo.2.2 1 N le_rfl 0 at0).2.2.2.2.2.2 top.2.2.1 0 top.2.1).2
  have patches:=patches_near reg hL 1 le_rfl at0 .pair hCp (fun i=>⟨by simpa only [zero_div,Constants.patchAllowance] using
    (BootstrapInitialPatches.quantity h 1 N i (small.2 N).2.2.le).trans hpair,core i⟩)
  have cone:=BootstrapPairConeNeighborhood.near_entry h h3 C hr.1 (turn N*r.baseDirection) unit
    (margin reg le_rfl top.2.1 turn matched).1
  let x:=2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L N)^(4*alpha q)
  have atOffset:‖offset q L N (tags h 1) 0‖<x:=by
    rw [BootstrapPairImpulseGeometry.finest_offset h3 matched,norm_zero]
    dsimp only [x]
    positivity [h_pos L,R_pos L N]
  have off:=((BootstrapFiniteSections.axes_continuous h h3 1 N).snd.norm 0 unit).eventually_lt continuousWithinAt_const atOffset
  filter_upwards [cone,patches,off,self_mem_nhdsWithin] with t c p z time
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=c
  let y:=GeneralPairs.q (centers h 1 N t)
  let e:=turn N*r.baseDirection
  let len:=C.Kout*d q L N+Gamma q L N/d q L N*(t-0)
  have hdpos:=d_pos q L N
  have hlen:0<len:=add_pos_of_pos_of_nonneg (mul_pos hKpos hdpos)
    (mul_nonneg (div_nonneg (Gamma_pos q L N).le hdpos.le) (sub_nonneg.mpr time.1))
  have h₁':2*C.c₀*len< inner ℝ y (e:Plane):=h₁
  have hy:0< inner ℝ y (e:Plane):=(mul_pos (mul_pos (by norm_num) hc₀) hlen).trans h₁'
  exact ⟨p,(mul_le_mul_of_nonneg_right (by linarith only [hc₀]:C.c₀≤2*C.c₀) hlen.le).trans h₁.le,
    h₂.le.trans (mul_le_mul_of_nonneg_right (half_le_self hC₀.le) hlen.le),
    h₃.le.trans (mul_le_mul_of_nonneg_right (half_le_self he₀.le) hy.le),
    h₄.le.trans (mul_le_mul_of_nonneg_right (half_le_self he₀.le) hdpos.le),
    h₅.le.trans (mul_le_mul_of_nonneg_right (half_le_self he₀.le) hdpos.le),z.le⟩

end EulerLean.Patch.BootstrapInitialPairNeighborhood
