import EulerLean.Patch.BootstrapPairConeNeighborhood
import EulerLean.Patch.BootstrapNativePairEntry
import EulerLean.Patch.Lemma42Definition41
import EulerLean.Patch.BootstrapOutgoingPairGeometry

/-! Ordinary outgoing restart in Proposition 4.6. The incoming strict
arc carrier and cap initialize the pair geometry. The compact arc
offset is strictly below the new pair allowance at the same original age. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapOutgoingPairNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair
open BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapStageNeighborhood
open BootstrapStaticCompatibility HierarchySourceCurrentWeightedDefectC1
open scoped Topology

private theorem offset_scale {q L M:ℝ} (h3:3≤q) (hL:0<L) (hM:0<M) (n:ℕ):
    2*M*(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)<
    2*M*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q):=by
  have hH : Scales.h L<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hL)
  have hR : R L n≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (sq_nonneg _))
  have hA:=Real.rpow_lt_rpow_of_exponent_gt (h_pos L) hH
    (show 2*beta q-1<beta q+1 by linarith only [beta_lt_two h3])
  have hB:=Real.rpow_le_rpow_of_exponent_ge (R_pos L n) hR
    (show 4*alpha q≤5*alpha q by linarith only [alpha_pos h3])
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hA (by positivity)) (Real.rpow_pos_of_pos (R_pos L n) _)).trans_le
    (mul_le_mul_of_nonneg_left hB (mul_nonneg (mul_pos (by norm_num) hM).le (Real.rpow_pos_of_pos (h_pos L) _).le))

theorem eventually_right {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hv:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (hε:C.ε₀≤1)
    (hcs:C.cstar≤1/8) (hcap:C.Carc≤C.Cpair):
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ}{hq:1<q}{h:Pair q L N hq}{H tout:ℝ},
    Regime C B r h H → ArcOutput C r h H → n<N →
    outgoing q L N n H C.hStar C.Rout (tags h)=some tout → tout<1 →
    ∀turn:ℕ→Circle,Matched C r h H turn →
    ∃U∈Ioc tout (1:ℝ),∀t∈Icc tout U,
      Patches C h 1 n .pair (pairRadius h n tout*d q L n) t ∧
      PairBounds C h (turn n*r.baseDirection) n tout t ∧
      BootstrapPairConeNeighborhood.Bounds C h n (turn n*r.baseDirection) tout t ∧
      ‖offset q L n (tags h 1) t‖<2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q):=by
  filter_upwards [BootstrapOutgoingEntryMargins.eventually_actual h3 hv B hU hδ ha hk hK hε,
    eventually_gt_atTop (0:ℝ)] with L margin hL
  intro N n hq h H tout hg arc hn hit hEnd turn hm
  have ht:=BootstrapOutgoingPairGeometry.entry_mem hg hn.le hit
  have ht1:tout∈Icc (0:ℝ) 1:=⟨ht.1,hEnd.le⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hCp,_,_,hχ,_,_,hc₀,hC₀,hεpos⟩:=hv.1
  have hst:=BootstrapNativePairEntry.outgoing_arc hg hn hit
  obtain ⟨ts,_,hp,_,hpatch,_⟩:=arc tout ht n hst
  have geo:=hg.2.2.choose_spec.2.1
  have entry:=(Lemma42Definition41.entry h3 hv ha hg.2.2.choose_spec.1 geo).2 n hn.le tout hit
  have hd:=d_pos q L n
  have hmin:15*d q L n/16≤min ‖GeneralPairs.d₁ (centers h 1 n tout)‖ ‖GeneralPairs.d₂ (centers h 1 n tout)‖:=
    le_min entry.1.1 entry.2.1
  have hlen:15/1024≤pairRadius h n tout:=by
    unfold pairRadius
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [hmin]
  have hc:(C.cstar/64)*d q L n≤pairRadius h n tout*d q L n:=
    mul_le_mul_of_nonneg_right (by linarith only [hcs,hlen]) hd.le
  have nearP:=patches_near hg hL.le 1 hn.le ht .pair hCp (fun i=>⟨(hpatch i).1.trans hcap,
    (hpatch i).2.trans (Metric.ball_subset_ball hc)⟩)
  have nearCone:=BootstrapPairConeNeighborhood.near_entry h h3 C hv.1 (turn n*r.baseDirection) ht1
    (margin hg hn.le hit turn hm).1
  have hof:‖offset q L n (tags h 1) tout‖<
      2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q):=
    ((geo.2.2 1 n hn.le tout ht).2.2.2.2.2.1 hst ts hp).2.2.trans_lt (offset_scale h3 hL hχ n)
  have nearOff:∀ᶠt in 𝓝[Icc (0:ℝ) 1] tout,‖offset q L n (tags h 1) t‖<
      2*C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q):=
    ((BootstrapFiniteSections.axes_continuous h h3 1 n).snd.norm tout ht1).eventually_lt continuousWithinAt_const hof
  obtain ⟨U,hU,all⟩:=right_interval ht.1 hEnd (nearP.and (nearCone.and nearOff))
  refine ⟨U,hU,?_⟩
  intro t htU
  obtain ⟨hP,hC,hO⟩:=all t htU
  refine ⟨hP,?_,hC,hO⟩
  let len:=C.Kout*d q L n+Gamma q L n/d q L n*(t-tout)
  let y:=GeneralPairs.q (centers h 1 n t)
  let e:=(turn n*r.baseDirection:Circle)
  have hlen0:0<len:=add_pos_of_pos_of_nonneg (mul_pos hv.1.2.2.2.2.2.2.1 hd)
    (mul_nonneg (div_nonneg (Gamma_pos q L n).le hd.le) (sub_nonneg.mpr htU.1))
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=hC
  have h₁':2*C.c₀*len< inner ℝ y (e:Plane):=h₁
  have hy:0< inner ℝ y (e:Plane):=(mul_pos (mul_pos (by norm_num) hc₀) hlen0).trans h₁'
  refine ⟨(mul_le_mul_of_nonneg_right (by linarith only [hc₀] : C.c₀≤2*C.c₀) hlen0.le).trans h₁.le,
    h₂.le.trans (mul_le_mul_of_nonneg_right (half_le_self hC₀.le) hlen0.le),
    h₃.le.trans (mul_le_mul_of_nonneg_right (half_le_self hεpos.le) hy.le),
    h₄.le.trans (mul_le_mul_of_nonneg_right (half_le_self hεpos.le) hd.le),
    h₅.le.trans (mul_le_mul_of_nonneg_right (half_le_self hεpos.le) hd.le),hO.le⟩

end EulerLean.Patch.BootstrapOutgoingPairNeighborhood
