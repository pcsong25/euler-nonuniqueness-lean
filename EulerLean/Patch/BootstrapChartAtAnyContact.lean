import EulerLean.Patch.BootstrapChartBoundaryRows

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapChartAtAnyContact
open Set Filter Euler Vortex Scales BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapChartAllowanceUniform BootstrapSectionRestriction HierarchySourceCurrentWeightedDefectC1
open private monitors_continuous from EulerLean.Patch.BootstrapChartBoundaryRows
open scoped Topology
variable {q L:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {C:Constants} {B:BootstrapRegimeComparison.Constants}

/-- The closed chart may be at a prescribed event at ANY other level.
No exclusion of a newly attained section is required. These are the genuine factor-two margins, obtained from the actual
chart theorem on strictly earlier prefixes. No Regime at S is assumed. -/
theorem from_prefixes {S Ccap:ℝ} (h3:3≤q) (hC:C.positive) (hS:S∈Ioc (0:ℝ) 1)
    (before:∀H∈Ico (0:ℝ) S,Outputs C B h H Ccap)
    (mode:Fin 2) {n:ℕ} (hn:n≤N)
    (hs:inStage q L N n S C.hStar C.Rout (tags h) mode .chart S):
    let b:=tau q L n*(Scales.h L)^beta q+(eta q L n)^2
    let f:=(Scales.h L)^beta q+(eta q L n)^2/tau q L n
    let x:=(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)
    |stable q L n (tags h mode) S|≤C.CV*b ∧
    |action q L n (tags h mode) S-1|≤C.CA*f*S ∧
    ‖offset q L n (tags h mode) S‖≤C.Cχ*x ∧
    ∀ᶠt in 𝓝[Icc (0:ℝ) 1] S,
      |stable q L n (tags h mode) t|<2*C.CV*b ∧
      |action q L n (tags h mode) t-1|<2*C.CA*f*t ∧
      ‖offset q L n (tags h mode) t‖<2*C.Cχ*x:=by
  let _:=right_nhdsWithin_Ico_neBot hS.1
  let b:=tau q L n*(Scales.h L)^beta q+(eta q L n)^2
  let f:=(Scales.h L)^beta q+(eta q L n)^2/tau q L n
  let x:=(Scales.h L)^(beta q+1)*(R L n)^(5*alpha q)
  have hSub:Ico (0:ℝ) S⊆Icc (0:ℝ) 1:=fun _ ht=>⟨ht.1,ht.2.le.trans hS.2⟩
  have hSelf:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,t∈Ico (0:ℝ) S:=self_mem_nhdsWithin
  have hb:∀ᶠt in 𝓝[Ico (0:ℝ) S] S,
      |stable q L n (tags h mode) t|≤C.CV*b ∧
      |action q L n (tags h mode) t-1|≤C.CA*f*t ∧
      ‖offset q L n (tags h mode) t‖≤C.Cχ*x:=by
    filter_upwards [hSelf] with t ht
    have atTime:inStage q L N n S C.hStar C.Rout (tags h) mode .chart t:=by
      rcases hs with hm|⟨hkn,hpre⟩
      · exact Or.inl hm
      · exact Or.inr ⟨hkn,fun u hu=>ht.2.le.trans (hpre u hu)⟩
    have hst:=(inStage_prefix h h3 ht.1 ⟨hS.1.le,hS.2⟩ ht.2.le mode .chart le_rfl).mpr atTime
    have hout:=((before t ht).1 ⟨ht.1,le_rfl⟩ hn mode hst).1 t ⟨ht.1,le_rfl⟩
    refine ⟨hout.2.1,hout.2.2.1,?_⟩
    rw [BootstrapChartConcentration.offset_eq_midpoint h h3 mode n (hSub ht),norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (d_pos q L n).le),←div_eq_inv_mul]
    simpa only [x,mul_assoc] using hout.2.2.2.2.1
  obtain ⟨hv,ha,hx⟩:=monitors_continuous h h3 mode n
  have hStable:|stable q L n (tags h mode) S|≤C.CV*b:=
    le_of_tendsto ((hv.abs S ⟨hS.1.le,hS.2⟩).mono hSub) (hb.mono fun _ ht=>ht.1)
  have hAction:|action q L n (tags h mode) S-1|≤C.CA*f*S:=le_of_tendsto_of_tendsto
    ((((ha.sub continuousOn_const).abs) S ⟨hS.1.le,hS.2⟩).mono hSub)
    (show ContinuousWithinAt (fun t:ℝ=>C.CA*f*t) (Ico (0:ℝ) S) S by fun_prop)
    (hb.mono fun _ ht=>ht.2.1)
  have hOffset:‖offset q L n (tags h mode) S‖≤C.Cχ*x:=
    le_of_tendsto ((hx.norm S ⟨hS.1.le,hS.2⟩).mono hSub) (hb.mono fun _ ht=>ht.2.2)
  have hpos:=hC
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hCV,hCA,hχ,_,_,_,_,_⟩:=hpos
  have hbpos:0<b:=by dsimp only [b];positivity [tau_pos q L n,Scales.h_pos L]
  have hfpos:0<f:=by dsimp only [f];positivity [tau_pos q L n,Scales.h_pos L]
  have hxpos:0<x:=by dsimp only [x];positivity [Scales.h_pos L,R_pos L n]
  have sv:= (hv.abs S ⟨hS.1.le,hS.2⟩).eventually_lt
    (show ContinuousWithinAt (fun _:ℝ=>2*C.CV*b) (Icc (0:ℝ) 1) S from continuousWithinAt_const)
    (hStable.trans_lt (by nlinarith only [mul_pos hCV hbpos]))
  have sa:= (((ha.sub continuousOn_const).abs) S ⟨hS.1.le,hS.2⟩).eventually_lt
    (show ContinuousWithinAt (fun t:ℝ=>2*C.CA*f*t) (Icc (0:ℝ) 1) S by fun_prop)
    (hAction.trans_lt (by nlinarith only [mul_pos (mul_pos hCA hfpos) hS.1]))
  have sx:= (hx.norm S ⟨hS.1.le,hS.2⟩).eventually_lt
    (show ContinuousWithinAt (fun _:ℝ=>2*C.Cχ*x) (Icc (0:ℝ) 1) S from continuousWithinAt_const)
    (hOffset.trans_lt (by nlinarith only [mul_pos hχ hxpos]))
  exact ⟨hStable,hAction,hOffset,sv.and (sa.and sx)⟩

end EulerLean.Patch.BootstrapChartAtAnyContact
