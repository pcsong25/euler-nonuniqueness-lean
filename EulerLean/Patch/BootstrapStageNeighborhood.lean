import EulerLean.Patch.BootstrapMaterialRadius
import EulerLean.Patch.BootstrapNativePatchContinuity
import EulerLean.Patch.Definition41

/-! Physical continuity at a change of stage in Proposition 4.6. The
neighborhood uses the original canonical flow on its unit interval.
The patch carrier, quantity and full elapsed age have no future regime premise. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapStageNeighborhood
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic BootstrapFinitePair
open BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapMaterialRadius
open scoped Topology

theorem right_interval {T:ℝ} (hT:0≤T) (hEnd:T<1) {P:ℝ→Prop}
    (near:∀ᶠt in 𝓝[Icc (0:ℝ) 1] T,P t):
    ∃U∈Ioc T (1:ℝ),∀u∈Icc T U,P u:=by
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp near
  let U:=min (T+ε/2) 1
  have hU:T<U:=lt_min (lt_add_of_pos_right _ (half_pos hε)) hEnd
  have hU1:U≤1:=min_le_right ..
  refine ⟨U,⟨hU,hU1⟩,?_⟩
  intro u hu
  apply hball
  refine ⟨?_,⟨hT.trans hu.1,hu.2.trans hU1⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith only [hu.2.trans (min_le_left (T+ε/2) 1),hε]

variable {q L:ℝ} {N:ℕ} {hq:1<q}

theorem center_continuous (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ) (i:Fin 4):
    ContinuousOn (fun t=>centers h mode n t i) (Icc (0:ℝ) 1):=by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact FiniteDiskEulerContinuity.continuous_tag_moment h3 (h.evolution mode)
    (OriginalFiniteDiskNorms.mem_finite _ _ _ _ 1) (OriginalFiniteDiskNorms.mem_finite _ _ _ _ ⊤)
    (tag_transport h mode n i) (E:=Plane) continuous_id

theorem centered_continuous (h:Pair q L N hq) (h3:3≤q) (mode:Fin 2) (n:ℕ):
    ContinuousOn (centered h mode n) (Icc (0:ℝ) 1):=by
  let hc:=center_continuous h h3 mode n
  apply continuousOn_pi.mpr
  intro i
  exact ((hc i).sub ((((hc 0).add (hc 1)).add (hc 2) |>.add (hc 3)).div_const (4:Plane))).const_smul (d q L n)⁻¹

/-- The physical open supports and the true combined 24th-moment monitor on
both the old and the neighboring interval, with the original age t/τ. -/
def Patches (C:Constants) (h:Pair q L N hq) (mode:Fin 2) (n:ℕ) (st:Stage) (Rcore t:ℝ):Prop:=
  t/tau q L n≤(eta q L n)^(-1/2:ℝ) ∧ ∀i:Fin 4,
    SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
      Metric.ball (reference h mode t+(R L n:Plane)) (C.δloc*R L n) ∧
    BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n) (tags h mode n i t)<
      2*C.patchAllowance st ∧
    SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
      Metric.ball (center (tags h mode n i t)) Rcore

theorem patches_near {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    {h:Pair q L N hq} {H t Rcore:ℝ} (hg:Regime C B r h H) (hL:0≤L) (mode:Fin 2)
    {n:ℕ} (hn:n≤N) (ht:t∈Icc (0:ℝ) H) (st:Stage) (hcap:0<C.patchAllowance st)
    (hat:∀i:Fin 4,BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (t/tau q L n)
      (tags h mode n i t)≤C.patchAllowance st ∧
      SourceEssentialSupport.essentialSupport (tags h mode n i t)⊆
        Metric.ball (center (tags h mode n i t)) Rcore):
    ∀ᶠu in 𝓝[Icc (0:ℝ) 1] t,Patches C h mode n st Rcore u:=by
  have ht1:t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hMacro:∀ᶠu in 𝓝[Icc (0:ℝ) 1] t,∀i:Fin 4,
      radius h mode n i (fun x=>reference h mode x+(R L n:Plane)) u<C.δloc*R L n:=
    eventually_all.mpr fun i=>((macro_continuous h hg.1 mode n i) t ht1).eventually_lt
      continuousWithinAt_const ((support_ball_iff h hg.1 mode n i _ ht1).mp
        ((hg.2.2.choose_spec.2.1.2.2 mode n hn t ht).2.1 i))
  have core:∀ᶠu in 𝓝[Icc (0:ℝ) 1] t,∀i:Fin 4,
      radius h mode n i (fun x=>center (tags h mode n i x)) u<Rcore:=
    eventually_all.mpr fun i=>((core_continuous h hg.1 mode n i) t ht1).eventually_lt
      continuousWithinAt_const ((support_ball_iff h hg.1 mode n i _ ht1).mp (hat i).2)
  have quantity:∀ᶠu in 𝓝[Icc (0:ℝ) 1] t,∀i:Fin 4,
      BootstrapPatchQuantity.quantity (d q L n) (eta q L n) (u/tau q L n)
        (tags h mode n i u)<2*C.patchAllowance st:=
    eventually_all.mpr fun i=>((BootstrapNativePatchContinuity.quantity_continuous h hg.1 mode n i) t ht1).eventually_lt
      continuousWithinAt_const ((hat i).1.trans_lt (by linarith only [hcap]))
  filter_upwards [hMacro,core,quantity,self_mem_nhdsWithin] with u hm hc hq' hu
  refine ⟨((div_le_div_iff_of_pos_right (tau_pos q L n)).mpr hu.2).trans (inv_tau_le_eta_neg_half hg.1 hL n),?_⟩
  intro i
  exact ⟨(support_ball_iff h hg.1 mode n i _ hu).mpr (hm i),hq' i,
    (support_ball_iff h hg.1 mode n i _ hu).mpr (hc i)⟩

end EulerLean.Patch.BootstrapStageNeighborhood
