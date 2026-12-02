import EulerLean.Patch.BootstrapCoarserMaximumTransfer

/-! Lemma 5.4. The coarser maximum and the fine impulse are estimated on the
same original receiver clock using the same retained phases and material graphs. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapRegimeComparison BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1
open SourceNormalizationJetsC1 ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral
open scoped Topology

theorem lemma_5_4 {κ:ℝ} (hκ:0<κ) (hκmax:κ≤1/4) :
    ∃K:Parameters,K.valid κ ∧ ∀{q:ℝ},3≤q→∀(C:BootstrapRegimeGeometry.Constants)
      (B:BootstrapRegimeComparison.Constants) (r:Reference),C.positive → B.admissible →
      C.cstar=1/8 → 2*C.hStar≤1/16 → C.δstar≤1/16 → C.δarc≤1/128 → 4≤C.c₀*C.Kout →
      B.κ=κ → B.Λ=K.Λ → ∃M≥(1:ℝ),∀ᶠ L:ℝ in atTop,∀{N:ℕ} {hq:1<q} {h:Pair q L N hq}
      {H:ℝ},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h →
      ∀n<N,∃(Φ:Phases n) (G:Graphs n),∀te S,outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
      0≤S → let T:=time te (tau q L n) S
      T≤H → inStage q L N n H C.hStar C.Rout (tags h) 1 .chart T →
      At C B h n Φ G te T ∧ (∀s∈Ioo (0:ℝ) S,BootstrapCoarserMaximumTransfer.AtTime h B n Φ G te s M) ∧
        BootstrapFineImpulseInequality.Bound h B n Φ G te S M := by
  obtain ⟨K,hK,hgraph⟩:=eventually_histories hκ hκmax
  obtain ⟨Cc,hCc,hrow⟩:=BootstrapSharpImpulseRow.eventually_on_prefix_of_zero
  obtain ⟨Mc,hMc,coarse⟩:=BootstrapCoarserMaximumRate.eventually_on_prefix
  refine ⟨K,hK,?_⟩
  intro q h3 C B r hC hB hcs hu hδ ha hk hw hΛ
  let Ct:=BootstrapCoarserSourceWeights.coefficient C r
  let Mf:=BootstrapImpulsePrice.coefficient K.Cy Cc C.Crot Ct
  let M:=max Mf (Mc K C.Crot*(1+Ct))
  have hCt:0≤Ct:=(BootstrapCoarserSourceWeights.positive C r).le
  have hCe:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hCv:=hC.2.2.2.2.2.2.2.2.1.le
  have hy:=zero_le_one.trans hK.1
  have hc:=zero_le_one.trans hCc
  have hMf:1≤Mf:=by
    unfold Mf BootstrapImpulsePrice.coefficient
    have hp:0≤(1044480+552960*K.Cy)*BootstrapQuietOffsetGrowth.coefficient:=by positivity
    have hc':0≤2048*Cc*BootstrapQuietOffsetGrowth.coefficient:=by positivity
    have ht':0≤Ct*(65+BootstrapQuietOffsetGrowth.coefficient):=by positivity
    linarith only [hp,hc',ht',hCv]
  refine ⟨M,hMf.trans (le_max_left _ _),?_⟩
  have hValid:=hK
  obtain ⟨_,_,_,_,_,_,_,_,hτStar,_,_,hJ,_⟩:=hValid
  have hsched:=add_nonneg hB.2.2.2.2.2.2.2.2.2.1.le hC.2.2.2.2.2.2.2.1.le
  filter_upwards [hgraph h3 C hC hcs hu hδ ha hk,hrow h3 C hC,coarse h3 C hC,eventually_scale_admissible h3,
    BootstrapCoarserClock.eventually_short h3 C B hsched hτStar,
    BootstrapCoarserGraphIdentification.eventually_cap h3 hJ] with L hgraph hrow coarse hl hclock hcap
  intro N hq h H hg hzero n hn
  obtain ⟨Φ,G,use⟩:=hg.2.2.choose_spec.2.2.2 n hn
  refine ⟨Φ,G,?_⟩
  intro te S hit hS
  dsimp only
  intro hend hchart
  let μ:=canonicalTags h
  let τ:=tau q L n
  let t:=time te τ
  let T:=t S
  have hτ:0<τ:=tau_pos q L n
  have he:=BootstrapOutgoingPairGeometry.entry_mem hg (Nat.succ_le_of_lt hn) hit
  have htime (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc te T:=
    ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)⟩
  have hH (s:ℝ) (hs:s∈Icc (0:ℝ) S):t s∈Icc (0:ℝ) H:=⟨he.1.trans (htime s hs).1,(htime s hs).2.trans hend⟩
  have hAt (s:ℝ) (hs:s∈Icc (0:ℝ) S):=use te _ (hH s hs) ⟨hn,hit,(htime s hs).1,
    BootstrapCoarserCharts.charts_on_prefix hchart le_rfl (htime s hs).2 1⟩
  have hsEnd:S∈Icc (0:ℝ) S:=⟨hS,le_rfl⟩
  let p:=positionRatio q L n
  let X:=actualImpulse q L te n (tags h) Φ
  let D:=actualDifference q L te n (tags h) Φ
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s)
  let Z:=fun s=>(τ*Scales.h L^beta q)*‖X s‖+p^2*(BootstrapImpulsePrice.fineMaximum p (D s)+E s)+
    epsilon q L n*(1+t s/τ)^4+p^2*(eta q L n)^2
  suffices both:∀s∈Ioo (0:ℝ) S,BootstrapCoarserMaximumTransfer.AtTime h B n Φ G te s M ∧
      HasDerivAt X (deriv X s) s ∧ ‖deriv X s‖≤M*Z s by
    exact ⟨hAt S hsEnd,fun s hs=>(both s hs).1,fun s hs=>(both s hs).2⟩
  intro s hs
  have hs':=Ioo_subset_Icc_self hs
  have ht:t s∈Ioo (0:ℝ) T:=⟨add_pos_of_nonneg_of_pos he.1 (mul_pos hτ hs.1),
    add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)⟩
  have ht1 (v:ℝ) (hv:v∈Icc (0:ℝ) S):t v∈Icc (0:ℝ) 1:=⟨(hH v hv).1,
    (hH v hv).2.trans hg.2.2.choose_spec.2.1.1.2⟩
  have hP (mode:Fin 2) (v:ℝ) (hv:v∈Icc (0:ℝ) S):=BootstrapCoarserParameterFlow.parameters_eq h h3
    (ht1 v hv) mode n (Φ (Fin.last n) mode)
  let X₀:=actualImpulse q L te n μ Φ
  have hXeq (v:ℝ) (hv:v∈Icc (0:ℝ) S):X₀ v=X v:=by
    dsimp only [X₀,X,actualImpulse,μ];rw [hP 1 v hv,hP 0 v hv]
  have hXe:X=ᶠ[𝓝 s] X₀:=by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
    exact (hXeq v (Ioo_subset_Icc_self hv)).symm
  have hX:‖X s‖≤1:=by
    have hnorm:(t s-te)/tau q L n=s:=by
      change (te+τ*s-te)/τ=s
      rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
    simpa only [hnorm,X,actualImpulse,actualDifference,Prod.snd_sub] using (hAt s hs').2.2.2.2.2.2.2.1
  obtain ⟨G₀,hG₀⟩:=hgraph hg (ht.1.trans ht.2) hend hchart
  have hshort (j:Fin n):t s/tau q L j≤K.τStar:=
    (hclock hg (hH S hsEnd) hchart j j.isLt _ (Ioo_subset_Icc_self ht)).le
  have hshortEnd (j:Fin n):T/tau q L j≤K.τStar:=
    (hclock hg (hH S hsEnd) hchart j j.isLt _ ⟨(hH S hsEnd).1,le_rfl⟩).le
  have hEq (v:ℝ) (hv:v∈Icc (0:ℝ) S):=
    BootstrapCoarserGraphIdentification.maximum_eq h3 hG₀
      ⟨(hH v hv).1,(htime v hv).2⟩ (ht1 v hv).2 hw ((hAt S hsEnd).2.1 _ (htime v hv))
      (fun j=>hcap j) (fun j=>(hclock hg (hH S hsEnd) hchart j j.isLt _ ⟨(hH v hv).1,(htime v hv).2⟩).le) Φ K.Λ
  have hTail:=BootstrapCoarserSourceWeights.both_histories_of_zero hg hzero hu hδ ha hk hl.1 hl.2 (hH s hs') n
  have hε:0≤epsilon q L n:=(epsilon_pos (L_pos_of_log_eight_le hl.1) q n).le
  have hT0:0≤Ct*epsilon q L n*(1+t s/τ)^2:=mul_nonneg (mul_nonneg hCt hε) (sq_nonneg _)
  have hCoarse:=coarse hg hzero hK hu hδ ha hk (hH S hsEnd) hchart (hAt S hsEnd).1 hG₀ hshortEnd
    (t s) ht _ hT0 hTail
  refine ⟨BootstrapCoarserMaximumTransfer.at_time h C r B K Φ G G₀ h3 hl.1 hs (ht1 s hs')
    (zero_le_one.trans (hMc K C.Crot)) hΛ (le_max_right ..) hEq hCoarse,?_⟩
  have hmax:=hEq s hs'
  obtain ⟨hv,hpay⟩:=hrow hg hzero hK hu hδ ha hk (hH S hsEnd) hchart (hAt S hsEnd).1 hG₀ te s ht hshort
  have hX₀:‖X₀ s‖≤1:=by rw [hXeq s hs'];exact hX
  have hprice:=BootstrapImpulsePrice.at_time (h:=h) (κ:=κ) C r K Φ G₀ h3 hl.1 hy hc hCv ht.1.le hX₀
  have hd:HasDerivAt X (deriv X₀ s) s:=hv.congr_of_eventuallyEq hXe
  refine ⟨hd.differentiableAt.hasDerivAt,?_⟩
  have hD:actualDifference q L te n μ Φ s=actualDifference q L te n (tags h) Φ s:=by
    unfold actualDifference;rw [hP 1 s hs',hP 0 s hs']
  have hZ:0≤Z s:=by
    have hE:0≤E s:=by unfold E coordinateMaximum;positivity
    have hF:0≤BootstrapImpulsePrice.fineMaximum p (D s):=(norm_nonneg _).trans (le_max_left _ _)
    have ha₀:0≤τ*Scales.h L^beta q:=mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
    unfold Z
    positivity
  apply le_trans (b:=Mf*Z s) _ (mul_le_mul_of_nonneg_right (le_max_left ..) hZ)
  dsimp only [Z,E]
  rw [hd.deriv,hΛ]
  dsimp only [t,τ] at hmax
  simpa only [hXeq s hs',hD,hmax,X₀,μ] using hpay.trans hprice

end EulerLean.Patch
