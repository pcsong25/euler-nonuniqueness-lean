import EulerLean.Patch.BootstrapNewOutgoingState
import EulerLean.Patch.BootstrapOutgoingPairNeighborhood

/-! The measured outgoing root initializes the physical pair cone,
both original dipoles and the larger signed-offset scale even when
the endpoint regime is still being constructed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNewPairGeometry
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField GeneralPairs RotationNormalization
open BootstrapFinitePair BootstrapRegimeGeometry Definition41 BootstrapSectionTimes BootstrapArcParametersAll
open HierarchySourceCurrentWeightedDefectC1 BootstrapStageNeighborhood
open private scale_lengths tube_lengths from EulerLean.Patch.Lemma42Definition41
open private offset_scale from EulerLean.Patch.BootstrapOutgoingPairNeighborhood
open scoped Topology

private theorem physical_cone {q L t:ℝ} {N n:ℕ} {hq:1<q} (h:Pair q L N hq) (C:Constants) (e:Circle)
    (start:let y:=GeneralPairs.q (centered h 1 n t)
      3*C.c₀*C.Kout≤ inner ℝ y (e:Plane) ∧ ‖y‖≤3*C.C₀*C.Kout/8 ∧
        |inner ℝ y (perp (e:Plane))|≤(3*C.ε₀/8)*inner ℝ y (e:Plane)):
    let y:=GeneralPairs.q (centers h 1 n t)
    let d:=Scales.d q L n
    3*C.c₀*C.Kout*d≤ inner ℝ y (e:Plane) ∧ ‖y‖≤3*C.C₀*C.Kout*d/8 ∧
      |inner ℝ y (perp (e:Plane))|≤(3*C.ε₀/8)*inner ℝ y (e:Plane):=by
  let d:=Scales.d q L n
  let y:=GeneralPairs.q (centered h 1 n t)
  have hd:0<d:=d_pos q L n
  have eq:GeneralPairs.q (centers h 1 n t)=d • y:=by
    have eq':y=d⁻¹ • GeneralPairs.q (centers h 1 n t):=by
      simp only [y,centered,GeneralPairs.q,m₁,m₂,Complex.real_smul]
      ring
    rw [eq',smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  dsimp only at start ⊢
  rw [eq,real_inner_smul_left,real_inner_smul_left,norm_smul,Real.norm_of_nonneg hd.le,abs_mul,abs_of_pos hd]
  obtain ⟨x,z,p⟩:=start
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left x hd.le]
  · nlinarith only [mul_le_mul_of_nonneg_left z hd.le]
  · nlinarith only [mul_le_mul_of_nonneg_left p hd.le]

theorem eventually_at_hit {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (hu:2*C.hStar≤1/16) (hd:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1≤C.Kout) (he:C.ε₀≤1/16):
    ∃δ>0,∀ᶠL:ℝ in atTop,∀{N n:ℕ} {hq:1<q} {h:Pair q L N hq} {H ts w ε:ℝ} {Q:Circle},
      H∈Ioc (0:ℝ) 1 → n<N → ts<H → ε≤δ → r.Ta+w<C.Tplus → BootstrapDonorImpulse.InitiallyZero h →
      positive q L N n H C.hStar C.Rout (tags h)=some ts → outgoing q L N n H C.hStar C.Rout (tags h)=some H →
      (∀t∈Ico (0:ℝ) H,Regime C B r h t ∧ ArcOnRegime C r h t w ε) →
      (∀t∈Ico ts H,∃turn:ℕ→Circle,Matched C r h t turn ∧ turn n=Q) →
      C.ε₀<min ‖d₁ (centers h 1 n H)‖ ‖d₂ (centers h 1 n H)‖/(8*d q L n) ∧
      ∀ᶠt in 𝓝[Icc (0:ℝ) 1] H,H≤t → PairBounds C h (Q*r.baseDirection) n H t:=by
  obtain ⟨γ,hγ,surplus⟩:=BootstrapOutgoingEntryMargins.configuration_surplus hr hK (he.trans (by norm_num))
  obtain ⟨δ,hδ,root⟩:=BootstrapNewOutgoingState.localize hr hγ
  refine ⟨δ,hδ,?_⟩
  filter_upwards [BootstrapArcContact.eventually_from_left h3 hr B hB hu hd ha hk,eventually_gt_atTop (0:ℝ)] with L arc hL
  intro N n hq h H ts w ε Q hH hn before accuracy finish zero hp ho old turns
  have unit:H∈Icc (0:ℝ) 1:=⟨hH.1.le,hH.2⟩
  have t0:0≤ts:=((section_mem (q:=q) (L:=L) (hStar:=C.hStar) (Rout:=C.Rout) hH.1.le (tags h) (N-n)).1 ts
    (by simpa only [positive,if_pos hn.le] using hp)).1
  have close:=(root h3 hH hn before accuracy hp ho (fun t ht=>
    ⟨(old t ⟨t0.trans ht.1,ht.2⟩).1,(old t ⟨t0.trans ht.1,ht.2⟩).2,turns t ht⟩)).2
  have stage:inStage q L N n H C.hStar C.Rout (tags h) 1 .arc H:=
    ⟨rfl,hn,⟨ts,before.le,hp⟩,fun u hou=>(Option.some.inj (ho.symm.trans hou)).le⟩
  have oldArc:=arc hH finish zero before hp stage old
  have atH:=mem_of_mem_nhdsWithin unit oldArc
  have lens:=scale_lengths h n H (tube_lengths hr ha atH.1.1)
  have low:15*d q L n/16≤min ‖d₁ (centers h 1 n H)‖ ‖d₂ (centers h 1 n H)‖:=le_min lens.1.1 lens.2.1
  have dpos:=d_pos q L n
  have hlen:C.ε₀<min ‖d₁ (centers h 1 n H)‖ ‖d₂ (centers h 1 n H)‖/(8*d q L n):=by
    apply (lt_div_iff₀ (mul_pos (by norm_num) dpos)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right he dpos.le,low,dpos]
  have start:=physical_cone h C (Q*r.baseDirection) (surplus Q _ close).1
  have near:=BootstrapPairConeNeighborhood.near_entry h h3 C hr.1 (Q*r.baseDirection) unit start
  obtain ⟨_,_,_,_,_,_,hKout,_,_,_,_,_,_,hχ,_,_,h₀,hC₀,hε⟩:=hr.1
  have xp:=atH.2.2.2.trans (offset_scale h3 hL hχ n)
  have xnear:=((BootstrapFiniteSections.axes_continuous h h3 1 n).snd.norm H unit).eventually_lt continuousWithinAt_const xp
  refine ⟨hlen,?_⟩
  filter_upwards [near,xnear] with t cone x
  intro later
  let len:=C.Kout*d q L n+Gamma q L n/d q L n*(t-H)
  have lpos:0<len:=add_pos_of_pos_of_nonneg (mul_pos hKout dpos)
    (mul_nonneg (div_nonneg (Gamma_pos q L n).le dpos.le) (sub_nonneg.mpr later))
  obtain ⟨lo,hi,transv,d1,d2⟩:=cone
  have pos:0< inner ℝ (GeneralPairs.q (centers h 1 n t)) ((Q*r.baseDirection:Circle):Plane):=
    (mul_pos (mul_pos (by norm_num) h₀) lpos).trans lo
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [h₀]:C.c₀≤2*C.c₀) lpos.le).trans lo.le,
    hi.le.trans (mul_le_mul_of_nonneg_right (half_le_self hC₀.le) lpos.le),
    transv.le.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) pos.le),
    d1.le.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) dpos.le),
    d2.le.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) dpos.le),x.le⟩

end EulerLean.Patch.BootstrapNewPairGeometry
