import EulerLean.Patch.BootstrapScatteringDirection
import EulerLean.Patch.BootstrapOutgoingEntryLocalization

/-! The direction and reference discrepancy at an actual outgoing option.
The terminal reference is exact. An ordinary transverse crossing supplies
arbitrarily small error with respect to its own isolated scattering direction. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredOutgoingSection
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales RotationNormalization
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference BootstrapOutgoingPairEntry BootstrapScatteringDirection
open private matched_error from EulerLean.Patch.ActualMeasuredScatteringDirection
open scoped Topology

theorem discrepancy_le (y z:Configuration) : discrepancy y z≤2*‖y-z‖ := by
  have hd:=ReferenceMargins.pair_difference_bounds (fun i:Fin 4=>norm_le_pi_norm (y-z) i)
  have hm:=NeighborMidpointComparison.midpoint_initial_differences y z
  exact max_le (max_le hd.1 hd.2.1) ((max_le hm.1 hm.2).trans (by linarith only [norm_nonneg (y-z)]))

private theorem section_eq (r:Reference) (p:Circle) :
    referenceState r (p*r.baseDirection)=rotateConfiguration p (r.config r.Ta) := by
  simp only [referenceState,reference_eq,add_zero]

private theorem at_state {C:Constants} {r:Reference} (hr:r.valid C) (hK:1024≤C.Kout)
    (y:Configuration) (e₀:Circle) (hnear:‖y-referenceState r e₀‖<1/4096) :
    let e:=Circle.exp (Complex.arg (ExitMap.exitDirection y))
    let δ:=‖y-referenceState r e₀‖
    Auxiliary y ∧ (e:Plane)=ExitMap.exitDirection y ∧ ‖(e:Plane)-(e₀:Plane)‖≤144*δ ∧
      (∃ Θ:ℝ,Circle.exp Θ=e ∧ |Θ-Complex.arg (e₀:Plane)|≤72*Real.pi*δ) ∧
      ‖y-referenceState r e‖≤(1+144*‖ReferenceMargins.reference (normalizedShift r)‖)*δ := by
  let θ:=Complex.arg (e₀:Plane)
  have hθ:Circle.exp θ=e₀:=Circle.exp_arg e₀
  obtain ⟨Θ,_,hΘ⟩:=lift_family hr hK (fun _:Unit=>y) continuous_const (fun _=>θ) continuous_const
    (fun _=>by rwa [hθ])
  have hs:=hΘ ()
  rw [hθ] at hs
  let e:Circle:=⟨ExitMap.exitDirection y,mem_sphere_zero_iff_norm.mpr hs.1.2.2.2⟩
  have he:Circle.exp (Complex.arg (ExitMap.exitDirection y))=e:=Circle.exp_arg e
  dsimp only
  rw [he]
  have hangle:Circle.exp (Θ ())=e:=Subtype.ext hs.2.1
  refine ⟨hs.1,rfl,hs.2.2.2,⟨_,hangle,hs.2.2.1⟩,?_⟩
  have hh:=matched_error (x:=y) (z:=ReferenceMargins.reference (normalizedShift r))
    (p:=e₀) (q:=e) (δ:=‖y-referenceState r e₀‖) le_rfl
  rw [norm_sub_rev (e₀:Plane) (e:Plane)] at hh
  exact (hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.2.2.2 (norm_nonneg _)))).trans_eq (by ring)

theorem top {q L H:ℝ} {N:ℕ} {hq:1<q} {C:Constants} {B:BootstrapRegimeComparison.Constants}
    {r:Reference} {h:Pair q L N hq} (hg:Regime C B r h H) (hK:1024≤C.Kout)
    (p:ℕ→Circle) (hp:Matched C r h H p) :
    let y:=centered h 1 N 0
    let e:=turn h N 0
    outgoing q L N N H C.hStar C.Rout (tags h)=some 0 ∧ Auxiliary y ∧
      (e:Plane)=ExitMap.exitDirection y ∧ e=p N*r.baseDirection ∧
      y=referenceState r e ∧ error h r N 0 e=0 := by
  let e₀:=p N*r.baseDirection
  have hz:centered h 1 N 0=referenceState r e₀:=hp.1.trans (section_eq r (p N)).symm
  have hd:‖centered h 1 N 0-referenceState r e₀‖=0:=by rw [hz,sub_self,norm_zero]
  have ha:=at_state hg.2.1 hK _ e₀ (hd.trans_lt (by norm_num))
  have hc:=ha.2.2.1
  rw [hd,mul_zero,norm_le_zero_iff,sub_eq_zero] at hc
  have he:turn h N 0=e₀:=Subtype.ext hc
  refine ⟨(top_pair N (tags h) (le_rfl:(0:ℝ)≤0)).2.1,ha.1,ha.2.1,he,he ▸ hz,?_⟩
  simp only [error,he,hz,discrepancy,sub_self,norm_zero,max_self]

def Near (r:Reference) (y:Configuration) (e₀:Circle) (ε:ℝ) : Prop :=
  let e:=Circle.exp (Complex.arg (ExitMap.exitDirection y))
  Auxiliary y ∧ (e:Plane)=ExitMap.exitDirection y ∧ ‖(e:Plane)-(e₀:Plane)‖<ε ∧
    (∃Θ:ℝ,Circle.exp Θ=e ∧ |Θ-Complex.arg (e₀:Plane)|<ε) ∧
    ‖y-referenceState r e‖<ε ∧ discrepancy y (referenceState r e)<ε

private theorem tolerance {C:Constants} {r:Reference} (hr:r.valid C) (hK:1024≤C.Kout) {ε:ℝ} (hε:0<ε) :
    ∃η>0,η≤ε ∧ ∀y e₀,‖y-referenceState r e₀‖<η → Near r y e₀ ε := by
  let R:=‖ReferenceMargins.reference (normalizedShift r)‖
  let A:=146+72*Real.pi+2*(1+144*R)
  have hR:0≤R:=norm_nonneg _
  have hA:1≤A:=by dsimp only [A];linarith only [Real.pi_pos,hR]
  have hAp:0<A:=zero_lt_one.trans_le hA
  let η:=min (1/4096) (ε/A)
  have hη:0<η:=lt_min (by norm_num) (div_pos hε hAp)
  have hηa:A*η≤ε:=by rw [mul_comm];exact (le_div_iff₀ hAp).mp (min_le_right _ _)
  refine ⟨η,hη,(le_mul_of_one_le_left hη.le hA).trans hηa,?_⟩
  intro y e₀ hnear
  let δ:=‖y-referenceState r e₀‖
  have hpay {v:ℝ} (hpos:0<v) (hle:v≤A):v*δ<ε:=
    ((mul_lt_mul_of_pos_left hnear hpos).trans_le (mul_le_mul_of_nonneg_right hle hη.le)).trans_le hηa
  have hs:=at_state hr hK y e₀ (hnear.trans_le (min_le_left _ _))
  let e:=Circle.exp (Complex.arg (ExitMap.exitDirection y))
  have hnorm:‖y-referenceState r e‖≤(1+144*R)*δ:=hs.2.2.2.2
  obtain ⟨Θ,hΘ,hΘd⟩:=hs.2.2.2.1
  have hζ:discrepancy y (referenceState r e)≤(2*(1+144*R))*δ:=
    ((discrepancy_le y _).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num))).trans_eq (by ring)
  refine ⟨hs.1,hs.2.1,hs.2.2.1.trans_lt (hpay (by norm_num) ?_),
    ⟨Θ,hΘ,hΘd.trans_lt (hpay (by positivity) ?_)⟩,hnorm.trans_lt (hpay (by positivity) ?_),
    hζ.trans_lt (hpay (by positivity) ?_)⟩ <;> dsimp only [A] <;> linarith only [Real.pi_pos,hR]

/-- Every existing option, including a hit exactly at the stopped endpoint. -/
theorem at_outgoing {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1024≤C.Kout) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},Regime C B r h H → n≤N →
      outgoing q L N n H C.hStar C.Rout (tags h)=some t → ∀p:ℕ→Circle,Matched C r h H p →
      Near r (centered h 1 n t) (p n*r.baseDirection) ε := by
  obtain ⟨η,hη,_,hsmall⟩:=tolerance hr hK hε
  filter_upwards [BootstrapOutgoingEntryLocalization.eventually_all_entries h3 hr B hU hδ ha hk hη] with L hL
  intro H t N n hq h hg hn hout p hp
  apply hsmall
  rw [section_eq]
  exact hL hg hn hout p hp

theorem ordinary {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) (hK:1024≤C.Kout) :
    ∃w>(0:ℝ),w<r.Ta ∧ r.Ta+w<C.Tplus ∧ ∀ε>(0:ℝ),∀ᶠ L:ℝ in atTop,
      ∀{H ts:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq},Regime C B r h H → n<N →
      positive q L N n H C.hStar C.Rout (tags h)=some ts → ∀p:ℕ→Circle,Matched C r h H p →
      let τ:=tau q L n
      ts+τ*(r.Ta+w)≤H → ∃tout∈Ioo ts (ts+τ*(r.Ta+w)),
        outgoing q L N n H C.hStar C.Rout (tags h)=some tout ∧
        |(tout-ts)/τ-r.Ta|<ε ∧ Near r (centered h 1 n tout) (p n*r.baseDirection) ε := by
  obtain ⟨w,hw,hwT,hwE,hsect⟩:=lemma_5_8 h3 hr B hU hδ ha hk
  refine ⟨w,hw,hwT,hwE,?_⟩
  intro ε hε
  filter_upwards [hsect ε hε,at_outgoing h3 hr B hU hδ ha hk hK hε] with L hL hActual
  intro H ts N n hq h hg hn hit p hp
  dsimp only
  intro hend
  obtain ⟨t,ht,hout,_,htime,_⟩:=(hL hg hn hit p hp).2 hend
  exact ⟨t,ht,hout,htime,hActual hg hn.le hout p hp⟩

end EulerLean.Patch.BootstrapMeasuredOutgoingSection
