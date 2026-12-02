import EulerLean.Patch.Lemma510

/-! A continuous real lift for the family of actual outgoing states. The
original top angle parameter determines every triggered disk and the four
centroids vary jointly with that angle and their measured physical time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapContinuousScattering
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales RotationNormalization
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41 BootstrapScatteringDirection
open BootstrapOutgoingPairReference OriginalAmplificationState
open private matched_error from EulerLean.Patch.ActualMeasuredScatteringDirection
open scoped Topology

private theorem chord {a b:ℝ} (hab:|a-b|≤1) :
    ‖(Circle.exp a:Plane)-(Circle.exp b:Plane)‖≤2*|a-b| := by
  have hid:(Circle.exp a:Plane)-(Circle.exp b:Plane)=
      ((Circle.exp (a-b):Plane)-1)*(Circle.exp b:Plane):=by
    rw [sub_mul,one_mul,←Circle.coe_mul,←Circle.exp_add,sub_add_cancel]
  have hn:‖((a-b:ℝ):Plane)*Complex.I‖=|a-b|:=by simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [hid,norm_mul,Circle.norm_coe,mul_one,Circle.coe_exp]
  exact (Complex.norm_exp_sub_one_le (hn.trans_le hab)).trans_eq (congrArg (2*·) hn)

theorem original_state {X:Type*} [TopologicalSpace X] {s:Settings} {N n:ℕ} {hq:1<s.q}
    (h3:3≤s.q) (f:FiniteFamily s N hq) (hn:n≤N) (ψ t:X→ℝ) (hψ:Continuous ψ)
    (ht:Continuous t) (hunit:∀x,t x∈Icc (0:ℝ) 1) :
    Continuous (fun x=>centered (original f (ψ x)) 1 n (t x)) := by
  let tt:X→Icc (0:ℝ) 1:=fun x=>⟨t x,hunit x⟩
  let z:X→Configuration:=fun x=>centers (original f (ψ x)) 1 n (t x)
  have hz (i:Fin 4):Continuous (fun x=>z x i):=by
    have hc:=(TriggeredHierarchyEulerParameterFamily.continuous_tag_moments (p:=f.p) (v:=s.u 0)
      h3 f.triggered (⟨n,Nat.lt_succ_of_le hn⟩,i) (E:=Plane) (show Continuous (fun x:Plane=>x) from continuous_id)).comp
      (hψ.prodMk (ht.subtype_mk (fun x=>hunit x)))
    apply hc.congr
    intro x
    dsimp only [z,centers]
    rw [original_tags f (ψ x) 1 hn i]
    simp only [FiniteFamily.tags,one_ne_zero,if_false,TriggeredHierarchyFiniteTagDataC1.tag,dif_pos hn,
      CorrectedEnergyStatic.center]
    rfl
  have hm:Continuous (fun x=>centroid (z x 0) (z x 1) (z x 2) (z x 3)):=
    (((hz 0).add (hz 1)|>.add (hz 2)|>.add (hz 3))).div_const _
  apply continuous_pi
  intro i
  exact ((hz i).sub hm).const_smul ((d s.q s.L n)⁻¹ : ℝ)

theorem eventually_lift {X:Type*} [TopologicalSpace X] {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference}
    (hr:r.valid C) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q} (h:X→Pair q L N hq) (ψ H t:X→ℝ) (w:VortexState),
      n<N → Continuous t → Continuous (fun x=>centered (h x) 1 n (t x)) →
      (∀x,Regime C B r (h x) (H x) ∧ Prepared (h x) P w (ψ x) ∧
        outgoing q L N n (H x) C.hStar C.Rout (tags (h x))=some (t x)) →
      ∃Θ:X→ℝ,Continuous Θ ∧ ∀x,Circle.exp (Θ x)=turn (h x) n (t x) ∧
        (Circle.exp (Θ x):Plane)=ExitMap.exitDirection (centered (h x) 1 n (t x)) ∧
        |Θ x-(-t x/tau q L n+Lemma510.phaseShift C r)|<ε ∧
        error (h x) r n (t x) (Circle.exp (Θ x))<ε := by
  let m:=‖ReferenceMargins.reference (normalizedShift r)‖
  let d₀:=min (1/4096:ℝ) (ε/(72*Real.pi))
  let δ:=min (min 1 ε) (d₀/(1+2*m))
  have hm:0≤m:=norm_nonneg _
  have hb:0<1+2*m:=by positivity
  have hd₀:0<d₀:=lt_min (by norm_num) (div_pos hε (by positivity))
  have hd:0<δ:=lt_min (lt_min zero_lt_one hε) (div_pos hd₀ hb)
  have hδ1:δ≤1:=(min_le_left _ _).trans (min_le_left _ _)
  have hδε:δ≤ε:=(min_le_left _ _).trans (min_le_right _ _)
  have hδ₀:δ*(1+2*m)≤d₀:=(le_div_iff₀ hb).mp (min_le_right _ _)
  filter_upwards [lemma_5_10 h3 hr B hB P hK hU hδ ha hk δ hd] with L hstage
  intro N n hq h ψ H t w hn ht hy hh
  let y:=fun x=>centered (h x) 1 n (t x)
  let e:=fun x=>turn (h x) n (t x)
  let α:=fun x=> -t x/tau q L n+Lemma510.phaseShift C r
  have hα:Continuous α:=(ht.neg.div_const _).add continuous_const
  have hpart (x:X):∃a:ℝ,Circle.exp a=e x ∧ |a-α x|<δ ∧
      ‖y x-referenceState r (e x)‖<δ ∧ error (h x) r n (t x) (e x)<δ:=by
    obtain ⟨_,_,_,_,_,_,θ,_,hz,_,_,_,a,h₁,h₂,h₃,h₄⟩:=hstage (hh x).1 (hh x).2.1 hn (hh x).2.2
    rw [hz,zero_sub,←neg_div] at h₂
    exact ⟨a,h₁,h₂,h₃,h₄⟩
  have hnear (x:X):‖y x-referenceState r (Circle.exp (α x))‖<d₀:=by
    obtain ⟨a,h₁,h₂,h₃,_⟩:=hpart x
    have hc:=chord (h₂.le.trans hδ1)
    rw [h₁] at hc
    have hh:=matched_error (q:=Circle.exp (α x)) (z:=ReferenceMargins.reference (normalizedShift r))
      (p:=e x) (δ:=‖y x-referenceState r (e x)‖) (x:=y x) le_rfl
    exact (hh.trans_lt (add_lt_add_of_lt_of_le h₃ (mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left h₂.le (by norm_num))) hm))).trans_le
      ((by ring : δ+2*δ*m=δ*(1+2*m)).le.trans hδ₀)
  obtain ⟨Θ,hc,hΘ⟩:=lift_family hr hK y hy α hα (fun x=>(hnear x).trans_le (min_le_left _ _))
  refine ⟨Θ,hc,fun x=>?_⟩
  have hs:=hΘ x
  have hunit:Circle.exp (Θ x)=e x:=by
    dsimp only [e,turn,angle,y] at hs ⊢
    change Circle.exp (Θ x)=Circle.exp (Complex.arg (ExitMap.exitDirection (centered (h x) 1 n (t x))))
    rw [←hs.2.1,Circle.exp_arg]
  have hp: (72*Real.pi)*d₀≤ε:=by
    rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨hunit,hs.2.1,hs.2.2.1.trans_lt ((mul_lt_mul_of_pos_left (hnear x) (by positivity)).trans_le hp),
    hunit ▸ ((hpart x).choose_spec.2.2.2.trans_le hδε)⟩

/-- The sole shooting parameter moves the top configuration of a fixed finite
Euler family. Every surviving domain of continuous physical sections carries
one continuous measured angle, also when it contains a boundary hit. -/
theorem original_family {X:Type*} [TopologicalSpace X] {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference}
    (hr:r.valid C) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128)
    (hk:4≤C.c₀*C.Kout) {ε:ℝ} (hε:0<ε) :
    ∃L₀:ℝ,∀{s:Settings},s.q=q → s.B=P → L₀≤s.L → ∀{N n:ℕ} {hq:1<s.q}
      (f:FiniteFamily s N hq) (ψ H t:X→ℝ),n<N → Continuous ψ → Continuous t →
      (∀x,Regime C B r (original f (ψ x)) (H x) ∧
        outgoing s.q s.L N n (H x) C.hStar C.Rout (tags (original f (ψ x)))=some (t x)) →
      ∃Θ:X→ℝ,Continuous Θ ∧ ∀x,Circle.exp (Θ x)=turn (original f (ψ x)) n (t x) ∧
        (Circle.exp (Θ x):Plane)=ExitMap.exitDirection (centered (original f (ψ x)) 1 n (t x)) ∧
        |Θ x-(-t x/tau s.q s.L n+Lemma510.phaseShift C r)|<ε ∧
        error (original f (ψ x)) r n (t x) (Circle.exp (Θ x))<ε := by
  obtain ⟨L₀,hL₀⟩:=eventually_atTop.mp (eventually_lift (X:=X) h3 hr B hB P hK hU hδ ha hk hε)
  refine ⟨L₀,?_⟩
  intro s hqeq heq hL N n hq f ψ H t hn hψ ht hg
  subst q P
  apply hL₀ s.L hL (fun x=>original f (ψ x)) ψ H t (s.u 0) hn ht
  · apply original_state h3 f hn.le ψ t hψ ht
    intro x
    have hH:=(hg x).1.2.2.choose_spec.2.1.1
    have hmem:=(section_mem (q:=s.q) (L:=s.L) (N:=N) (hStar:=C.hStar) (Rout:=C.Rout) hH.1
      (tags (original f (ψ x))) (N-n)).2 (t x) (by simpa only [outgoing,if_pos hn.le] using (hg x).2)
    exact ⟨hmem.1,hmem.2.trans hH.2⟩
  · exact fun x=>⟨(hg x).1,original_prepared f (ψ x),(hg x).2⟩

end EulerLean.Patch.BootstrapContinuousScattering
