import EulerLean.Patch.BootstrapComparisonOpenness
import EulerLean.Patch.Definition41

/-! Delay only the initialization of the signed lower guard by one unit of the
receiver clock. The physical rate, width, graph and earlier retained witnesses
are identical. A limit from the left gives every delayed numerical guard. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapDelayedComparison
open Set Filter MeasureTheory Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapComparisonRunningErrors SourceNormalizationJetsC1 Definition41 CurrentWeightedDifferenceIntegral
open scoped Topology

def delayed (B:Constants):Constants:={B with sEnt:=B.sEnt+1}

theorem admissible {B:Constants} (hB:B.admissible):(delayed B).admissible:=by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k⟩:=hB
  exact ⟨a,b,c,d,e,f,g,h,by change 0<B.sEnt+1;linarith only [i],j,k⟩

variable {q L H te t:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
variable {C:BootstrapRegimeGeometry.Constants} {B:Constants} {r:Reference} {Φ:Phases n} {G:Graphs n}

theorem at_of_original (hat:At C B h n Φ G te t):At C (delayed B) h n Φ G te t:=by
  obtain ⟨p,g,a,d,e,u,w,x,haux,hθ,lo,sc,age⟩:=hat
  exact ⟨p,g,a,d,e,u,w,x,haux,hθ,fun hs=>lo ((le_add_of_nonneg_right zero_le_one).trans hs),sc,age⟩

theorem regime_of_original (hg:Regime C B r h H):Regime C (delayed B) r h H:=by
  obtain ⟨h3,hr,Q,hQ,geo,hadm,old⟩:=hg
  refine ⟨h3,hr,Q,hQ,geo,admissible hadm,?_⟩
  intro n hn
  obtain ⟨Φ,G,hist⟩:=old n hn
  exact ⟨Φ,G,fun te t ht active=>at_of_original (hist te t ht active)⟩

theorem original_at (hat:At C (delayed B) h n Φ G te t)
    (lower:B.sEnt≤(t-te)/tau q L n → B.cw/2*epsilon q L n≤weight (rate h te n Φ) ((t-te)/tau q L n)*
      (diff h te Φ ((t-te)/tau q L n)).1.2.1):At C B h n Φ G te t:=by
  obtain ⟨p,g,a,d,e,u,w,x,haux,hθ,_,sc,age⟩:=hat
  exact ⟨p,g,a,d,e,u,w,x,haux,hθ,lower,sc,age⟩

private theorem endpoint {a b:ℝ} {f g:ℝ→ℝ} (hlt:a<b) (hf:ContinuousOn f (Icc a b)) (hg:ContinuousOn g (Icc a b))
    (le:∀v∈Ico a b,f v≤g v):f b≤g b:=by
  have cl:=closure_Ico hlt.ne
  exact le_on_closure le (cl ▸ hf) (cl ▸ hg) (cl ▸ right_mem_Icc.mpr hlt.le)

theorem at_contact (hstart:te<H) (hB:B.admissible) (hΦ:PhaseData h n Φ H) (hG:∀u∈Icc te H,GraphData B h n G u)
    (raw:Analytic B h te ((H-te)/tau q L n) Φ G) (old:∀t∈Ico te H,At C B h n Φ G te t):
    At C (delayed B) h n Φ G te H:=by
  let τ:=tau q L n
  let S:=(H-te)/τ
  let d:=diff h te Φ
  let w:=weight (rate h te n Φ)
  let e:=err B h te Φ G
  let k:=epsilon q L n+(eta q L n)^2
  have hτ:0<τ:=tau_pos ..
  have hS:0<S:=div_pos (sub_pos.mpr hstart) hτ
  have hAll:∀s∈Ico (0:ℝ) S,At C B h n Φ G te (time te τ s):=by
    intro s hs
    apply old
    exact ⟨le_add_of_nonneg_right (mul_nonneg hτ.le hs.1),by
      have hs':=(lt_div_iff₀ hτ).mp hs.2
      change te+τ*s<H
      linarith only [hs',mul_comm τ s]⟩
  have inv (s:ℝ):(time te τ s-te)/τ=s:=by unfold time;rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have nums (s:ℝ) (hs:s∈Ico (0:ℝ) S):|(d s).1.2.1|≤C.hStar ∧ (e s).1≤2*B.Cw ∧ ‖impulse h te Φ s‖≤1 ∧
      (e s).2.2≤2*B.CE*k*(1+(e s).1) ∧ (e s).2.1≤2*B.Cθ*k*(1+(e s).1) ∧
      (B.sEnt≤s →B.cw/2*epsilon q L n≤w s*(d s).1.2.1) ∧ s≤B.Csched*(1+ell q L n) ∧
      te/τ≤B.Cclock*L*((n:ℝ)+2)^2*timeRatio q L n:=by
    have fromAt:=(hAll s hs).2.2.2.2.2
    rw [show (time te τ s-te)/tau q L n=s from inv s] at fromAt
    exact fromAt
  have ec:=continuous_errors hS.le raw
  have u:=raw.2.1.fst.snd.fst
  have x:ContinuousOn (impulse h te Φ) (Icc 0 S):=(continuousOn_const (c:=(positionRatio q L n)⁻¹)).smul raw.2.1.snd.snd
  have cost (c:ℝ):ContinuousOn (fun s=>c*k*(1+(e s).1)) (Icc 0 S):=continuousOn_const.mul (continuousOn_const.add ec.fst)
  have wcont:=BootstrapRunningWeightedNorm.weight_continuous hS.le raw.1
  have hAge:=(nums 0 ⟨le_rfl,hS⟩).2.2.2.2.2.2.2
  refine ⟨hΦ,hG,raw.1,raw.2.1,raw.2.2,endpoint hS u.abs continuousOn_const (fun s hs=>(nums s hs).1),
    endpoint hS ec.fst continuousOn_const (fun s hs=>(nums s hs).2.1),
    endpoint hS x.norm continuousOn_const (fun s hs=>(nums s hs).2.2.1),
    endpoint hS ec.snd.snd (cost (2*B.CE)) (fun s hs=>(nums s hs).2.2.2.1),
    endpoint hS ec.snd.fst (cost (2*B.Cθ)) (fun s hs=>(nums s hs).2.2.2.2.1),?_,
    endpoint hS continuousOn_id continuousOn_const (fun s hs=>(nums s hs).2.2.2.2.2.2.1),hAge⟩
  intro hs
  change B.sEnt+1≤S at hs
  have hent:0≤B.sEnt:=hB.2.2.2.2.2.2.2.2.1.le
  have hlt:B.sEnt<S:=by linarith only [hs]
  apply endpoint hlt continuousOn_const ((wcont.mul u).mono (Icc_subset_Icc hent le_rfl))
  intro s hs
  exact (nums s ⟨hent.trans hs.1,hs.2⟩).2.2.2.2.2.1 hs.1

end EulerLean.Patch.BootstrapDelayedComparison
