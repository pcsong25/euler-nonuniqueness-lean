import EulerLean.Patch.BootstrapPositivePhase

/-! Lemma 5.10. The outgoing coordinate is the true isolated scattering
angle of the triggered four-centroid state. Its time law keeps the whole
measured outgoing age, including the inherited donor time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapSectionTimes BootstrapRegimeGeometry Definition41
open BootstrapScatteringDirection BootstrapMeasuredOutgoingSection OriginalMeasuredDirection

namespace Lemma510

def phaseShift (C:Constants) (r:Reference) : ℝ :=
  r.Ta+PhasePrimitive.P C.hStar+Complex.arg (r.baseDirection:Plane)

private theorem lift_near {e e₀:Circle} {a ε:ℝ} (ha:Circle.exp a=e₀)
    (h:∃b:ℝ,Circle.exp b=e ∧ |b-Complex.arg (e₀:Plane)|<ε) :
    ∃Θ:ℝ,Circle.exp Θ=e ∧ |Θ-a|<ε := by
  obtain ⟨b,hb,hnear⟩:=h
  refine ⟨a+(b-Complex.arg (e₀:Plane)),?_,?_⟩
  · rw [Circle.exp_add,Circle.exp_sub,ha,hb,Circle.exp_arg]
    rw [mul_comm,div_mul_cancel]
  · simpa only [add_sub_cancel_left] using hnear

end Lemma510

theorem lemma_5_10 {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (B:BootstrapRegimeComparison.Constants) (hB:B.admissible) (P:ℝ)
    (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16)
    (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout) :
    ∀ε>(0:ℝ),∀ᶠ L:ℝ in atTop,∀{H tout ψ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {w:VortexState},
      Regime C B r h H → Prepared h P w ψ → n<N →
      outgoing q L N n H C.hStar C.Rout (tags h)=some tout →
      let τ:=tau q L n
      let y:=centered h 1 n tout
      let e:=turn h n tout
      ∃ts∈Icc (0:ℝ) tout,positive q L N n H C.hStar C.Rout (tags h)=some ts ∧
        |(tout-ts)/τ-r.Ta|<ε ∧ ∃ A>0,∃θ:ℝ→ℝ,BootstrapPrimitiveChartHistory.Data h 1 C n ts A θ ∧
        θ 0=0 ∧ (∀p:ℕ→Circle,Matched C r h H p → Circle.exp (θ (ts/τ))=p n) ∧
        Auxiliary y ∧ (e:Plane)=ExitMap.exitDirection y ∧
        ∃Θ:ℝ,Circle.exp Θ=e ∧ |Θ-(θ 0-tout/τ+Lemma510.phaseShift C r)|<ε ∧
          ‖y-referenceState r e‖<ε ∧ error h r n tout e<ε := by
  intro ε hε
  have htiny:0<ε/4:=by positivity
  filter_upwards [BootstrapPositivePhase.on_section h3 hr B hB P hU hδ htiny,
    BootstrapOutgoingEntryLocalization.eventually_ordinary h3 hr B hU hδ ha hk htiny,
    at_outgoing h3 hr B hU hδ ha hk hK htiny] with L hphase hclock hnear
  intro H tout ψ N n hq h w hg hp hn hout
  let τ:=tau q L n
  let p:=hg.2.2.choose
  let e₀:=p n*r.baseDirection
  let e:=turn h n tout
  have hm:Matched C r h H p:=hg.2.2.choose_spec.1
  obtain ⟨ts,hts,hit,htime,_⟩:=hclock hg hn hout p hm
  obtain ⟨A,hA,θ,hData,h0,hmatch,hθ⟩:=hphase hg hp hn hit
  have hh:=hnear hg hn.le hout p hm
  let a:=θ (ts/τ)+Complex.arg (r.baseDirection:Plane)
  have he₀:Circle.exp a=e₀:=by rw [show a=_ from rfl,Circle.exp_add,hmatch p hm,Circle.exp_arg]
  obtain ⟨Θ,hΘ,hΘa⟩:=Lemma510.lift_near he₀ hh.2.2.2.1
  have ht:ε/4<ε:=by linarith only [hε]
  refine ⟨ts,hts,hit,htime.trans ht,A,hA,θ,hData,h0,hmatch,hh.1,hh.2.1,Θ,hΘ,?_,
    hh.2.2.2.2.1.trans ht,hh.2.2.2.2.2.trans ht⟩
  have htime':|(tout-ts)/τ-r.Ta|<ε/4:=htime
  rw [sub_div] at htime'
  change |θ (ts/τ)-(θ 0-ts/τ+PhasePrimitive.P C.hStar)|<ε/4 at hθ
  dsimp only [a] at hΘa
  dsimp only [Lemma510.phaseShift]
  rw [abs_lt] at hθ htime' hΘa ⊢
  constructor <;> linarith only [hθ.1,hθ.2,htime'.1,htime'.2,hΘa.1,hΘa.2,hε]

end EulerLean.Patch
