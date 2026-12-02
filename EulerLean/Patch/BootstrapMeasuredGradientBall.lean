import EulerLean.Patch.Proposition52Measured

/-! The measured (5.3) expansion on any fixed receiver ball. Real representatives of
its outgoing direction give the same signed model tensor. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredGradientBall
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapAdjacentLine SourceNormalizationJetsC1 BootstrapScatteringDirection BootstrapMeasuredOutgoingSection
open BootstrapUpperGradientDifference

theorem eventually_on_prefix {q:ℝ} (h3:3≤q) {C:Constants} {r:Reference} (hr:r.valid C)
    (hK:1024≤C.Kout) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {W:ℝ} (hW:0≤W) :
    ∃A≥(1:ℝ),∀B:BootstrapRegimeComparison.Constants,∀ᶠ L:ℝ in atTop,∀{N n:ℕ} {hq:1<q}
      {h:Pair q L N hq} {H te S:ℝ},Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → n<N →
      outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te → 0≤S → time te (tau q L n) S≤H →
      ∀θ:ℝ,Circle.exp θ=turn h (n+1) te → ∀s∈Icc (0:ℝ) S,let t:=time te (tau q L n) s
        let E:=error h r (n+1) te (turn h (n+1) te)+(eta q L (n+1))^2
        ∀x∈Metric.closedBall (mean h 1 n t) (W*d q L n),∀y∈Metric.closedBall (mean h 0 n t) (W*d q L n),
          Expansion h r n t (te/tau q L n) s θ E A x y := by
  obtain ⟨A,hA,z,hz,all⟩:=BootstrapDirectionalUpper.exists_bound_of_zero h3 C hr.1 (by linarith only [hK]) hU hδ ha hk r W hW
  refine ⟨A,hA,?_⟩
  intro B
  filter_upwards [all,at_outgoing h3 hr B hU hδ ha hk hK hz] with L gen hentry
  intro N n hq h H te S hg hzero hn hit hS hend θ hθ s hs
  let e:=turn h (n+1) te
  let ρ:=timeRatio q L n
  have hρ:0<ρ:=timeRatio_pos q L n
  have htime (s:ℝ):time te (tau q L (n+1)) (s/ρ)=time te (tau q L n) s:=by
    change te+tau q L (n+1)*(s/(tau q L (n+1)/tau q L n))=te+tau q L n*s
    field_simp [(tau_pos q L (n+1)).ne',(tau_pos q L n).ne']
  have hnear:=hentry hg hn hit hg.2.2.choose hg.2.2.choose_spec.1
  have he:Circle.exp (Complex.arg (e:Plane))=e:=Circle.exp_arg e
  have hm:ReceiverCoefficient.actualMoment (BootstrapOutgoingPairReference.normalizedShift r) ρ (Complex.arg (e:Plane)) s=
      ReceiverCoefficient.actualMoment (BootstrapOutgoingPairReference.normalizedShift r) ρ θ s:=by
    simp only [ReceiverCoefficient.actualMoment,he,hθ,e]
  have hh:=gen hg hzero hn hit (div_nonneg hS hρ.le) ((htime S).le.trans hend) e
    hnear.2.2.2.2.2.le (s/ρ) ⟨div_nonneg hs.1 hρ.le,div_le_div_of_nonneg_right hs.2 hρ.le⟩
  dsimp only at hh ⊢
  rw [htime,mul_div_cancel₀ _ hρ.ne'] at hh
  intro x hx y hy
  have hval:=hh x hx y hy
  dsimp only [ρ] at hm
  simpa only [Expansion,hm,e] using hval

end EulerLean.Patch.BootstrapMeasuredGradientBall
