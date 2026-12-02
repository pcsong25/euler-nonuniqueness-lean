import EulerLean.Patch.BootstrapSectionForcingCoefficient
import EulerLean.Patch.BootstrapMeasuredReceiverSystem

/-! Variation of constants at the actual first positive section.
The measured physical line and the donor scattering angle determine
the forcing coefficient. Entrance and full residual prices stay explicit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapMeasuredSectionAmplitude
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapSectionTimes BootstrapRegimeGeometry Definition41 BootstrapChartMaterial BootstrapOutgoingPairReference
open BootstrapReceiverEquation CurrentWeightedDifferenceIntegral SourceNormalizationJetsC1 BootstrapScatteringDirection
open BootstrapSectionDelayEndpoint BootstrapRegimeComparison BootstrapAdjacentLine

def residual {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (r:Reference) (n:ℕ) (te θ:ℝ)
    (Φ:Phases n) (v:ℝ) : ℝ :=
  let μ:=canonicalTags h
  let φ:=Φ (Fin.last n)
  MaterialReceiverExpandingEquation.comparison q L te n (fun m=>(h.evolution m).vorticity) μ φ v+
    ActualReceiverInnerForcing.inner q L te N n μ φ (normalizedShift r) θ (φ 0) v

theorem eventually_amplitude_of_zero {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hK:1024≤C.Kout) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq},
      Regime C B r h H → BootstrapDonorImpulse.InitiallyZero h → ∀n<N,BootstrapSectionChartOrigin.AtOrigin h n → ∃(Φ:Phases n) (G:Graphs n),
      ∀{te ts:ℝ},outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        positive q L N n H C.hStar C.Rout (tags h)=some ts →
        At C B h n Φ G te ts ∧
        (∀v∈Icc (0:ℝ) ((ts-te)/tau q L n),At C B h n Φ G te (time te (tau q L n) v)) ∧
        ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
        let S:=(ts-te)/tau q L n
        let W:=weight (nativeRate h n te)
        let ψ:=θ+Φ (Fin.last n) 0 te+Real.pi/4-2*Complex.arg (mean h 1 n te-mean h 1 (n+1) te)
        let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
        let R:=residual h r n te θ Φ
        let A:=amplitude h n te S C.hStar
        let σ:=epsilon q L n
        (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
        A=physical h n te 0/σ+(∫v in 0..S,W v*f v)+(∫v in 0..S,W v*R v)/σ ∧
        |A-SignedCoefficient.H ψ| < |physical h n te 0| /σ+(∫v in 0..S,W v*|R v|)/σ+ε := by
  obtain ⟨_,_,hSys⟩:=BootstrapMeasuredReceiverSystem.eventually_on_regime_of_zero h3 hr hK hU hδ ha hk
  filter_upwards [hSys B 1 zero_lt_one,BootstrapSectionForcingCoefficient.eventually_model_of_origin h3 hr
    (by linarith only [hK]) B hB hU hδ hε,eventually_gt_atTop (0:ℝ)] with L hsys hmodel hl
  intro H N hq h hg hzero n hn hp
  obtain ⟨Φ,G,hpre⟩:=hsys hg hzero n hn
  refine ⟨Φ,G,?_⟩
  intro te ts hd hit
  let S:=(ts-te)/tau q L n
  let W:=weight (nativeRate h n te)
  let σ:=epsilon q L n
  let A:=amplitude h n te S C.hStar
  have hσ:0<σ:=epsilon_pos hl q n
  have ht:=(BootstrapFiniteSections.positive_iff h h3 hg.2.2.choose_spec.2.1.1 hn hd).mp hit
  have hS:0≤S:=div_nonneg (sub_nonneg.mpr ht.1.1) (tau_pos q L n).le
  have he:time te (tau q L n) S=ts:=by dsimp only [time,S];rw [mul_div_cancel₀ _ (tau_pos q L n).ne'];ring
  have hc:=hpre hd hS (he.trans_le ht.1.2) (BootstrapPositiveSection.chart_before hn hit he.le)
  have hall (v:ℝ) (hv:v∈Icc (0:ℝ) S):At C B h n Φ G te (time te (tau q L n) v):=by
    have hstop:time te (tau q L n) v≤ts:=(add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2
      (tau_pos q L n).le)).trans_eq he
    exact (hpre hd hv.1 (hstop.trans ht.1.2) (BootstrapPositiveSection.chart_before hn hit hstop)).1
  refine ⟨he ▸ hc.1,hall,?_⟩
  intro θ hθ
  let ψ:=θ+Φ (Fin.last n) 0 te+Real.pi/4-2*Complex.arg (mean h 1 n te-mean h 1 (n+1) te)
  let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
  let R:=residual h r n te θ Φ
  let F:=∫v in 0..S,W v*f v
  let J:=∫v in 0..S,W v*R v
  obtain ⟨hdir,hψ,_,hw,_⟩:=hc.2.2.2.2 θ hθ
  have hident:=hw.2.2.2 S ⟨hS,le_rfl⟩
  rw [hψ] at hident
  change W S*physical h n te S=physical h n te 0+σ*F+J at hident
  have hcross:physical h n te S=C.hStar:=by rw [physical,he,ht.2.1]
  rw [hcross] at hident
  have hEq:A=physical h n te 0/σ+F+J/σ:=by
    change σ⁻¹*C.hStar*W S=_
    calc
      _=σ⁻¹*(W S*C.hStar):=by ring
      _=_:=by rw [hident];field_simp [hσ.ne']
  refine ⟨hdir,hEq,?_⟩
  have hF:= (hmodel hg hp hn hd hit ψ).2
  have hJ:|J|≤∫v in 0..S,W v*|R v|:=by
    have hu:=intervalIntegral.abs_integral_le_integral_abs (f:=fun v=>W v*R v) (μ:=volume) hS
    simpa only [abs_mul,show ∀v,|W v|=W v from fun _=>abs_of_pos (Real.exp_pos _)] using hu
  change |A-SignedCoefficient.H ψ|<_
  rw [hEq,show physical h n te 0/σ+F+J/σ-SignedCoefficient.H ψ=
    (physical h n te 0/σ+(F-SignedCoefficient.H ψ))+J/σ by ring]
  have hnorm:|physical h n te 0/σ+(F-SignedCoefficient.H ψ)+J/σ|≤
      |physical h n te 0|/σ+|F-SignedCoefficient.H ψ|+|J|/σ:=by
    have hh:= (abs_add_le (physical h n te 0/σ+(F-SignedCoefficient.H ψ)) (J/σ)).trans
      (add_le_add (abs_add_le (physical h n te 0/σ) (F-SignedCoefficient.H ψ)) (le_refl |J/σ|))
    simpa only [abs_div,abs_of_pos hσ] using hh
  change |F-SignedCoefficient.H ψ|<ε at hF
  linarith only [hnorm,hF,div_le_div_of_nonneg_right hJ hσ.le]


theorem eventually_amplitude {q:ℝ} (h3:3≤q) {C:BootstrapRegimeGeometry.Constants} {r:Reference}
    (hr:r.valid C) (hK:1024≤C.Kout) (B:BootstrapRegimeComparison.Constants) (hB:B.admissible)
    (P:ℝ) (hU:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    {ε:ℝ} (hε:0<ε) :
    ∀ᶠ L:ℝ in atTop,∀{H θ₀:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq} {w:VortexState},
      Regime C B r h H → Prepared h P w θ₀ → ∀n<N,∃(Φ:Phases n) (G:Graphs n),
      ∀{te ts:ℝ},outgoing q L N (n+1) H C.hStar C.Rout (tags h)=some te →
        positive q L N n H C.hStar C.Rout (tags h)=some ts →
        At C B h n Φ G te ts ∧ ∀θ:ℝ,Circle.exp θ=turn h (n+1) te →
        let S:=(ts-te)/tau q L n
        let W:=weight (nativeRate h n te)
        let ψ:=θ+Φ (Fin.last n) 0 te+Real.pi/4-2*Complex.arg (mean h 1 n te-mean h 1 (n+1) te)
        let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
        let R:=residual h r n te θ Φ
        let A:=amplitude h n te S C.hStar
        let σ:=epsilon q L n
        (Circle.exp θ:Plane)=ExitMap.exitDirection (centered h 1 (n+1) te) ∧
        A=physical h n te 0/σ+(∫v in 0..S,W v*f v)+(∫v in 0..S,W v*R v)/σ ∧
        |A-SignedCoefficient.H ψ| < |physical h n te 0| /σ+(∫v in 0..S,W v*|R v|)/σ+ε := by
  filter_upwards [eventually_amplitude_of_zero h3 hr hK B hB hU hδ ha hk hε,BootstrapSectionChartOrigin.eventually_prepared h3 P] with L hgen hinit
  intro H θ₀ N hq h w hg hp n hn
  obtain ⟨Φ,G,hh⟩:=hgen hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp) n hn (hinit hp hn)
  refine ⟨Φ,G,?_⟩
  intro te ts hd hit
  exact ⟨(hh hd hit).1,(hh hd hit).2.2⟩

end EulerLean.Patch.BootstrapMeasuredSectionAmplitude
