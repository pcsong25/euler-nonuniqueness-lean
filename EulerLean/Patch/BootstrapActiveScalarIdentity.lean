import EulerLean.Patch.BootstrapSignedSectionTime

/-! The normalized signed variation identity on an arbitrary closed prefix
for its supplied real phase. The two absolute prices below belong to the
physical entrance and remainder on that same path. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapActiveScalarIdentity
open Set MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapFiniteMaterial
open BootstrapRegimeGeometry BootstrapRegimeComparison BootstrapOutgoingPairReference BootstrapChartMaterial
open CurrentWeightedDifferenceIntegral BootstrapReceiverEquation BootstrapMeasuredSectionAmplitude

theorem abs_primitive {a f:ℝ→ℝ} {s:ℝ} (hs:0≤s) :
    |∫v in 0..s,weight a v*f v|≤∫v in 0..s,weight a v*|f v| := by
  have hb:=intervalIntegral.abs_integral_le_integral_abs (f:=fun v=>weight a v*f v) (μ:=volume) hs
  simpa only [abs_mul,show ∀v,|weight a v|=weight a v from fun _=>abs_of_pos (Real.exp_pos _)] using hb

theorem normalized {q L te S θ:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {r:Definition41.Reference} {Φ:Phases n} (hL:0<L) (hw:BootstrapReceiverNativeSystem.Weighted h r n te S θ Φ)
    {s:ℝ} (hs:s∈Icc (0:ℝ) S) :
    let σ:=epsilon q L n
    let W:=weight (nativeRate h n te)
    let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n)
      (BootstrapSignedSectionTime.phase h n te θ Φ)
    let F:=∫v in 0..s,W v*f v
    let R:=residual h r n te θ Φ
    W s*physical h n te s/σ=physical h n te 0/σ+F+(∫v in 0..s,W v*R v)/σ ∧
      |W s*physical h n te s/σ-F|≤|physical h n te 0|/σ+(∫v in 0..s,W v*|R v|)/σ := by
  let σ:=epsilon q L n
  let a:=nativeRate h n te
  let W:=weight a
  let ψ:=BootstrapSignedSectionTime.phase h n te θ Φ
  let f:=ReceiverCoefficient.actualForcing (normalizedShift r) (timeRatio q L n) ψ
  let F:=∫v in 0..s,W v*f v
  let R:=residual h r n te θ Φ
  let J:=∫v in 0..s,W v*R v
  have hσ:0<σ:=epsilon_pos hL q n
  have hphase:MaterialReceiverSectionPhase.relative (canonicalTags h 1) n te θ (Φ (Fin.last n) 0)=ψ:=by
    rw [MaterialReceiverSectionPhase.relative,BootstrapMeasuredReceiverSystem.true_line];rfl
  have hId:=hw.2.2.2 s hs
  rw [hphase] at hId
  change W s*physical h n te s=physical h n te 0+σ*F+J at hId
  dsimp only
  constructor
  · change W s*physical h n te s/σ=physical h n te 0/σ+F+J/σ
    rw [hId];field_simp
  · have hh:W s*physical h n te s/σ-F=(physical h n te 0+J)/σ:=by rw [hId];field_simp;ring
    rw [hh,abs_div,abs_of_pos hσ]
    apply (div_le_div_of_nonneg_right (abs_add_le _ _) hσ.le).trans
    rw [add_div]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_primitive (a:=a) (f:=R) hs.1) hσ.le)

end EulerLean.Patch.BootstrapActiveScalarIdentity
