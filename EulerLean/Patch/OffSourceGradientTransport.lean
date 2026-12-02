import EulerLean.Patch.IntervalParameterTransport
import EulerLean.Foundation.KernelSecondDifference

/-!
# Actual off-source kernel-gradient material transport

Source: the exact-transport identity in Lemma 4.2, PDF p.31. For every
fixed real linear functional L and vector v, the scalar test is the
actual L(DK(x-y)v) on the off-pole tube. Its local C1 regularity and full
jet are DERIVED from the physical reciprocal kernel. A genuine compact
test extension is then constructed inside the existing local-parameter
transport theorem, with both values and first jets preserved.

For the SAME original RLF, transported density and AC observer a, the
weighted moment is AC and has a genuine material FTC at EVERY closed
time. Its derivative is identified almost everywhere in the interior as
an integral of L(D^2K(a-y)[a'-u]v). Initial/current weighted integrability
and temporal rate integrability precede the FTC. The finite coarse speed
is an explicit qualitative transport hypothesis, not the material bound
or a source self-speed estimate.

The density may be signed. No circulation divisor, clock change, new
observer, prescribed time derivative, or restarted disk age is introduced.
The conclusion is the family of scalar-tested operator laws for all L,v;
it does not assert joint spacetime C1 or C-infinity exterior regularity.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceGradientTransport
open Set Filter MeasureTheory Euler KernelGradient KernelSecondOperator
open scoped ENNReal Topology

def offDiagonal : Set (Plane × Plane) := {p | p.1-p.2 ≠ 0}

theorem isOpen_offDiagonal : IsOpen offDiagonal :=
  isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const

def gradientTest (L : Plane →L[ℝ] ℝ) (v : Plane) (p : Plane × Plane) : ℝ :=
  L (gradient (p.1-p.2) v)

theorem contDiffOn_gradientTest (L : Plane →L[ℝ] ℝ) (v : Plane) :
    ContDiffOn ℝ 1 (gradientTest L v) offDiagonal := by
  intro p hp
  have ha : ContDiffAt ℝ 1 (fun q : Plane × Plane => star (q.1-q.2)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p (contDiffAt_fst.sub contDiffAt_snd)
  have hc : ContDiffAt ℝ 1 (fun q : Plane × Plane => -Complex.I/(star (q.1-q.2))^2) p :=
    by
      simpa only [div_eq_mul_inv] using!
        (contDiffAt_const (c := (-Complex.I : Plane))).mul
          ((ha.pow 2).inv (pow_ne_zero 2 (star_ne_zero.mpr hp)))
  have hh := L.contDiff.contDiffAt.comp p (hc.mul (contDiffAt_const (c := star v)))
  exact hh.contDiffWithinAt

theorem fderiv_gradientTest_apply (L : Plane →L[ℝ] ℝ) (v : Plane)
    {p : Plane × Plane} (hp : p ∈ offDiagonal) (q : Plane × Plane) :
    fderiv ℝ (gradientTest L v) p q = L (secondOperator (p.1-p.2) (q.1-q.2) v) := by
  have hd : HasFDerivAt (fun q : Plane × Plane => q.1-q.2)
      ((ContinuousLinearMap.fst ℝ Plane Plane)-(ContinuousLinearMap.snd ℝ Plane Plane)) p :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hA := (KernelSecondOperator.hasFDerivAt_gradient hp).comp p hd
  have hv := (ContinuousLinearMap.apply ℝ Plane v).hasFDerivAt.comp p hA
  have hL := L.hasFDerivAt.comp p hv
  change fderiv ℝ (fun q : Plane × Plane => L (gradient (q.1-q.2) v)) p q = _
  exact congrArg (fun A : (Plane × Plane) →L[ℝ] ℝ => A q) hL.fderiv

/-- Value agreement with the actual original kernel derivative, at
EVERY active pair in the off-pole tube. -/
theorem gradientTest_eq_fderiv_kernel (L : Plane →L[ℝ] ℝ) (v : Plane)
    {p : Plane × Plane} (hp : p ∈ offDiagonal) :
    gradientTest L v p = L (fderiv ℝ kernel (p.1-p.2) v) := by
  rw [KernelGradient.fderiv_kernel hp]
  rfl

/-- Full first-jet agreement with the actual iterated real derivative.
This identifies the material direction without an assigned derivative. -/
theorem fderiv_gradientTest_apply_kernel (L : Plane →L[ℝ] ℝ) (v : Plane)
    {p : Plane × Plane} (hp : p ∈ offDiagonal) (q : Plane × Plane) :
    fderiv ℝ (gradientTest L v) p q =
      L ((fderiv ℝ (fderiv ℝ kernel) (p.1-p.2)) (q.1-q.2) v) := by
  rw [fderiv_gradientTest_apply L v hp q,KernelSecondDifference.fderiv_fderiv_kernel hp]

def moment (L : Plane →L[ℝ] ℝ) (v : Plane) (a : ℝ → Plane)
    (μ : ℝ → Plane → ℝ) (t : ℝ) : ℝ :=
  ∫ y : Plane, μ t y * L (gradient (a t-y) v)

def rate (L : Plane →L[ℝ] ℝ) (v : Plane) (a : ℝ → Plane)
    (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  ∫ y : Plane, μ t y * L (secondOperator (a t-y) (deriv a t-u t y) v)

theorem rate_eq_parameter_rate (L : Plane →L[ℝ] ℝ) (v : Plane)
    (a : ℝ → Plane) (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) {t : ℝ}
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → a t-y ≠ 0) :
    ParameterScalarTransport.rate (gradientTest L v) a μ u t = rate L v a μ u t := by
  apply integral_congr_ae
  filter_upwards [hgap] with y hy
  by_cases hz : μ t y = 0
  · simp only [ParameterScalarTransport.differentialDensity,hz,zero_mul]
  · change μ t y * fderiv ℝ (gradientTest L v) (a t,y) (deriv a t,u t y) = _
    rw [fderiv_gradientTest_apply L v (hy hz)]

/-- A transported local kernel test has its actual material law. The
compact active tube and pole separation are geometric hypotheses; the
kernel/test regularity and the temporal derivative are conclusions. -/
theorem material_transport {T : ℝ} (hT : 0 < T)
    (L : Plane →L[ℝ] ℝ) (v : Plane) {K : Set (Plane × Plane)}
    (hK : IsCompact K) (hgap : K ⊆ offDiagonal)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Plane, ‖u t y‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane),
      μ t y ≠ 0 → (a t,y) ∈ K) :
    Integrable (fun y : Plane => μ₀ y * L (gradient (a 0-y) v)) volume ∧
      Integrable (rate L v a μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (moment L v a μ) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (moment L v a μ) (rate L v a μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun y : Plane => μ t y * L (gradient (a t-y) v)) volume ∧
        moment L v a μ t = (∫ y : Plane, μ₀ y * L (gradient (a 0-y) v)) +
          ∫ s in 0..t, rate L v a μ u s := by
  have hh := IntervalParameterTransport.moment_transport_local hT hK isOpen_offDiagonal hgap
    (contDiffOn_gradientTest L v) ha hflow htransport hμ₀ hc hμ hu hU hspeed hTube
  have hmEq : ParameterScalarTransport.moment (gradientTest L v) a μ = moment L v a μ := by
    funext t
    rfl
  rw [hmEq] at hh
  have he (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ParameterScalarTransport.rate (gradientTest L v) a μ u t = rate L v a μ u t :=
    rate_eq_parameter_rate L v a μ u ((hTube t ht).mono fun y hy hn => hgap (hy hn))
  have hrate : ParameterScalarTransport.rate (gradientTest L v) a μ u
      =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)] rate L v a μ u :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => he t ht
  refine ⟨hh.1, hh.2.1.congr hrate, hh.2.2.1, ?_, ?_⟩
  · filter_upwards [hh.2.2.2.1,ae_restrict_mem measurableSet_Ioo] with t ht htm
    simpa only [← he t ⟨htm.1.le,htm.2.le⟩] using ht
  · intro t ht
    obtain ⟨hi,hFTC⟩ := hh.2.2.2.2 t ht
    refine ⟨hi, ?_⟩
    change moment L v a μ t = _ at hFTC
    have hInt : (∫ s in 0..t, ParameterScalarTransport.rate (gradientTest L v) a μ u s) =
        ∫ s in 0..t, rate L v a μ u s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact he s ⟨hs.1,hs.2.trans ht.2⟩
    rw [hInt] at hFTC
    exact hFTC

end EulerLean.Patch.OffSourceGradientTransport
