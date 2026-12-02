import EulerLean.Patch.IntervalInteriorParameterTransport
import EulerLean.Patch.AdaptedParameterScalarC0
import EulerLean.Patch.IntervalAdaptedInteriorTube
import EulerLean.Patch.MovingMatchingScalarC1

/-!
# Actual matching adapted moments on the ORIGINAL positive physical interval

Original arbitrary-velocity RLF and exact finite-tag transport derive ALL
original physical raw centroids' AC. The unchanged parameterPath has first
coordinate EXACTLY t, never the normalized time s. Existing physical-tube
calculus proves its full closed compact support tube and every genuine
compact INTERIOR tube before scalar transport is applied.

The original prescribed stream needs only global C0, smooth spatial
slices and actual spatial derivative C0. Matching to a genuine joint C1,
spatially smooth divergence-free EXTERNAL velocity on the interior moving
receiver gives literal scalar C1; closed scalar C0 follows independently.
Only genuine original physical material-rate L1 remains an analytic budget.

The scalar keeps all modeled point streams, circulation, phase and 24th
power. The exterior is generic for that modeled family: no actual-u
splitting or cancellation is claimed, and an application must not count
the same companions in BOTH exterior and point sum. No Pe time jet,
endpoint jet, moment AC/FTC, scalar/tube certificate or global split-jet
integrability is supplied as an input. All returned weighted integrals,
AE jets, AC and EVERY closed-time FTC use SAME original density/maps/time;
true MP coordinates identify its SAME rotated 24th moment. Source pp.78--79.
Quantitative growth/support and the common stopped regime remain separate.
-/

noncomputable section
namespace EulerLean.Patch.IntervalActualMatchingAdaptedMomentTransport
open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar TransportMoment
open scoped ENNReal Topology

theorem moment_transport {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0<T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ j, Flow.ExactTransportOn T (μ j) (μ₀ j) X)
    (hμ₀ : ∀ j, Integrable (μ₀ j) volume) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {M : ℝ} (hM : 0 ≤ M) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ M)
    {θ Ω : ℝ → ℝ} (hθ : AbsolutelyContinuousOnInterval θ 0 T) (hΩ : AbsolutelyContinuousOnInterval Ω 0 T)
    (i : ι) {R r ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t-centroid (μ j) t‖)
    {Ψ : ℝ × Plane → ℝ} (hΨ : Continuous Ψ)
    (hΨSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ (t,x)))
    (hGΨ : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => Ψ (p.1,x)) p.2))
    {V : ℝ × Plane → Plane}
    (hV : ContDiffOn ℝ 1 V {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧
      p.2 ∈ Metric.ball (centroid (μ i) p.1) r})
    (hVSlice : ∀ t ∈ Ioo (0 : ℝ) T,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball (centroid (μ i) t) r))
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Metric.ball (centroid (μ i) t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0)
    (hmatch : ∀ p : ℝ × Plane, p.1 ∈ Ioo (0 : ℝ) T →
      p.2 ∈ Metric.ball (centroid (μ i) p.1) r → StreamTestDerivatives.streamTest Ψ p=V p)
    (hRate : Integrable (ParameterScalarTransport.rate (scalar ε i Ψ)
      (parameterPath (fun j => centroid (μ j)) θ Ω) (μ i) u) ((volume : Measure ℝ).restrict (Icc 0 T))) :
    let b := fun j => centroid (μ j)
    let a := parameterPath b θ Ω
    let P := scalar ε i Ψ
    (∀ j, AbsolutelyContinuousOnInterval (b j) 0 T) ∧
      Integrable (fun x : Plane => μ₀ i x*P (a 0,x)) volume ∧
      AbsolutelyContinuousOnInterval (ParameterScalarTransport.moment P a (μ i)) 0 T ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (ParameterScalarTransport.moment P a (μ i))
          (ParameterScalarTransport.rate P a (μ i) u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ i t x*P (a t,x)) volume ∧
        ParameterScalarTransport.moment P a (μ i) t=(∫ x : Plane, μ₀ i x*P (a 0,x))+
          ∫ s in 0..t, ParameterScalarTransport.rate P a (μ i) u s ∧
        let Pt := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t,x))
        Integrable (fun y : Plane => CenteredRotatingDensity.density (μ i t) (b i t) (θ t) y*
          adaptedPower Pt (b i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
        ParameterScalarTransport.moment P a (μ i) t=
          HighMomentInterpolation.adaptedMoment (CenteredRotatingDensity.density (μ i t) (b i t) (θ t))
            Pt (b i t) (θ t) (ε i) (Ω t) := by
  let b : ι → ℝ → Plane := fun j => centroid (μ j)
  have hb (j : ι) : AbsolutelyContinuousOnInterval (b j) 0 T :=
    (IntervalCentroidTransport.centroid_transport hT hflow (htransport j) (hμ₀ j) (hc j) (hμ j) hu hM hspeed).2.1
  have ha := IntervalAdaptedMomentTransport.ac_parameterPath hT hb hθ hΩ
  let U : Set (ℝ × Plane) := {p | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (b i p.1) r}
  have hbC : ContinuousOn (b i) (Ioo (0 : ℝ) T) :=
    (show ContinuousOn (b i) (Icc (0 : ℝ) T) from by
      simpa only [uIcc_of_le hT.le] using (hb i).continuousOn).mono Ioo_subset_Icc_self
  have hDist : ContinuousOn (fun p : ℝ × Plane => dist p.2 (b i p.1)) (Ioo (0 : ℝ) T ×ˢ univ) :=
    continuous_dist.comp_continuousOn
      (continuousOn_snd.prodMk (hbC.comp continuousOn_fst (fun _ hp => hp.1)))
  have hU : IsOpen U := by
    have hOpen := hDist.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ)
      (isOpen_Iio : IsOpen (Iio r))
    convert! hOpen using 1
    ext p
    simp only [U,mem_ofPred_eq,mem_inter_iff,mem_prod,mem_univ,and_true,mem_preimage,mem_Iio,Metric.mem_ball]
  have hC1 := MovingMatchingScalarC1.contDiffOn_scalar ε i hU hV hVSlice hdiv
    (fun t _ => (hΨSlice t).differentiable (by simp) |>.differentiableOn) hmatch
  have hK := IntervalAdaptedMomentTransport.isCompact_tube hT hb hθ hΩ i R
  have hKsub : IntervalAdaptedMomentTransport.tube b θ Ω i T R ⊆ domain i (univ : Set (ℝ × Plane)) :=
    IntervalAdaptedMomentTransport.tube_subset_domain i hr hell hrl hRr hsep (fun _ _ _ _ => mem_univ _)
  have hPC0 := AdaptedParameterScalarC0.continuousOn_scalar ε i (U := univ) hΨ.continuousOn
    (fun p _ => (hΨSlice p.1).differentiable (by simp) p.2) hGΨ.continuousOn
  have hLocalTube (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) T) (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) T) (_hac : a ≤ c) :
      ∃ K : Set (Parameters ι × Plane), IsCompact K ∧ K ⊆ domain i U ∧
        ∀ t ∈ Icc a c, ∀ᵐ x ∂(volume : Measure Plane), μ i t x≠0 →
          (parameterPath b θ Ω t,x) ∈ K := by
    have hTime (t : ℝ) (ht : t ∈ Icc a c) : t ∈ Ioo (0 : ℝ) T :=
      ⟨lt_of_lt_of_le ha.1 ht.1,lt_of_le_of_lt ht.2 hc.2⟩
    exact IntervalAdaptedInteriorTube.exists_local_tube hT hb hθ hΩ i ha hc hr hell hrl hRr
      (fun t ht => hsep t (Ioo_subset_Icc_self (hTime t ht)))
      (fun t ht x hx => ⟨hTime t ht,by simpa only [Metric.mem_ball,dist_eq_norm] using hx⟩)
      (fun t ht => hs t (Ioo_subset_Icc_self (hTime t ht)))
  have hm := IntervalInteriorParameterTransport.moment_transport hT (isOpen_domain i hU) hC1 ha
    hflow (htransport i) (hμ₀ i) (hc i) (hμ i) hu hM hspeed hK (hPC0.mono hKsub)
    (fun t ht => IntervalAdaptedMomentTransport.ae_mem_tube (b := b) (θ := θ) (Ω := Ω) i ht (hs t ht))
    hLocalTube hRate
  refine ⟨hb,hm.1,hm.2.1,hm.2.2.1,fun t ht => ?_⟩
  have htest := hm.2.2.2 t ht
  have hrot := AdaptedMomentTransport.moment_eq_rotated_adapted ε (μ i) b θ Ω i Ψ t htest.1
  exact ⟨htest.1,htest.2,hrot.1,hrot.2⟩

end EulerLean.Patch.IntervalActualMatchingAdaptedMomentTransport
