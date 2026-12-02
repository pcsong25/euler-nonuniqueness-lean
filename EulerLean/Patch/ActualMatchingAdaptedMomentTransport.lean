import EulerLean.Patch.InteriorParameterScalarTransport
import EulerLean.Patch.AdaptedParameterScalarC0
import EulerLean.Patch.AdaptedInteriorTube
import EulerLean.Patch.MovingMatchingScalarC1

/-!
# Original adapted moment transport from an actual matching exterior field

Source PDF pp.78--79. The original normalized arbitrary-velocity RLF and
exact finite-tag transports derive every original raw centroid's AC.
The literal point/exterior scalar is C0 on the full closed support tube
from the prescribed stream's actual C0/spatial derivative data. Genuine
matching to a joint C1, spatially smooth divergence-free EXTERNAL field
on the interior moving receiver gives the SAME scalar's interior C1.
Actual compact interior tubes are constructed from original geometry.

The given exterior stream/velocity is GENERIC and belongs to the modeled
finite point family. No decomposition of the transporting velocity is
assumed or proved. In particular, a later source application must not
put the same companion fields into both this exterior and the point sum.
The separate individual-patch full-nonself material bound has a different
scope and is not used here.

Only genuine temporal L1 of the ORIGINAL scalar's actual parameter
material rate remains an explicit analytic budget. No moment AC, PDE,
jet, tube certificate, scalar regularity or prescribed-stream time jet
is an input. Initial and every closed-time physical/rotated weighted
integrals precede their SAME-density 24th-moment identity and FTC.
Global integrability of separately split parameter/spatial derivatives,
quantitative moment growth/support and the stopped regime are not claimed.
-/

noncomputable section
namespace EulerLean.Patch.ActualMatchingAdaptedMomentTransport
open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar TransportMoment
open scoped ENNReal Topology

theorem moment_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    (htransport : ∀ j, Flow.ExactTransport (μ j) (μ₀ j) X)
    (hμ₀ : ∀ j, Integrable (μ₀ j) volume) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {M : ℝ} (hM : 0 ≤ M) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ M)
    {θ Ω : ℝ → ℝ} (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1)
    (i : ι) {R r ell : ℝ} (hr : 0 < r) (hell : 0 < ell) (hrl : r ≤ ell / 16) (hRr : R < r)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, j ≠ i → ell ≤ ‖centroid (μ i) t-centroid (μ j) t‖)
    {Ψ : ℝ × Plane → ℝ} (hΨ : Continuous Ψ)
    (hΨSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ψ (t,x)))
    (hGΨ : Continuous (fun p : ℝ × Plane => fderiv ℝ (fun x => Ψ (p.1,x)) p.2))
    {V : ℝ × Plane → Plane}
    (hV : ContDiffOn ℝ 1 V {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) 1 ∧
      p.2 ∈ Metric.ball (centroid (μ i) p.1) r})
    (hVSlice : ∀ t ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => V (t,x)) (Metric.ball (centroid (μ i) t) r))
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball (centroid (μ i) t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (fun y => V (t,y)) x).toLinearMap=0)
    (hmatch : ∀ p : ℝ × Plane, p.1 ∈ Ioo (0 : ℝ) 1 →
      p.2 ∈ Metric.ball (centroid (μ i) p.1) r → StreamTestDerivatives.streamTest Ψ p=V p)
    (hRate : Integrable (ParameterScalarTransport.rate (scalar ε i Ψ)
      (parameterPath (fun j => centroid (μ j)) θ Ω) (μ i) u) timeMeasure) :
    let b := fun j => centroid (μ j)
    let a := parameterPath b θ Ω
    let P := scalar ε i Ψ
    (∀ j, AbsolutelyContinuousOnInterval (b j) 0 1) ∧
      Integrable (fun x : Plane => μ₀ i x*P (a 0,x)) volume ∧
      AbsolutelyContinuousOnInterval (ParameterScalarTransport.moment P a (μ i)) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (ParameterScalarTransport.moment P a (μ i))
          (ParameterScalarTransport.rate P a (μ i) u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => μ i t x*P (a t,x)) volume ∧
        ParameterScalarTransport.moment P a (μ i) t=(∫ x : Plane, μ₀ i x*P (a 0,x))+
          ∫ s in 0..t, ParameterScalarTransport.rate P a (μ i) u s ∧
        let Pt := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t,x))
        Integrable (fun y : Plane => CenteredRotatingDensity.density (μ i t) (b i t) (θ t) y*
          adaptedPower Pt (b i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
        ParameterScalarTransport.moment P a (μ i) t=
          HighMomentInterpolation.adaptedMoment (CenteredRotatingDensity.density (μ i t) (b i t) (θ t))
            Pt (b i t) (θ t) (ε i) (Ω t) := by
  let b : ι → ℝ → Plane := fun j => centroid (μ j)
  have hb (j : ι) : AbsolutelyContinuousOnInterval (b j) 0 1 :=
    (centroid_transport hflow (htransport j) (hμ₀ j) (hc j) (hμ j) hu hM hspeed).2.1
  have ha := ac_parameterPath hb hθ hΩ
  let U : Set (ℝ × Plane) := {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Metric.ball (b i p.1) r}
  have hbC : ContinuousOn (b i) (Ioo (0 : ℝ) 1) :=
    (show ContinuousOn (b i) (Icc (0 : ℝ) 1) from by
      simpa only [uIcc_of_le zero_le_one] using (hb i).continuousOn).mono Ioo_subset_Icc_self
  have hDist : ContinuousOn (fun p : ℝ × Plane => dist p.2 (b i p.1)) (Ioo (0 : ℝ) 1 ×ˢ univ) :=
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
  have hK := AdaptedMomentTransport.isCompact_tube hb hθ hΩ i R
  have hKsub : AdaptedMomentTransport.tube b θ Ω i R ⊆ domain i (univ : Set (ℝ × Plane)) :=
    AdaptedMomentTransport.tube_subset_domain i hr hell hrl hRr hsep (fun _ _ _ _ => mem_univ _)
  have hPC0 := AdaptedParameterScalarC0.continuousOn_scalar ε i (U := univ) hΨ.continuousOn
    (fun p _ => (hΨSlice p.1).differentiable (by simp) p.2) hGΨ.continuousOn
  have hLocalTube (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (c : ℝ) (hc : c ∈ Ioo (0 : ℝ) 1) (_hac : a ≤ c) :
      ∃ K : Set (Parameters ι × Plane), IsCompact K ∧ K ⊆ domain i U ∧
        ∀ t ∈ Icc a c, ∀ᵐ x ∂(volume : Measure Plane), μ i t x≠0 →
          (parameterPath b θ Ω t,x) ∈ K := by
    have hTime (t : ℝ) (ht : t ∈ Icc a c) : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le ha.1 ht.1,lt_of_le_of_lt ht.2 hc.2⟩
    exact AdaptedInteriorTube.exists_local_tube hb hθ hΩ i ha hc hr hell hrl hRr
      (fun t ht => hsep t (Ioo_subset_Icc_self (hTime t ht)))
      (fun t ht x hx => ⟨hTime t ht,by simpa only [Metric.mem_ball,dist_eq_norm] using hx⟩)
      (fun t ht => hs t (Ioo_subset_Icc_self (hTime t ht)))
  have hm := InteriorParameterScalarTransport.moment_transport (isOpen_domain i hU) hC1 ha
    hflow (htransport i) (hμ₀ i) (hc i) (hμ i) hu hM hspeed hK (hPC0.mono hKsub)
    (fun t ht => AdaptedMomentTransport.ae_mem_tube (b := b) (θ := θ) (Ω := Ω) i ht (hs t ht))
    hLocalTube hRate
  refine ⟨hb,hm.1,hm.2.1,hm.2.2.1,fun t ht => ?_⟩
  have htest := hm.2.2.2 t ht
  have hrot := AdaptedMomentTransport.moment_eq_rotated_adapted ε (μ i) b θ Ω i Ψ t htest.1
  exact ⟨htest.1,htest.2,hrot.1,hrot.2⟩

end EulerLean.Patch.ActualMatchingAdaptedMomentTransport
