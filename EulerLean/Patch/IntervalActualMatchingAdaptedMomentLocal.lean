import EulerLean.Patch.IntervalLocalInteriorParameterScalarTransport
import EulerLean.Foundation.LocalL1MomentContinuity
import EulerLean.Euler.RegularFlowStrongTransport
import EulerLean.Patch.AdaptedParameterScalarC0
import EulerLean.Patch.IntervalAdaptedInteriorTube
import EulerLean.Patch.MovingMatchingScalarC1

/-!
# Original adapted moments without a global material-rate budget

The same actual physical RLF and exact tagged transports derive strong
L1 continuity, all raw-centroid AC, and the actual full compact parameter
support tube. Literal scalar C0 there gives every weighted integral and
closed moment C0 independently of any rate budget. On every compact
interior interval the original matching scalar is genuinely C1 near its
actual support tube, so existing local transport proves original rate L1,
local moment AC and AE actual jets. No global rate L1, moment law,
endpoint derivative, stream time jet or scalar/tube oracle is assumed.

The original parameterPath has first coordinate t. The same maps,
densities, scalar, circulation, phase and rotated 24th moment are retained.
The matching V/stream are EXTERNAL to the modeled finite point family;
no physical field splitting or companion cancellation is claimed here.
-/

noncomputable section
namespace EulerLean.Patch.IntervalActualMatchingAdaptedMomentLocal
open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar TransportMoment
open scoped ENNReal Topology

theorem moment_transport_local {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0<T)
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
    :
    let b := fun j => centroid (μ j)
    let a := parameterPath b θ Ω
    let P := scalar ε i Ψ
    (∀ j, AbsolutelyContinuousOnInterval (b j) 0 T) ∧
      ContinuousOn (ParameterScalarTransport.moment P a (μ i)) (Icc (0 : ℝ) T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x : Plane => μ i t x*P (a t,x)) volume ∧
        let Pt := regularPointStream ε (fun j => b j t) i (fun x => Ψ (t,x))
        Integrable (fun y : Plane => CenteredRotatingDensity.density (μ i t) (b i t) (θ t) y*
          adaptedPower Pt (b i t) (θ t) (ε i) (Ω t) 12 y) volume ∧
        ParameterScalarTransport.moment P a (μ i) t=
          HighMomentInterpolation.adaptedMoment (CenteredRotatingDensity.density (μ i t) (b i t) (θ t))
            Pt (b i t) (θ t) (ε i) (Ω t)) ∧
      ∀ s ∈ Ioo (0 : ℝ) T, ∀ t ∈ Ioo (0 : ℝ) T, s ≤ t →
        Integrable (ParameterScalarTransport.rate P a (μ i) u)
          ((volume : Measure ℝ).restrict (Icc s t)) ∧
        AbsolutelyContinuousOnInterval (ParameterScalarTransport.moment P a (μ i)) s t ∧
        ∀ᵐ z ∂((volume : Measure ℝ).restrict (Ioo s t)),
          HasDerivAt (ParameterScalarTransport.moment P a (μ i))
            (ParameterScalarTransport.rate P a (μ i) u z) z := by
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
  let a := parameterPath b θ Ω
  let P := scalar ε i Ψ
  have haC : Continuous (fun t : Icc (0 : ℝ) T => a t) :=
    continuousOn_iff_continuous_domRestrict.mp (ha.continuousOn.mono Icc_subset_uIcc)
  have hm1 : MemLp (μ₀ i) 1 volume := memLp_one_iff_integrable.mpr (hμ₀ i)
  let m1 (t : Icc (0 : ℝ) T) : MemLp (μ i t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) hm1 t t.property).1
  have hmC : Continuous (fun t : Icc (0 : ℝ) T => (m1 t).toLp (μ i t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow (htransport i) hm1
  have hMoment := LocalL1MomentContinuity.continuous_moment hK (hPC0.mono hKsub)
    (fun t : Icc (0 : ℝ) T => a t) haC
    (fun t : Icc (0 : ℝ) T => μ i t) m1 hmC
    (fun t => IntervalAdaptedMomentTransport.ae_mem_tube
      (b := b) (θ := θ) (Ω := Ω) i t.property (hs t t.property))
  have hMomC : ContinuousOn (ParameterScalarTransport.moment P a (μ i)) (Icc (0 : ℝ) T) :=
    continuousOn_iff_continuous_domRestrict.mpr hMoment.2
  refine ⟨hb,hMomC,?_,?_⟩
  · intro t ht
    have hRows := hMoment.1 ⟨t,ht⟩
    have hrot := AdaptedMomentTransport.moment_eq_rotated_adapted ε (μ i) b θ Ω i Ψ t hRows
    exact ⟨hRows,hrot.1,hrot.2⟩
  · intro s hsTime t htTime hst
    obtain ⟨K,hK,hKS,hTube⟩ := hLocalTube s hsTime t htTime hst
    have hh := IntervalLocalInteriorParameterScalarTransport.moment_transport_interior
      hT hsTime htTime hst hK (isOpen_domain i hU) hKS hC1 ha hflow (htransport i)
      (hμ₀ i) (hc i) (hμ i) hu hM hspeed
      (IntervalAdaptedMomentTransport.isCompact_tube hT hb hθ hΩ i R)
      (fun z hz => IntervalAdaptedMomentTransport.ae_mem_tube
        (b := b) (θ := θ) (Ω := Ω) i hz (hs z hz)) hTube
    exact ⟨hh.2.1,hh.2.2.1,hh.2.2.2⟩

end EulerLean.Patch.IntervalActualMatchingAdaptedMomentLocal
