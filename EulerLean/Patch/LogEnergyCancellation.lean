import EulerLean.Patch.SingularLogTransport
import EulerLean.Patch.KineticEnergyIdentity

/-!
# Actual self-field cancellation and neutral kinetic-energy transport

Source: Section7.1, PDFp76, equation (7.3). The canonical velocity and
potential are the actual singular integrals. Their genuine derivative
identification proves the pointwise self cancellation. All weighted
integrabilities precede splitting. The exterior field is the actual
transport velocity minus its canonical self field, so its bound is derived.
Neutrality and the true kinetic/logarithmic identity then give the actual
kinetic-energy AC/FTC law. Time-dependent exterior-stream transport remains
separate from the pointwise cross identity proved here.
-/

noncomputable section

namespace EulerLean.Patch.LogEnergyCancellation

open Set Filter MeasureTheory Euler LogPotentialGradient TransportMoment
open scoped ENNReal Topology

def exteriorField (ω : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) (x : Plane) : Plane :=
  u t x - canonicalVelocity (ω t) x

def kineticEnergy (w : Plane → ℝ) : ℝ :=
  (4 * Real.pi)⁻¹ * ∫ x : Plane, ‖canonicalVelocity w x‖ ^ 2

def externalRate (ω : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : ℝ :=
  -(∫ x : Plane, ω t x * (fderiv ℝ (potential (ω t)) x) (exteriorField ω u t x))

/-- The genuine potential derivative annihilates its own canonical
velocity, with the physical perpendicular orientation. -/
theorem differential_self_eq_zero {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    (x : Plane) : (fderiv ℝ (potential w) x) (canonicalVelocity w x) = 0 := by
  rw [← perp_gradient_potential h1 hTop hs x]
  exact AdaptedRadius.fderiv_perp_gradient _ _

theorem differential_exterior_eq_full {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    (v : Plane → Plane) (x : Plane) :
    (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x) =
      (fderiv ℝ (potential w) x) (v x) := by
  rw [map_sub, differential_self_eq_zero h1 hTop hs, sub_zero]

/-- Self, full, and exterior weighted densities are absolutely
integrable before the actual integral is split. -/
theorem split_integrability {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    Integrable (fun x : Plane => w x * (fderiv ℝ (potential w) x) (v x)) volume ∧
      Integrable (fun x : Plane => w x * (fderiv ℝ (potential w) x) (canonicalVelocity w x)) volume ∧
      Integrable (fun x : Plane => w x *
        (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) volume := by
  have hi := (SingularLogTransport.firstRate_integral h1 hTop hs hv hspeed).1
  refine ⟨hi, ?_, hi.congr (Eventually.of_forall fun x => ?_)⟩
  · convert! (integrable_zero Plane ℝ volume) using 1
    simp only [differential_self_eq_zero h1 hTop hs, mul_zero]
    rfl
  · dsimp only
    rw [differential_exterior_eq_full h1 hTop hs]

theorem integral_self_eq_zero {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0) :
    (∫ x : Plane, w x * (fderiv ℝ (potential w) x) (canonicalVelocity w x)) = 0 := by
  simp only [differential_self_eq_zero h1 hTop hs, mul_zero, integral_zero]

theorem integral_eq_exterior {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U) :
    (∫ x : Plane, w x * (fderiv ℝ (potential w) x) (v x)) =
      ∫ x : Plane, w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x) := by
  have hi := split_integrability h1 hTop hs hv hspeed
  have heq (x : Plane) : w x * (fderiv ℝ (potential w) x) (v x) =
      w x * (fderiv ℝ (potential w) x) (canonicalVelocity w x) +
        w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x) := by
    rw [map_sub]
    ring
  calc
    _ = ∫ x : Plane, w x * (fderiv ℝ (potential w) x) (canonicalVelocity w x) +
        w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x) :=
      integral_congr_ae (Eventually.of_forall heq)
    _ = _ := by rw [integral_add hi.2.1 hi.2.2, integral_self_eq_zero h1 hTop hs, zero_add]

/-- This is an actual bound for the derived exterior field; no
boundedness oracle for the difference field is a hypothesis. -/
theorem norm_exteriorField_le {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume)
    {U : ℝ} (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : Plane) :
    ‖exteriorField ω u t x‖ ≤ U + 2 * Real.pi * (eLpNorm ω₀ ⊤ volume).toReal +
      (eLpNorm ω₀ 1 volume).toReal := by
  have hw := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport h1 t ht
  have hwt := Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hTop t ht
  have hb := norm_canonicalVelocity_le_one_top hw.1 hwt.1 x
  rw [hw.2, hwt.2] at hb
  exact (norm_sub_le _ _).trans (by linarith [hspeed t ht x])

theorem neutral_at_every_time {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hz : (∫ x : Plane, ω₀ x) = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (∫ x : Plane, ω t x) = 0 := by
  have hc := Invariants.casimirs_at_every_time hflow htransport id
    (memLp_one_iff_integrable.mp h1) t ht
  exact hc.2.trans hz

theorem selfEnergy_eq_neg_integral_potential {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0) :
    LogEnergyIntegrability.selfEnergy w = -(∫ x : Plane, w x * potential w x) := by
  rw [LogEnergyIntegrability.selfEnergy_eq_neg_iterated h1 hTop hs]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [potential, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [LogEnergyIntegrability.logKernel]
      ring)

/-- True neutrality supplies actual global kinetic integrability before
the existing physical kinetic/logarithmic identity is applied. -/
theorem kineticEnergy_eq_half_selfEnergy {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    (hz : (∫ x : Plane, w x) = 0) :
    Integrable (fun x : Plane => ‖canonicalVelocity w x‖ ^ 2) volume ∧
      Integrable (fun x : Plane => w x * potential w x) volume ∧
      kineticEnergy w = (1 / 2 : ℝ) * LogEnergyIntegrability.selfEnergy w := by
  have hi := KineticEnergyIdentity.source_energy_identity h1 hTop hs hz
  refine ⟨hi.1, hi.2.1, ?_⟩
  rw [selfEnergy_eq_neg_integral_potential h1 hTop hs]
  exact hi.2.2.trans (by ring)

theorem externalRate_eq_neg_half_rate_ae {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ᵐ t ∂timeMeasure,
      Integrable (fun x : Plane => ω t x *
        (fderiv ℝ (potential (ω t)) x) (exteriorField ω u t x)) volume ∧
        externalRate ω u t = -(1 / 2 : ℝ) * SingularLogTransport.rate ω u t := by
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  have hu' := hu
  rw [spacetimeVolume_eq_timeMeasure_prod] at hu'
  filter_upwards [hu'.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut ht
  have hclosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0 := by
    filter_upwards [hs t ht] with x hx
    exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  have hw := (Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1
  have hwt := (Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop
  have hi := split_integrability hw hwt hclosed hut (hspeed t ht)
  refine ⟨hi.2.2, ?_⟩
  unfold externalRate SingularLogTransport.rate exteriorField
  rw [integral_eq_exterior (v := u t) hw hwt hclosed hut (hspeed t ht)]
  ring

theorem kinetic_identity_at_every_time {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => ‖canonicalVelocity (ω t) x‖ ^ 2) volume ∧
      Integrable (fun x : Plane => ω t x * potential (ω t) x) volume ∧
      kineticEnergy (ω t) = (1 / 2 : ℝ) * LogEnergyIntegrability.selfEnergy (ω t) := by
  obtain ⟨R, _, hs⟩ := coarse_support hflow htransport hc hU hspeed
  intro t ht
  have hclosed : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ω t x = 0 := by
    filter_upwards [hs t ht] with x hx
    exact fun hout => hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  exact kineticEnergy_eq_half_selfEnergy
    ((Invariants.memLp_iff_at_every_time hflow htransport 1 t ht).mpr h1)
    ((Invariants.memLp_iff_at_every_time hflow htransport ⊤ t ht).mpr hTop)
    hclosed (neutral_at_every_time hflow htransport h1 hz ht)

/-- The actual neutral kinetic energy obeys the actual external-work
law. Both spatial integrability and the all-time kinetic/logarithmic
identity are conclusions, not assumptions about a material energy. -/
theorem kineticEnergy_transport {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {ω : ℝ → Plane → ℝ} {ω₀ : Plane → ℝ} (htransport : Flow.ExactTransport ω ω₀ X)
    (h1 : MemLp ω₀ 1 volume) (hTop : MemLp ω₀ ⊤ volume) (hc : HasCompactSupport ω₀)
    (hz : (∫ x : Plane, ω₀ x) = 0)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Plane, ‖u t x‖ ≤ U) :
    Integrable (externalRate ω u) timeMeasure ∧
      AbsolutelyContinuousOnInterval (fun t => kineticEnergy (ω t)) 0 1 ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)),
        HasDerivAt (fun s => kineticEnergy (ω s)) (externalRate ω u t) t) ∧
      (∀ᵐ t ∂timeMeasure, Integrable (fun x : Plane => ω t x *
        (fderiv ℝ (potential (ω t)) x) (exteriorField ω u t x)) volume) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (fun x : Plane => ‖canonicalVelocity (ω t) x‖ ^ 2) volume ∧
        Integrable (fun x : Plane => ω t x * potential (ω t) x) volume ∧
        kineticEnergy (ω t) = kineticEnergy ω₀ + ∫ s in 0..t, externalRate ω u s := by
  have hS := SingularLogTransport.selfEnergy_transport hflow htransport h1 hTop hc hu hU hspeed
  have hr := externalRate_eq_neg_half_rate_ae hflow htransport h1 hTop hc hu hU hspeed
  have he : externalRate ω u =ᵐ[timeMeasure]
      (fun t => -(1 / 2 : ℝ) * SingularLogTransport.rate ω u t) := hr.mono fun _ ht => ht.2
  have hrate : Integrable (externalRate ω u) timeMeasure := by
    apply (hS.1.const_mul (1 / 2 : ℝ)).congr
    filter_upwards [he] with t ht
    rw [ht]
    ring
  have hk := kinetic_identity_at_every_time hflow htransport h1 hTop hc hz hU hspeed
  obtain ⟨R₀, _, hs₀⟩ := exists_initial_radius hc
  have hclosed₀ : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R₀ → ω₀ x = 0 :=
    Eventually.of_forall fun x hx => by
      by_contra hn
      exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using (hs₀ x hn).le)
  have hk₀ := (kineticEnergy_eq_half_selfEnergy h1 hTop hclosed₀ hz).2.2
  have hprim (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (∫ s in 0..t, externalRate ω u s) =
      -(1 / 2 : ℝ) * ∫ s in 0..t, SingularLogTransport.rate ω u s := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)))
  have heq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : kineticEnergy (ω t) =
      kineticEnergy ω₀ + ∫ s in 0..t, externalRate ω u s := by
    rw [(hk t ht).2.2, hk₀, hprim t ht, hS.2.2.2 t ht]
    ring
  obtain ⟨hac, hd⟩ := regularity_of_integral_equation hrate heq
  exact ⟨hrate, hac, hd, hr.mono (fun _ ht => ht.1), fun t ht =>
    ⟨(hk t ht).1, (hk t ht).2.1, heq t ht⟩⟩

/-- An actual stream derivative has the opposite mixed pairing, while
its own perpendicular gradient is annihilated. The true derivative of P
is supplied; the derivative of the actual singular potential is proved. -/
theorem stream_cross_identity {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {P : Plane → ℝ} {DP : Plane →L[ℝ] ℝ} {x V : Plane}
    (hP : HasFDerivAt P DP x) (hV : perp (gradient P x) = V) :
    DP (canonicalVelocity w x) = -(fderiv ℝ (potential w) x) V ∧ DP V = 0 := by
  have hpval : DP (canonicalVelocity w x) = inner ℝ (gradient P x) (canonicalVelocity w x) := by
    rw [← hP.fderiv, ← inner_gradient_left]
  have hψval : (fderiv ℝ (potential w) x) V = inner ℝ (-perp (canonicalVelocity w x)) V := by
    rw [← inner_gradient_left, gradient_potential h1 hTop hs]
  refine ⟨?_, ?_⟩
  · rw [hpval, hψval, ← hV]
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.neg_re, Complex.neg_im, perp_re, perp_im]
    ring
  · rw [← hP.fderiv, ← hV]
    exact AdaptedRadius.fderiv_perp_gradient _ _

/-- The tested cross densities inherit genuine integrability from the
already proved exterior-work density before any integral cancellation. -/
theorem stream_cross_integrability {w : Plane → ℝ}
    (h1 : MemLp w 1 volume) (hTop : MemLp w ⊤ volume) {R : ℝ}
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall (0 : Plane) R → w x = 0)
    {v : Plane → Plane} (hv : AEStronglyMeasurable v volume)
    {U : ℝ} (hspeed : ∀ x : Plane, ‖v x‖ ≤ U)
    {P : Plane → ℝ} (hP : ContDiff ℝ 1 P)
    (hstream : ∀ x : Plane, perp (gradient P x) = v x - canonicalVelocity w x) :
    Integrable (fun x : Plane => w x * (fderiv ℝ P x) (canonicalVelocity w x)) volume ∧
      Integrable (fun x : Plane => w x * (fderiv ℝ P x) (v x)) volume ∧
      (∫ x : Plane, w x * (fderiv ℝ P x) (v x)) =
        -(∫ x : Plane, w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) := by
  have hi := (split_integrability h1 hTop hs hv hspeed).2.2
  have hcross x := stream_cross_identity h1 hTop hs
    ((hP.differentiable (by norm_num) x).hasFDerivAt) (hstream x)
  have hself (x : Plane) : w x * (fderiv ℝ P x) (canonicalVelocity w x) =
      -(w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) := by
    rw [(hcross x).1]
    ring
  have hfull (x : Plane) : w x * (fderiv ℝ P x) (v x) =
      -(w x * (fderiv ℝ (potential w) x) (v x - canonicalVelocity w x)) := by
    have hx : (fderiv ℝ P x) (v x) = (fderiv ℝ P x) (canonicalVelocity w x) := by
      have hh := (hcross x).2
      rw [map_sub] at hh
      linarith
    rw [hx, hself x]
  exact ⟨hi.neg.congr (Eventually.of_forall fun x => (hself x).symm),
    hi.neg.congr (Eventually.of_forall fun x => (hfull x).symm),
    (integral_congr_ae (Eventually.of_forall hfull)).trans (integral_neg _)⟩

end EulerLean.Patch.LogEnergyCancellation
