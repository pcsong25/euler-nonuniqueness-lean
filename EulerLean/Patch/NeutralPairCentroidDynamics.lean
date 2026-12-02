import EulerLean.Patch.CentroidDynamics
import EulerLean.Patch.IntervalCentroidTransport
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual neutral-pair centroid cancellation on the original time interval

Source: Lemma3.3, PDF page25, and the beginning of Section7.2, pp.80--81.
The strengths are literally (+1,-1). The shared error is the actual
negative singular double kernel integral plus K(b_plus-b_minus).
Absolute product/row integrability and genuine self/odd cancellations
precede the centroid identities. Opposite circulation signs make the
mutual velocity EXACTLY the same in the two centroid equations.

The exterior difference estimate requires its actual cross-center bound.
The source includes its quotient in A; local gradients on two disjoint
balls alone do not supply that bound. No energy, concentration, disk
shape, mutual-cancellation or difference-ODE hypothesis is supplied.
The energy, separation bootstrap and moment/support parts of the full
Lemma3.3 remain separate obligations.
-/

noncomputable section
namespace EulerLean.Patch.NeutralPairCentroidDynamics

open Set Filter MeasureTheory Euler TransportMoment CentroidAveragingError
open scoped ENNReal Topology

def strengths (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def separation (μ : Fin 2 → ℝ → Plane → ℝ) (t : ℝ) : Plane :=
  centroid (μ 0) t - centroid (μ 1) t

def sharedError (μ : Fin 2 → ℝ → Plane → ℝ) (t : ℝ) : Plane :=
  -pairAverage (μ 0 t) (μ 1 t) + kernel (separation μ t)

def pairRate (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (i : Fin 2) (t : ℝ) : Plane :=
  -kernel (separation μ t) + V t (centroid (μ i) t) + sharedError μ t +
    CentroidDynamics.exteriorError (μ i) V t

def differenceRate (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ) : Plane :=
  V t (centroid (μ 0) t) - V t (centroid (μ 1) t) +
    CentroidDynamics.exteriorError (μ 0) V t - CentroidDynamics.exteriorError (μ 1) V t

theorem vorticity_eq (μ : Fin 2 → Plane → ℝ) :
    ClusterEnergy.vorticity strengths μ = fun x => μ 0 x - μ 1 x := by
  funext x
  simp [ClusterEnergy.vorticity, Fin.sum_univ_two, strengths, sub_eq_add_neg]

/-- This identity has genuine absolute singular integrability on both
orientations before applying the previously proved kernel swap. -/
theorem pairAverage_swap {μ ν : Plane → ℝ}
    (hμ1 : MemLp μ 1 volume) (hμTop : MemLp μ ⊤ volume)
    (hν1 : MemLp ν 1 volume) (hνTop : MemLp ν ⊤ volume) :
    Integrable (KernelMoment.interactionDensity μ ν) (volume.prod volume) ∧
      Integrable (KernelMoment.interactionDensity ν μ) (volume.prod volume) ∧
      pairAverage ν μ = -pairAverage μ ν :=
  ⟨KernelMoment.integrable_interactionDensity hμ1 hμTop hν1,
    KernelMoment.integrable_interactionDensity hν1 hνTop hμ1,
    KernelMoment.integral_interactionDensity_swap hμ1 hμTop hν1 hνTop⟩

theorem averagedField_eq {μ : Fin 2 → Plane → ℝ}
    (h1 : ∀ i, MemLp (μ i) 1 volume) (hTop : ∀ i, MemLp (μ i) ⊤ volume) (i : Fin 2) :
    Integrable (fun x => μ i x • canonicalVelocity (ClusterEnergy.vorticity strengths μ) x) volume ∧
      ClusterImpulse.averagedField strengths μ i = -pairAverage (μ 0) (μ 1) := by
  have hs0 : pairAverage (μ 0) (μ 0) = 0 := KernelMoment.integral_self_interactionDensity_eq_zero (h1 0) (hTop 0)
  have hs1 : pairAverage (μ 1) (μ 1) = 0 := KernelMoment.integral_self_interactionDensity_eq_zero (h1 1) (hTop 1)
  have hswap := (pairAverage_swap (h1 0) (hTop 0) (h1 1) (hTop 1)).2.2
  have hi := ClusterImpulse.averagedField_eq_pair_sum strengths μ h1 hTop i
  refine ⟨hi.1, ?_⟩
  rw [hi.2]
  fin_cases i <;> simp [Fin.sum_univ_two, strengths, hs0, hs1, hswap]

/-- Even the point-centroid mutual fields have the SAME negative sign. -/
theorem pointField_eq (μ : Fin 2 → Plane → ℝ) (i : Fin 2) :
    pointField strengths μ i = -kernel ((∫ x : Plane, μ 0 x • x) - (∫ x : Plane, μ 1 x • x)) := by
  rw [ClusterImpulse.pointField_eq_sum]
  have hk (a b : Plane) : kernel (a - b) = -kernel (b - a) := by
    rw [show a - b = -(b - a) by abel, kernel_neg]
  fin_cases i <;> simp [Fin.sum_univ_two, strengths, ClusterImpulse.center, kernel_zero]
  exact hk _ _

theorem internalError_eq_shared {μ : Fin 2 → ℝ → Plane → ℝ} {t : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume) (i : Fin 2) :
    CentroidDynamics.internalError strengths μ i t = sharedError μ t := by
  rw [CentroidDynamics.internalError, ClusterImpulse.internalError_eq_average_sub_point strengths
    (fun j => μ j t) h1 hTop, (averagedField_eq h1 hTop i).2, pointField_eq]
  simp only [sharedError, separation, centroid, sub_neg_eq_add]

theorem sourceRate_eq_pairRate {μ : Fin 2 → ℝ → Plane → ℝ} {V : ℝ → Plane → Plane} {t : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume) (i : Fin 2) :
    CentroidDynamics.sourceRate strengths μ V i t = pairRate μ V i t := by
  rw [CentroidDynamics.sourceRate, CentroidDynamics.pointVelocity, pointField_eq,
    internalError_eq_shared h1 hTop i]
  rfl

/-- Pure cancellation of the SAME actual shared integral, not an assumed
centroid difference equation. -/
theorem pairRate_sub (μ : Fin 2 → ℝ → Plane → ℝ) (V : ℝ → Plane → Plane) (t : ℝ) :
    pairRate μ V 0 t - pairRate μ V 1 t = differenceRate μ V t := by
  unfold pairRate differenceRate
  abel

theorem centroidRate_eq_pairRate {μ : Fin 2 → ℝ → Plane → ℝ} {u V : ℝ → Plane → Plane} {t U : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hu : AEStronglyMeasurable (u t) volume) (hspeed : ∀ x, ‖u t x‖ ≤ U)
    (hfield : ∀ x, u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x) (i : Fin 2) :
    Integrable (fun x : Plane => μ i t x • u t x) volume ∧
      Integrable (fun x : Plane => μ i t x • V t x) volume ∧
      Integrable (fun x : Plane => μ i t x • (V t x - V t (centroid (μ i) t))) volume ∧
      centroidRate (μ i) u t = pairRate μ V i t := by
  have hi := CentroidDynamics.sourceRate_eq_centroidRate strengths μ u V h1 hTop hmass hu hspeed
    (by simpa only [vorticity_eq] using hfield) i
  refine ⟨hi.1, hi.2.1, hi.2.2.1, ?_⟩
  exact hi.2.2.2.symm.trans (sourceRate_eq_pairRate h1 hTop i)

/-- The actual shared double-integral error has cubic separation decay;
both literal exterior errors have genuine row integrability and the
Taylor bound from true centering. -/
theorem error_bounds_at {μ : Fin 2 → ℝ → Plane → ℝ} {V : ℝ → Plane → Plane} {t r H : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hr : 0 < r) (hd : separation μ t ≠ 0) (hrd : r ≤ ‖separation μ t‖ / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hV : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ContDiffAt ℝ 2 (V t) x)
    (hH : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H) :
    ‖sharedError μ t‖ ≤ (128 / ‖separation μ t‖ ^ 3) *
        (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) ∧
      ∀ i, Integrable (fun x : Plane => μ i t x • (V t x - V t (centroid (μ i) t))) volume ∧
        ‖CentroidDynamics.exteriorError (μ i) V t‖ ≤ H * CorrectedEnergyStatic.variance (μ i t) := by
  have hi := pairAverage_centroid_error (h1 0) (hTop 0) (h1 1) (hTop 1)
    (hpos 0) (hpos 1) (hmass 0) (hmass 1) hr (norm_pos_iff.mpr hd) hrd
    (hs 0) (hs 1) (le_refl ‖separation μ t‖)
  refine ⟨?_, ?_⟩
  · have heq : sharedError μ t = -(pairAverage (μ 0 t) (μ 1 t) - kernel (separation μ t)) := by
      unfold sharedError
      abel
    rw [heq, norm_neg]
    exact hi
  · intro i
    exact exterior_centroid_error hr (hTop i) (hpos i) (hmass i) (hs i) (hV i) (hH i)

/-- The source's extra cross-center coefficient is explicit here. Local
Jacobian bounds on disjoint balls cannot replace this actual inequality. -/
theorem differenceRate_bound_at {μ : Fin 2 → ℝ → Plane → ℝ} {V : ℝ → Plane → Plane} {t r H A : ℝ}
    (h1 : ∀ i, MemLp (μ i t) 1 volume) (hTop : ∀ i, MemLp (μ i t) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x)
    (hmass : ∀ i, (∫ x : Plane, μ i t x) = 1)
    (hr : 0 < r) (hd : separation μ t ≠ 0) (hrd : r ≤ ‖separation μ t‖ / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hV : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ContDiffAt ℝ 2 (V t) x)
    (hH : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H)
    (hCross : ‖V t (centroid (μ 0) t) - V t (centroid (μ 1) t)‖ ≤ A * ‖separation μ t‖) :
    ‖differenceRate μ V t‖ ≤ A * ‖separation μ t‖ +
      H * (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) := by
  have he := (error_bounds_at h1 hTop hpos hmass hr hd hrd hs hV hH).2
  unfold differenceRate
  exact (norm_sub_le _ _).trans (((add_le_add
    ((norm_add_le _ _).trans (add_le_add hCross (he 0).2)) (he 1).2)).trans_eq (by ring))

/-- Actual original-time transport supplies current norms and masses,
genuine temporal integrability and centroid AC before the common
mutual-integral identity is used. ONE conull time set carries BOTH
centroid jets and the exact difference jet. -/
theorem transported_dynamics {T : ℝ} (hT : 0 < T)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y V : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖u t x‖ ≤ U)
    (hfield : ∀ t ∈ Icc (0 : ℝ) T, ∀ x,
      u t x = canonicalVelocity (fun y => μ 0 t y - μ 1 t y) x + V t x) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ i, MemLp (μ i t) 1 volume ∧ MemLp (μ i t) ⊤ volume ∧
      (∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ i t x) ∧ (∫ x : Plane, μ i t x) = 1) ∧
      (∀ i, Integrable (pairRate μ V i) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
        AbsolutelyContinuousOnInterval (centroid (μ i)) 0 T) ∧
      AbsolutelyContinuousOnInterval (separation μ) 0 T ∧
      Integrable (differenceRate μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
        (∀ i, HasDerivAt (centroid (μ i)) (pairRate μ V i t) t) ∧
          HasDerivAt (separation μ) (differenceRate μ V t) t) := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 2) :=
    IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
      (h1 i) (hTop i) (hpos i) (hmass i) ht
  have ht (i : Fin 2) := IntervalCentroidTransport.centroid_transport hT hflow (htransport i)
    (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hU hspeed
  have hEq : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc 0 T)), ∀ i,
      pairRate μ V i t = centroidRate (μ i) u t := by
    filter_upwards [hu.prodMk_left, ae_restrict_mem measurableSet_Icc] with t hut htm
    intro i
    exact (centroidRate_eq_pairRate (fun j => (hp t htm j).1) (fun j => (hp t htm j).2.1)
      (fun j => (hp t htm j).2.2.2) hut (hspeed t htm) (hfield t htm) i).2.2.2.symm
  have hpi (i : Fin 2) : Integrable (pairRate μ V i) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (ht i).1.congr (hEq.mono fun _ hh => (hh i).symm)
  have hdI : Integrable (differenceRate μ V) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    ((hpi 0).sub (hpi 1)).congr (Eventually.of_forall (pairRate_sub μ V))
  refine ⟨hp, fun i => ⟨hpi i, (ht i).2.1⟩, (ht 0).2.1.sub (ht 1).2.1, hdI, ?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => (ht i).2.2.1),
    hEq.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl))] with t hd heq
  have hj (i : Fin 2) : HasDerivAt (centroid (μ i)) (pairRate μ V i t) t := by
    rw [heq i]
    exact hd i
  refine ⟨hj, ?_⟩
  change HasDerivAt (fun s => centroid (μ 0) s - centroid (μ 1) s) _ t
  simpa only [Pi.sub_def, pairRate_sub] using (hj 0).sub (hj 1)

/-- At any original physical time, all norm/mass/positivity inputs of
the actual Taylor estimates follow from the SAME MP transport. -/
theorem transported_error_bounds_at {T : ℝ} (hT : 0 < T)
    {μ : Fin 2 → ℝ → Plane → ℝ} {μ₀ : Fin 2 → Plane → ℝ} {u X Y V : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    {t r H : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hr : 0 < r)
    (hd : separation μ t ≠ 0) (hrd : r ≤ ‖separation μ t‖ / 8)
    (hs : ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centroid (μ i) t) r → μ i t x = 0)
    (hV : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ContDiffAt ℝ 2 (V t) x)
    (hH : ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r → ‖fderiv ℝ (fderiv ℝ (V t)) x‖ ≤ H) :
    ‖sharedError μ t‖ ≤ (128 / ‖separation μ t‖ ^ 3) *
        (CorrectedEnergyStatic.variance (μ 0 t) + CorrectedEnergyStatic.variance (μ 1 t)) ∧
      ∀ i, Integrable (fun x : Plane => μ i t x • (V t x - V t (centroid (μ i) t))) volume ∧
        ‖CentroidDynamics.exteriorError (μ i) V t‖ ≤ H * CorrectedEnergyStatic.variance (μ i t) := by
  have hp (i : Fin 2) := IntervalClusterEnergy.transported_patch_properties hT hflow (htransport i)
    (h1 i) (hTop i) (hpos i) (hmass i) ht
  exact error_bounds_at (fun i => (hp i).1) (fun i => (hp i).2.1)
    (fun i => (hp i).2.2.1) (fun i => (hp i).2.2.2) hr hd hrd hs hV hH

end EulerLean.Patch.NeutralPairCentroidDynamics
