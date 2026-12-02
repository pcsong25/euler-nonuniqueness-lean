import EulerLean.Patch.PotentialDifferenceEnergy
import EulerLean.Patch.IntervalMatchingPotentialMomentLocal
import EulerLean.Patch.IntervalClusterEnergy
import EulerLean.Patch.IntervalLogTransport

/-!
# Original corrected energy from actual local centered-potential tests

Source: (7.2)--(7.3), PDF pp.76--77. The prescribed P is only globally
C0 with smooth spatial slices. Genuine matching V C1 on the interior
moving receivers supplies local C1 of P(t,x)-P(t,actual centroid_i).
Original physical transport gives these moments' CLOSED C0 and every
compact-interior actual rate L1/local AC/AE jet, without a global budget.

The original neutral kinetic law and the genuine point-pair law with
zero exterior scalar are independent of P. Actual weighted difference
integrability FIRST recovers each original P row; the static identity
then rewrites the SAME original unrotated Q. This proves its CLOSED C0
and compact-interior calculus with the literal natural difference rate.

No global natural-rate L1, closed Q AC, desired energy law, radial/source
rate identity, Pe time jet, variance bound or stopped-regime producer is
assumed or asserted. Full source/rigid-rate identification is separate.
-/

noncomputable section
namespace EulerLean.Patch.IntervalMatchingCenteredPotentialEnergyLocal
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

/-- The actual qualitative difference rate: original kinetic work minus
the pure point-pair rate minus all original centered-potential rates. -/
def naturalRate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (P : ℝ × Plane → ℝ) (t : ℝ) : ℝ :=
  LogEnergyCancellation.externalRate (total ε μ) u t -
    PointEnergyTransport.rate ε (centers μ) (fun _ => 0) t -
    ∑ i, ε i * ParameterScalarTransport.rate
      (fun p : (ℝ × Plane) × Plane => P (p.1.1, p.2) - P p.1)
      (fun s => (s, centers μ i s)) (μ i) u t

theorem energy_transport_local {ι : Type*} [Fintype ι] [LinearOrder ι]
    {T : ℝ} (hT : 0 < T) (η : ℝ) (ε : ι → ℝ)
    (μ : ι → ℝ → Plane → ℝ) (μ₀ : ι → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i, MemLp (μ₀ i) 1 volume) (hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1) (hc : ∀ i, HasCompactSupport (μ₀ i))
    (hεsum : ∑ i, ε i = 0)
    (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {M : ℝ} (hM : 0 ≤ M) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Plane, ‖u t x‖ ≤ M)
    {R r ell : ℝ} (hr : 0 < r) (hRr : R < r) (hell : 0 < ell)
    (hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centers μ i t) R → μ i t x = 0)
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ i j, i ≠ j → ell ≤ ‖centers μ i t - centers μ j t‖)
    {P : ℝ × Plane → ℝ} (hP : Continuous P)
    (hPSlice : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun x => P (t, x)))
    (hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (ClusterVarianceDynamics.exteriorField ε μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) r})
    (hSlice : ∀ i t, t ∈ Ioo (0 : ℝ) T → ContDiffOn ℝ (⊤ : ℕ∞)
      (ClusterVarianceDynamics.exteriorField ε μ u t) (Metric.ball (centers μ i t) r))
    (hdiv : ∀ i t, t ∈ Ioo (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) r,
      LinearMap.trace ℝ Plane (fderiv ℝ (ClusterVarianceDynamics.exteriorField ε μ u t) x).toLinearMap = 0)
    (hmatch : ∀ i p, p.1 ∈ Ioo (0 : ℝ) T → p.2 ∈ Metric.ball (centers μ i p.1) r →
      StreamTestDerivatives.streamTest P p = ClusterVarianceDynamics.exteriorField ε μ u p.1 p.2) :
    (∀ i, AbsolutelyContinuousOnInterval (centers μ i) 0 T) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ i, Integrable (fun x : Plane => μ i t x * P (t, x)) volume) ∧
      ContinuousOn (energy η ε μ P) (Icc (0 : ℝ) T) ∧
      ∀ a ∈ Ioo (0 : ℝ) T, ∀ b ∈ Ioo (0 : ℝ) T, a ≤ b →
        Integrable (naturalRate ε μ u P) ((volume : Measure ℝ).restrict (Icc a b)) ∧
        AbsolutelyContinuousOnInterval (energy η ε μ P) a b ∧
        ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
          HasDerivAt (energy η ε μ P) (naturalRate ε μ u P t) t := by
  let D := fun p : (ℝ × Plane) × Plane => P (p.1.1, p.2) - P p.1
  let α := fun i (t : ℝ) => (t, centers μ i t)
  let m := fun i => ParameterScalarTransport.moment D (α i) (μ i)
  let q := fun i => ParameterScalarTransport.rate D (α i) (μ i) u
  have hLocal (i : ι) := IntervalMatchingPotentialMomentLocal.moment_transport_local hT hflow
    (htransport i) (memLp_one_iff_integrable.mp (h1 i)) (hc i) (hμ i) hu hM hspeed hr hRr
    (fun t ht => hs t ht i) hP hPSlice (hV i) (hSlice i) (hdiv i) (hmatch i)
  have hb (i : ι) : AbsolutelyContinuousOnInterval (centers μ i) 0 T := (hLocal i).1
  have hK := IntervalLogTransport.kineticEnergy_transport hT hflow
    (IntervalClusterEnergy.total_transport ε htransport) (ClusterEnergy.memLp_vorticity ε μ₀ h1)
    (ClusterEnergy.memLp_vorticity ε μ₀ hTop) (hasCompactSupport_vorticity ε hc)
    (ClusterEnergy.neutral_of_unit_masses ε μ₀ h1 hmass hεsum) hu hM hspeed
  have hPoint := IntervalPointEnergyTransport.pointEnergy_transport hT ε hb hell hsep
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × Plane => (0 : ℝ)))
  have hCurrent (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : Integrable (μ i t) volume :=
    memLp_one_iff_integrable.mp
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htransport i) (h1 i) t ht).1
  have hMass (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (i : ι) : (∫ x : Plane, μ i t x) = 1 := by
    obtain ⟨_, _, hp⟩ := IntervalLogTransport.memLp_support_mass hT hflow (htransport i)
      (h1 i) (hTop i) (hc i) hM hspeed
    exact (hp t ht).2.2.2.trans (hmass i)
  let disk := (Fintype.card ι : ℝ) / 2 * LogEnergyIntegrability.selfEnergy (DiskDensity.density η)
  let F := fun t => LogEnergyCancellation.kineticEnergy (total ε μ t) -
    PointEnergyDerivative.pointEnergy ε (centers μ) (fun _ => 0) t - (∑ i, ε i * m i t) - disk
  have hPointEq (t : ℝ) : PointEnergyDerivative.pointEnergy ε (centers μ) (fun _ => 0) t =
      CorrectedEnergyStatic.pointHamiltonian ε (fun i => μ i t) := by
    simp only [PointEnergyDerivative.pointEnergy, CorrectedEnergyStatic.pointHamiltonian,
      centers, mul_zero, Finset.sum_const_zero, sub_zero]
  have hStatic (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (∀ i, Integrable (fun x : Plane => μ i t x * P (t, x)) volume) ∧ energy η ε μ P t = F t := by
    obtain ⟨hRows, hEq⟩ := PotentialDifferenceEnergy.correctedEnergy_eq_differences η ε
      (fun i => μ i t) (fun x => P (t, x)) (hCurrent t ht) (hMass t ht)
      (fun i => (hLocal i).2.2.1 t ht)
    refine ⟨hRows, ?_⟩
    calc
      energy η ε μ P t = ClusterEnergy.kineticEnergy ε (fun i => μ i t) -
          CorrectedEnergyStatic.pointHamiltonian ε (fun i => μ i t) - (∑ i, ε i * m i t) - disk := hEq
      _ = F t := by rw [← hPointEq]; rfl
  have hKC : ContinuousOn (fun t => LogEnergyCancellation.kineticEnergy (total ε μ t)) (Icc (0 : ℝ) T) :=
    hK.2.1.continuousOn.mono Icc_subset_uIcc
  have hPC : ContinuousOn (PointEnergyDerivative.pointEnergy ε (centers μ) (fun _ => 0)) (Icc (0 : ℝ) T) :=
    hPoint.1.continuousOn.mono Icc_subset_uIcc
  have hMC : ContinuousOn (fun t => ∑ i, ε i * m i t) (Icc (0 : ℝ) T) :=
    continuousOn_finsetSum Finset.univ (fun i _ => (hLocal i).2.1.const_mul (ε i))
  have hFC : ContinuousOn F (Icc (0 : ℝ) T) := ((hKC.sub hPC).sub hMC).sub continuousOn_const
  refine ⟨hb, fun t ht => (hStatic t ht).1, hFC.congr (fun t ht => (hStatic t ht).2), ?_⟩
  intro a ha b hbTime hab
  have hSub : Icc a b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc ha.1.le hbTime.2.le
  have hSubU : uIcc a b ⊆ uIcc (0 : ℝ) T := by
    simpa only [uIcc_of_le hab, uIcc_of_le hT.le] using hSub
  have hMI : Integrable (fun t => ∑ i, ε i * q i t) ((volume : Measure ℝ).restrict (Icc a b)) :=
    integrable_finsetSum Finset.univ
      (fun i _ => ((hLocal i).2.2.2 a ha b hbTime hab).1.const_mul (ε i))
  have hNaturalI : Integrable (naturalRate ε μ u P) ((volume : Measure ℝ).restrict (Icc a b)) :=
    ((hK.1.mono_measure (Measure.restrict_mono hSub le_rfl)).sub
      (hPoint.2.1.mono_measure (Measure.restrict_mono hSub le_rfl))).sub hMI
  have hSumAC : AbsolutelyContinuousOnInterval (fun t => ∑ i, ε i * m i t) a b := by
    have hSum (s : Finset ι) : AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, ε i * m i t) a b := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (((hLocal i).2.2.2 a ha b hbTime hab).2.1.const_mul (ε i)).add ih
    exact hSum Finset.univ
  have hACF : AbsolutelyContinuousOnInterval F a b :=
    (((hK.2.1.mono hSubU).sub (hPoint.1.mono hSubU)).sub hSumAC).sub
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => disk)).contDiffOn.absolutelyContinuousOnInterval
  have hQAC : AbsolutelyContinuousOnInterval (energy η ε μ P) a b :=
    absolutelyContinuousOnInterval_congr hACF (fun t ht =>
      (hStatic t (hSub (by simpa only [uIcc_of_le hab] using ht))).2.symm)
  refine ⟨hNaturalI, hQAC, ?_⟩
  have hSubO : Ioo a b ⊆ Ioo (0 : ℝ) T := Ioo_subset_Ioo ha.1.le hbTime.2.le
  filter_upwards [hK.2.2.1.filter_mono (ae_mono (Measure.restrict_mono hSubO le_rfl)),
    hPoint.2.2.1.filter_mono (ae_mono (Measure.restrict_mono hSubO le_rfl)),
    ae_all_iff.mpr (fun i => ((hLocal i).2.2.2 a ha b hbTime hab).2.2),
    ae_restrict_mem measurableSet_Ioo] with t hkt hpt hmt htime
  have hSumD : HasDerivAt (fun s => ∑ i, ε i * m i s) (∑ i, ε i * q i t) t :=
    HasDerivAt.fun_sum (fun i _ => (hmt i).const_mul (ε i))
  have hd : HasDerivAt F (naturalRate ε μ u P t) t :=
    ((hkt.sub hpt).sub hSumD).sub_const disk
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds htime] with s hsTime
  exact (hStatic s (hSub (Ioo_subset_Icc_self hsTime))).2

end EulerLean.Patch.IntervalMatchingCenteredPotentialEnergyLocal
