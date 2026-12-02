import EulerLean.Patch.CanonicalCentroidC1
import EulerLean.Patch.IntervalScalarTransport
import EulerLean.Patch.ClusterCorrectedTransport
import EulerLean.Patch.CanonicalComplexSecondMomentRate

/-!
# Actual transported complex second moments on the original physical interval

Source PDF33/48, the signed moment preceding the smaller-index estimate(5.14).
For an arbitrary fixed center b, the moment is the actual Bochner integral
of mu(t,x)*(x-b)^2, with full rate2*integral mu(t,x)*(x-b)*u_total(t,x).
The SAME original canonical total RLF transports the signed density.
Initial total L1/Top derive actual joint canonical C0 and finite global
speed; initial transported L1/compact support derive the coarse carrier.
Strong current L1 classes and genuine compact weighted integrals give BOTH
moment/rate row integrability and closed rate C0 BEFORE real scalar
polynomial transport and true Bochner FTC are used. Real/imaginary AC is
reconstructed into actual complex AC; the actual integral primitive then
gives EVERY-interior derivative and C1, with no endpoint time-jet claim.

The four-tag specialization retains exactly Gamma*(+,+,-,-), the original
physical time and SAME total field. It derives the signed sum's initial
L1/compact support/joint measurability from the actual component data.
The self-rate identity matches the literal previously proved static rate,
including factor2 and K(x)=x-perp/abs(x)^2 without1/(2*pi).

No current carrier/norm/moment, desired moment ODE, speed, rate continuity,
phase, moving center, time change or PDE certificate is an input. The
remote contribution, quantitative signed-moment growth and full5.14
multipole estimate remain separate obligations.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalComplexSecondMomentC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

def moment (μ : ℝ → Plane → ℝ) (b : Plane) (t : ℝ) : Plane :=
  ∫ x : Plane, μ t x • (x-b)^2

def rate (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (b : Plane) (t : ℝ) : Plane :=
  ∫ x : Plane, μ t x • ((2 : Plane)*(x-b)*u t x)

private def test (b : Plane) (L : Plane →L[ℝ] ℝ) (p : ℝ×Plane) : ℝ := L ((p.2-b)^2)

private theorem test_c1 (b : Plane) (L : Plane →L[ℝ] ℝ) : ContDiff ℝ 1 (test b L) :=
  L.contDiff.comp ((contDiff_snd.sub contDiff_const).pow 2)

private theorem test_fderiv (b : Plane) (L : Plane →L[ℝ] ℝ) (p v : ℝ×Plane) :
    fderiv ℝ (test b L) p v = L ((2 : Plane)*(p.2-b)*v.2) := by
  have hq := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const b).pow 2
  have hh := L.hasFDerivAt.comp p hq
  change fderiv ℝ (L ∘ fun p : ℝ×Plane => (p.2-b)^2) p v = _
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,
     show (2 : ℕ)-1=1 by rfl,pow_one,nsmul_eq_mul,smul_eq_mul]
  rfl

private theorem projection_moment (μ : ℝ → Plane → ℝ) (b : Plane) (L : Plane →L[ℝ] ℝ)
    (t : ℝ) (hI : Integrable (fun x : Plane => μ t x • (x-b)^2) volume) :
    SpaceTimeScalarTransport.moment (test b L) μ t = L (moment μ b t) := by
  simpa only [SpaceTimeScalarTransport.moment,test,moment,map_smul,smul_eq_mul] using
    L.integral_comp_comm hI

private theorem projection_rate (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane)
    (b : Plane) (L : Plane →L[ℝ] ℝ) (t : ℝ)
    (hI : Integrable (fun x : Plane => μ t x • ((2 : Plane)*(x-b)*u t x)) volume) :
    SpaceTimeScalarTransport.rate (test b L) μ u t = L (rate μ u b t) := by
  unfold SpaceTimeScalarTransport.rate SpaceTimeScalarTransport.materialDensity
    SpaceTimeScalarTransport.differentialDensity SpaceTimeScalarTransport.materialDirection
  simp_rw [test_fderiv]
  simpa only [rate,map_smul,smul_eq_mul] using L.integral_comp_comm hI

theorem moment_c1 {T : ℝ} (hT : 0 < T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (h1 : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) (b : Plane) :
    ContinuousOn (rate μ (fun t => canonicalVelocity (Ω t)) b) (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval (moment μ b) 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => μ t x • (x-b)^2) volume ∧
        Integrable (fun x : Plane => μ t x • ((2 : Plane)*(x-b)*canonicalVelocity (Ω t) x)) volume) ∧
      Integrable (rate μ (fun t => canonicalVelocity (Ω t)) b)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (moment μ b)
        (rate μ (fun t => canonicalVelocity (Ω t)) b t) t) ∧
      ContDiffOn ℝ 1 (moment μ b) (Ioo 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, moment μ b t = moment μ b 0 +
        ∫ s in 0..t,rate μ (fun t => canonicalVelocity (Ω t)) b s := by
  have hu0 := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hu0
  obtain ⟨hu,U,hU,A,hA,C,hC,_,hspeed,_⟩ := hu0
  have huAE : AEStronglyMeasurable (fun p : ℝ × Plane => canonicalVelocity (Ω p.1) p.2)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [←Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  obtain ⟨R,hR,hs⟩ := IntervalCentroidTransport.coarse_support hT hflow htr hc hU hspeed
  have hm (t : Icc (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
      (memLp_one_iff_integrable.mpr h1) t t.property).1
  have hmc : Continuous (fun t : Icc (0 : ℝ) T => (hm t).toLp (μ t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr (memLp_one_iff_integrable.mpr h1)
  have hsc (t : Icc (0 : ℝ) T) : ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (0 : Plane) R → μ t y=0 :=
    (hs t t.property).mono (fun y hy hn => hy (fun hin => hn (Metric.ball_subset_closedBall hin)))
  have huc : Continuous (fun p : Icc (0 : ℝ) T × Plane => canonicalVelocity (Ω p.1) p.2) :=
    hu.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property,mem_univ _⟩)
  have hMoment := MovingL1CarrierIntegral.continuous_weighted (isCompact_closedBall (0 : Plane) R)
    (fun t : Icc (0 : ℝ) T => μ t) hm hmc hsc (fun _ x => (x-b)^2)
    ((continuous_snd.sub continuous_const).pow 2)
  have hRateData := MovingL1CarrierIntegral.continuous_weighted (isCompact_closedBall (0 : Plane) R)
    (fun t : Icc (0 : ℝ) T => μ t) hm hmc hsc
    (fun t x => (2 : Plane)*(x-b)*canonicalVelocity (Ω t) x)
    ((continuous_const.mul (continuous_snd.sub continuous_const)).mul huc)
  have hRate : ContinuousOn (rate μ (fun t => canonicalVelocity (Ω t)) b) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr hRateData.2
  have hRateI : Integrable (rate μ (fun t => canonicalVelocity (Ω t)) b)
      ((volume : Measure ℝ).restrict (Icc 0 T)) := hRate.integrableOn_Icc
  have hInterval := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hRateI
  have hL (L : Plane →L[ℝ] ℝ) := IntervalScalarTransport.moment_transport hT (test_c1 b L)
    hflow htr h1 hc hμ huAE hU hspeed
  have hProjection (L : Plane →L[ℝ] ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      L (moment μ b t) = L (moment μ b 0)+L (∫ s in 0..t,rate μ (fun t => canonicalVelocity (Ω t)) b s) := by
    have hEq := ((hL L).2.2.2 t ht).2
    have hEq0 := ((hL L).2.2.2 0 ⟨le_rfl,hT.le⟩).2
    rw [projection_moment μ b L t (hMoment.1 ⟨t,ht⟩)] at hEq
    rw [projection_moment μ b L 0 (hMoment.1 ⟨0,⟨le_rfl,hT.le⟩⟩),intervalIntegral.integral_same,add_zero] at hEq0
    rw [←hEq0] at hEq
    have hi := hInterval.mono_set (by
      rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl ht.2)
    rw [←L.intervalIntegral_comp_comm hi]
    apply hEq.trans
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [uIoc_of_le ht.1] at hs
    exact projection_rate μ (fun t => canonicalVelocity (Ω t)) b L s
      (hRateData.1 ⟨s,⟨hs.1.le,hs.2.trans ht.2⟩⟩)
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : moment μ b t = moment μ b 0+
      ∫ s in 0..t,rate μ (fun t => canonicalVelocity (Ω t)) b s := by
    apply Complex.ext
    · simpa only [Complex.add_re,Complex.reCLM_apply] using hProjection Complex.reCLM t ht
    · simpa only [Complex.add_im,Complex.imCLM_apply] using hProjection Complex.imCLM t ht
  have hAC : AbsolutelyContinuousOnInterval (moment μ b) 0 T := by
    let q : ℝ → Plane := fun t => Complex.equivRealProdCLM.symm
      (SpaceTimeScalarTransport.moment (test b Complex.reCLM) μ t,
        SpaceTimeScalarTransport.moment (test b Complex.imCLM) μ t)
    have hq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : q t=moment μ b t := by
      dsimp only [q]
      rw [projection_moment μ b Complex.reCLM t (hMoment.1 ⟨t,ht⟩),
        projection_moment μ b Complex.imCLM t (hMoment.1 ⟨t,ht⟩)]
      exact Complex.equivRealProdCLM.symm_apply_apply _
    have hRAC : AbsolutelyContinuousOnInterval
        (SpaceTimeScalarTransport.moment (test b Complex.reCLM) μ) 0 T := (hL Complex.reCLM).2.1
    have hIAC : AbsolutelyContinuousOnInterval
        (SpaceTimeScalarTransport.moment (test b Complex.imCLM) μ) 0 T := (hL Complex.imCLM).2.1
    have hPair : AbsolutelyContinuousOnInterval (fun t =>
        (SpaceTimeScalarTransport.moment (test b Complex.reCLM) μ t,
          SpaceTimeScalarTransport.moment (test b Complex.imCLM) μ t)) 0 T :=
      Euler.absolutelyContinuousOnInterval_prodMk (E := ℝ) (F := ℝ)
        (f := SpaceTimeScalarTransport.moment (test b Complex.reCLM) μ)
        (g := SpaceTimeScalarTransport.moment (test b Complex.imCLM) μ) (a := 0) (b := T) hRAC hIAC
    have hqAC : AbsolutelyContinuousOnInterval q 0 T :=
      Flow.absolutelyContinuousOnInterval_continuousLinearMap (E := ℝ×ℝ) (F := Plane)
        (f := fun t => (SpaceTimeScalarTransport.moment (test b Complex.reCLM) μ t,
          SpaceTimeScalarTransport.moment (test b Complex.imCLM) μ t)) (a := 0) (b := T)
        hPair Complex.equivRealProdCLM.symm.toContinuousLinearMap
    exact absolutelyContinuousOnInterval_congr hqAC
      (fun t ht => hq t (by simpa only [uIcc_of_le hT.le] using ht))
  have hRateO := hRate.mono Ioo_subset_Icc_self
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : HasDerivAt (moment μ b)
      (rate μ (fun t => canonicalVelocity (Ω t)) b t) t := by
    have hi := hInterval.mono_set (by
      rw [uIcc_of_le ht.1.le,uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl ht.2.le)
    have hI := intervalIntegral.integral_hasDerivAt_right hi
      (hRateO.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hRateO.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply (hI.const_add (moment μ b 0)).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hFTC s hs
  refine ⟨hRate,hAC,fun t ht => ⟨hMoment.1 ⟨t,ht⟩,hRateData.1 ⟨t,ht⟩⟩,hRateI,hD,?_,hFTC⟩
  exact (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt,
      hRateO.congr (fun t ht => (hD t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn t ht))⟩

/-- The original self contribution uses exactly the previously proved literal
rate density, including the full factor2 and unchanged canonical kernel. -/
theorem rate_self_eq (ω : ℝ → Plane → ℝ) (b : Plane) (t : ℝ) :
    rate ω (fun s => canonicalVelocity (ω s)) b t =
      ∫ x : Plane,CanonicalComplexSecondMomentRate.rateDensity (ω t) b x := by
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [CanonicalComplexSecondMomentRate.rateDensity,Complex.real_smul]
  change (ω t x : Plane)*((2 : Plane)*(x-b)*canonicalVelocity (ω t) x)=_
  rw [mul_assoc (2 : Plane),←mul_assoc (ω t x : Plane),mul_comm (ω t x : Plane) 2,
    mul_assoc]
  norm_num

/-- Actual signed four-tag moment on the SAME original physical clock.
No current moment, support, norm or selected time derivative is an input. -/
theorem four_tag_moment_c1 {T : ℝ} (hT : 0 < T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (Γ : ℝ) {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    (htr : ∀ i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1 : ∀ i,Integrable (μ₀ i) volume) (hc : ∀ i,HasCompactSupport (μ₀ i))
    (hμ : ∀ i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) (b : Plane) :
    let w := fun i => Γ*Vortex.ConfigurationField.strength i
    let ω := ClusterVarianceDynamics.clusterVorticity w μ
    ContinuousOn (rate ω (fun t => canonicalVelocity (Ω t)) b) (Icc 0 T) ∧
      AbsolutelyContinuousOnInterval (moment ω b) 0 T ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        Integrable (fun x : Plane => ω t x • (x-b)^2) volume ∧
        Integrable (fun x : Plane => ω t x • ((2 : Plane)*(x-b)*canonicalVelocity (Ω t) x)) volume) ∧
      Integrable (rate ω (fun t => canonicalVelocity (Ω t)) b)
        ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Ioo (0 : ℝ) T,HasDerivAt (moment ω b)
        (rate ω (fun t => canonicalVelocity (Ω t)) b t) t) ∧
      ContDiffOn ℝ 1 (moment ω b) (Ioo 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T,moment ω b t=moment ω b 0+
        ∫ s in 0..t,rate ω (fun t => canonicalVelocity (Ω t)) b s := by
  dsimp only
  let w := fun i => Γ*Vortex.ConfigurationField.strength i
  have ht := TransportedClusterCanonicalRegularity.exactTransportOn w htr
  have hi : Integrable (ClusterEnergy.vorticity w μ₀) volume :=
    memLp_one_iff_integrable.mp (ClusterEnergy.memLp_vorticity w μ₀
      (fun i => memLp_one_iff_integrable.mpr (h1 i)))
  have hs := ClusterCorrectedTransport.hasCompactSupport_vorticity w hc
  have hm : AEStronglyMeasurable
      (Function.uncurry (ClusterVarianceDynamics.clusterVorticity w μ))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ (fun i _ => (hμ i).const_mul (w i))
  exact moment_c1 hT hflow hΩtr hΩ1 hΩTop ht hi hs hm b

end EulerLean.Patch.CanonicalComplexSecondMomentC1
