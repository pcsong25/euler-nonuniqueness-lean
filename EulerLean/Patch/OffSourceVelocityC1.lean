import EulerLean.Patch.OffSourceVelocityContinuity
import EulerLean.Patch.TransportedClusterCanonicalRegularity
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Genuine temporal C1 of the ORIGINAL off-source canonical velocity

Source PDF pp.31--32, the order-zero regularity prerequisite for (4.5).
The SAME original RLF transports the signed tag. Genuine local original-K
scalar tests derive the physical material FTC. Weighted velocity L1,
original DK-row integrability and true temporal integrability precede
vector FTC and its EVERY-interior differentiation. Strong tag L1 and
actual joint physical-velocity C0 derive the material rate's continuity.
Neither a velocity time jet, flow restart nor higher time smoothness is
assumed. The canonical-total wrapper derives u C0 and its finite coarse
speed from initial one/top data and the SAME original transport.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceVelocityC1
open Set Filter MeasureTheory Euler OffSourceVelocityContinuity
open scoped ENNReal Topology

/-- A scalar test of the actual ORIGINAL physical kernel. -/
def kernelTest (L : Plane →L[ℝ] ℝ) (p : Plane × Plane) : ℝ := L (kernel (p.1-p.2))

theorem contDiffOn_kernelTest (L : Plane →L[ℝ] ℝ) :
    ContDiffOn ℝ 1 (kernelTest L) OffSourceGradientTransport.offDiagonal := by
  intro p hp
  exact (L.contDiff.contDiffAt.comp p
    (((Vortex.kernel_contDiffAt hp).of_le
      (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).comp p
      (contDiffAt_fst.sub contDiffAt_snd))).contDiffWithinAt

theorem fderiv_kernelTest_apply (L : Plane →L[ℝ] ℝ) {p : Plane × Plane}
    (hp : p ∈ OffSourceGradientTransport.offDiagonal) (v : Plane × Plane) :
    fderiv ℝ (kernelTest L) p v=L (fderiv ℝ kernel (p.1-p.2) (v.1-v.2)) := by
  have hSub : HasFDerivAt (fun q : Plane × Plane => q.1-q.2)
      ((ContinuousLinearMap.fst ℝ Plane Plane)-(ContinuousLinearMap.snd ℝ Plane Plane)) p :=
    hasFDerivAt_fst.sub hasFDerivAt_snd
  have hd := L.hasFDerivAt.comp p ((KernelGradient.hasFDerivAt_kernel hp).comp p hSub)
  rw [KernelGradient.fderiv_kernel hp]
  exact congrArg (fun D : (Plane × Plane) →L[ℝ] ℝ => D v) hd.fderiv

/-- The ORIGINAL DK material rate with the actual observer derivative. -/
def rate (a : ℝ → Plane) (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : Plane :=
  ∫ y : Plane, density (μ t) (a t) (deriv a t) (u t) y

theorem velocity_c1 {T : ℝ} (hT : 0 < T)
    {K : Set (Plane × Plane)} (hK : IsCompact K) (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T) (haC1 : ContDiffOn ℝ 1 a (Ioo 0 T))
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) T ×ˢ univ))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Plane, ‖u t y‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun y : Plane => μ t y • (deriv a t-u t y)) volume) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Integrable (density (μ t) (a t) (deriv a t) (u t)) volume) ∧
      Integrable (rate a μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, canonicalVelocity (μ t) (a t)=canonicalVelocity (μ 0) (a 0)+
        ∫ s in 0..t, rate a μ u s) ∧
      ContinuousOn (rate a μ u) (Ioo 0 T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s => canonicalVelocity (μ s) (a s)) (rate a μ u t) t) ∧
      ContDiffOn ℝ 1 (fun s => canonicalVelocity (μ s) (a s)) (Ioo 0 T) := by
  have hm (t : Icc (0 : ℝ) T) : MemLp (μ t) 1 volume :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htr
      (memLp_one_iff_integrable.mpr hμ₀) t t.property).1
  have hmc : Continuous (fun t : Icc (0 : ℝ) T => (hm t).toLp (μ t)) :=
    Flow.RegularFlowStrongTransport.continuous_toLp_one hflow htr (memLp_one_iff_integrable.mpr hμ₀)
  have hac : Continuous (fun t : Icc (0 : ℝ) T => a t) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    simpa only [uIcc_of_le hT.le] using ha.continuousOn
  have hup : Continuous (fun p : (Icc (0 : ℝ) T × Plane) × Plane => u p.1.1 p.2) :=
    hu.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.1.property,mem_univ _⟩)
  have hAll := continuous_velocity_rate hK hgap
    (fun p : Icc (0 : ℝ) T × Plane => μ p.1) (fun p => hm p.1) (hmc.comp continuous_fst)
    (fun p => a p.1) (fun p => p.2) (hac.comp continuous_fst) continuous_snd
    (fun p => u p.1) hup (fun p => hTube p.1 p.1.property)
  have hWeighted (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := hAll.1 (⟨t,ht⟩,deriv a t)
  have hRows (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) := hAll.2.1 (⟨t,ht⟩,deriv a t)
  have hRc : ContinuousOn (rate a μ u) (Ioo 0 T) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hAll.2.2.comp
      (((show Continuous (fun t : Ioo (0 : ℝ) T =>
        (⟨t,⟨t.property.1.le,t.property.2.le⟩⟩ : Icc (0 : ℝ) T)) from
          continuous_subtype_val.subtype_mk _)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp
          (haC1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)))
  obtain ⟨d,hd,hKd⟩ := OffSourceGradientOperatorRows.exists_uniform_gap hK hgap
  have hVI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Integrable (fun y : Plane => μ t y • kernel (a t-y)) volume :=
    (OffSourceKernelIntegral.hasFDerivAt (memLp_one_iff_integrable.mp (hm ⟨t,ht⟩)) aemeasurable_id hd
      ((hTube t ht).mono (fun y hy hn => hKd (a t,y) (hy hn)))).1
  have huAE : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) := by
    simpa only [← Measure.prod_restrict,Measure.restrict_univ] using
      hu.aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume : Measure Plane))
        (measurableSet_Icc.prod MeasurableSet.univ)
  have hScalar (L : Plane →L[ℝ] ℝ) := IntervalParameterTransport.moment_transport_local hT hK
    OffSourceGradientTransport.isOpen_offDiagonal hgap (contDiffOn_kernelTest L)
    ha hflow htr hμ₀ hc hμ huAE hU hspeed hTube
  have hME (L : Plane →L[ℝ] ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ParameterScalarTransport.moment (kernelTest L) a μ t=L (canonicalVelocity (μ t) (a t)) := by
    rw [canonicalVelocity,←L.integral_comp_comm (hVI t ht)]
    simp only [ParameterScalarTransport.moment,kernelTest,map_smul,smul_eq_mul]
  have hRE (L : Plane →L[ℝ] ℝ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ParameterScalarTransport.rate (kernelTest L) a μ u t=L (rate a μ u t) := by
    rw [rate,←L.integral_comp_comm (hRows t ht)]
    apply integral_congr_ae
    filter_upwards [hTube t ht] with y hy
    by_cases hz : μ t y=0
    · simp [ParameterScalarTransport.differentialDensity,density,hz]
    · simp only [ParameterScalarTransport.differentialDensity,ParameterScalarTransport.materialDirection,
        fderiv_kernelTest_apply L (hgap (hy hz)),density,map_smul,smul_eq_mul]
  have hRI (L : Plane →L[ℝ] ℝ) : Integrable (fun t => L (rate a μ u t))
      ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (hScalar L).2.1.congr ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => hRE L t ht))
  have hVectorI : Integrable (rate a μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) := by
    have hh := Complex.equivRealProdCLM.symm.toContinuousLinearMap.integrable_comp
      ((hRI Complex.reCLM).prodMk (hRI Complex.imCLM))
    exact hh.congr (Eventually.of_forall (fun t => Complex.equivRealProdCLM.symm_apply_apply _))
  have hFTC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      canonicalVelocity (μ t) (a t)=canonicalVelocity (μ 0) (a 0)+∫ s in 0..t, rate a μ u s := by
    have hint : IntervalIntegrable (rate a μ u) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hVectorI).mono_set (by
        rw [uIcc_of_le ht.1,uIcc_of_le hT.le]
        exact Icc_subset_Icc le_rfl ht.2)
    have hTest (L : Plane →L[ℝ] ℝ) := ((hScalar L).2.2.2.2 t ht).2
    have hTest0 (L : Plane →L[ℝ] ℝ) := ((hScalar L).2.2.2.2 0 ⟨le_rfl,hT.le⟩).2
    have hTestEq (L : Plane →L[ℝ] ℝ) : L (canonicalVelocity (μ t) (a t))=
        L (canonicalVelocity (μ 0) (a 0)+∫ s in 0..t, rate a μ u s) := by
      have hf := hTest L
      have hf0 := hTest0 L
      simp only [intervalIntegral.integral_same,add_zero] at hf0
      rw [←hf0,hME L t ht,hME L 0 ⟨le_rfl,hT.le⟩] at hf
      have hInt : (∫ s in 0..t, ParameterScalarTransport.rate (kernelTest L) a μ u s)=
          L (∫ s in 0..t, rate a μ u s) := by
        rw [←L.intervalIntegral_comp_comm hint]
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        exact hRE L s ⟨hs.1,hs.2.trans ht.2⟩
      rw [hInt] at hf
      simpa only [map_add] using hf
    exact Complex.ext (hTestEq Complex.reCLM) (hTestEq Complex.imCLM)
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun s => canonicalVelocity (μ s) (a s)) (rate a μ u t) t := by
    have hi : IntervalIntegrable (rate a μ u) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hVectorI).mono_set (by
        rw [uIcc_of_le ht.1.le,uIcc_of_le hT.le]
        exact Icc_subset_Icc le_rfl ht.2.le)
    have hh := intervalIntegral.integral_hasDerivAt_right hi
      (hRc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hRc.continuousAt (isOpen_Ioo.mem_nhds ht))
    apply (hh.const_add (canonicalVelocity (μ 0) (a 0))).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact hFTC s hs
  have hC : ContDiffOn ℝ 1 (fun s => canonicalVelocity (μ s) (a s)) (Ioo 0 T) :=
    (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
      ⟨fun t ht => (hD t ht).differentiableAt.differentiableWithinAt,
        hRc.congr (fun t ht => (hD t ht).hasDerivWithinAt.derivWithin (isOpen_Ioo.uniqueDiffOn t ht))⟩
  exact ⟨hWeighted,hRows,hVectorI,hFTC,hRc,hD,hC⟩

/-- Initial total one/top data on the SAME actual canonical RLF discharge physical u C0/speed. -/
theorem canonical_velocity_c1 {T : ℝ} (hT : 0 < T)
    {K : Set (Plane × Plane)} (hK : IsCompact K) (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T) (haC1 : ContDiffOn ℝ 1 a (Ioo 0 T))
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun y : Plane => μ t y • (deriv a t-canonicalVelocity (Ω t) y)) volume) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Integrable (density (μ t) (a t) (deriv a t) (canonicalVelocity (Ω t))) volume) ∧
      Integrable (rate a μ (fun t => canonicalVelocity (Ω t))) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, canonicalVelocity (μ t) (a t)=canonicalVelocity (μ 0) (a 0)+
        ∫ s in 0..t, rate a μ (fun t => canonicalVelocity (Ω t)) s) ∧
      ContinuousOn (rate a μ (fun t => canonicalVelocity (Ω t))) (Ioo 0 T) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s => canonicalVelocity (μ s) (a s)) (rate a μ (fun t => canonicalVelocity (Ω t)) t) t) ∧
      ContDiffOn ℝ 1 (fun s => canonicalVelocity (μ s) (a s)) (Ioo 0 T) := by
  have hh := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have he : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ : Unit => Ω)=Ω := by
    funext t y
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [he] at hh
  obtain ⟨U,hU,Ao,_hAo,Co,_hCo,_he,hspeed,_hOsgood⟩ := hh.2
  exact velocity_c1 hT hK hgap ha haC1 hflow htr hμ₀ hc hμ hh.1 hU hspeed hTube

end EulerLean.Patch.OffSourceVelocityC1
