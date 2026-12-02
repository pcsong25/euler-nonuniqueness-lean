import EulerLean.Patch.PlaneOperatorScalarLaws

/-!
# Original operator-valued off-source gradient FTC

Source: the exact-transport material-gradient identity on PDF p.31.
The scalar laws are derived from the SAME original RLF and transported
signed density, then reconstructed through four concrete real coordinate
tests. No matrix derivative, operator FTC or additional velocity
continuity is supplied as an assumption.

The original DK operator row is proved integrable at EVERY closed time.
Joint velocity measurability gives spatial slice measurability only at
almost every time; the original D^2K material row is accordingly proved
integrable on one conull time set. These genuine row certificates precede
bounded evaluation and the actual operator rate's temporal integrability.

The integrated gradient, also identified with the canonical spatial
derivative, is AC, has its actual material rate as derivative almost
everywhere in the interior, and obeys FTC at EVERY closed time. All
returned fields, clocks, observers and initial stages remain original.
This does not assert C1 or joint spacetime C-infinity regularity.
-/

noncomputable section
namespace EulerLean.Patch.OffSourceGradientOperatorTransport
open Set Filter MeasureTheory Euler KernelGradient
open OffSourceGradientOperatorRows
open scoped Topology

def gradientMoment (a : ℝ → Plane) (μ : ℝ → Plane → ℝ) (t : ℝ) : Plane →L[ℝ] Plane :=
  ∫ y : Plane, μ t y • fderiv ℝ kernel (a t-y)

def materialRate (a : ℝ → Plane) (μ : ℝ → Plane → ℝ) (u : ℝ → Plane → Plane) (t : ℝ) : Plane →L[ℝ] Plane :=
  ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ t) (a t) (deriv a t) (u t) y

/-- The original integrated gradient is the actual spatial derivative
of the canonical field, with its genuine row integrability supplied by
the existing off-source differentiation theorem. -/
theorem gradientMoment_eq_fderiv {a : ℝ → Plane} {μ : ℝ → Plane → ℝ} {t d : ℝ}
    (hμ : Integrable (μ t) volume) (hd : 0 < d)
    (hgap : ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → d ≤ ‖a t-y‖) :
    gradientMoment a μ t=fderiv ℝ (canonicalVelocity (μ t)) (a t) :=
  (OffSourceKernelIntegral.fderiv_eq_integral hμ aemeasurable_id hd hgap).2.symm

theorem operator_transport {T : ℝ} (hT : 0 < T)
    {K : Set (Plane × Plane)} (hK : IsCompact K) (hgap : K ⊆ OffSourceGradientTransport.offDiagonal)
    {a : ℝ → Plane} (ha : AbsolutelyContinuousOnInterval a 0 T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htransport : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ y : Plane, ‖u t y‖ ≤ U)
    (hTube : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → (a t,y) ∈ K) :
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun y : Plane => μ t y • fderiv ℝ kernel (a t-y)) volume) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T),
        Integrable (ExteriorMaterialRate.materialDensity (μ t) (a t) (deriv a t) (u t)) volume) ∧
      Integrable (materialRate a μ u) ((volume : Measure ℝ).restrict (Icc 0 T)) ∧
      AbsolutelyContinuousOnInterval (gradientMoment a μ) 0 T ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 T),
        HasDerivAt (gradientMoment a μ) (materialRate a μ u t) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, gradientMoment a μ t = gradientMoment a μ 0+
        ∫ s in 0..t, materialRate a μ u s := by
  obtain ⟨d,hd,hKd⟩ := exists_uniform_gap hK hgap
  have hgaps (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ∀ᵐ y ∂(volume : Measure Plane), μ t y ≠ 0 → d ≤ ‖a t-y‖ :=
    (hTube t ht).mono fun y hy hn => hKd (a t,y) (hy hn)
  have hcur (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Integrable (μ t) volume := by
    have hi := (hflow.inverse_at t ht).inverse_measurePreserving.integrable_comp_of_integrable hμ₀
    have he : μ t =ᵐ[volume] μ₀ ∘ Y t :=
      ((hflow.inverse_at t ht).transport_iff (μ t) μ₀).mp (htransport t ht)
    exact hi.congr (Filter.EventuallyEq.symm he)
  have hGI (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      Integrable (fun y : Plane => μ t y • fderiv ℝ kernel (a t-y)) volume :=
    (OffSourceKernelIntegral.fderiv_eq_integral (hcur t ht) aemeasurable_id hd (hgaps t ht)).1
  have hRows : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T),
      Integrable (ExteriorMaterialRate.materialDensity (μ t) (a t) (deriv a t) (u t)) volume := by
    filter_upwards [hu.prodMk_left,ae_restrict_mem measurableSet_Icc] with t hut ht
    exact integrable_materialRow (hcur t ht) hut hd (hgaps t ht) (hspeed t ht)
  have hScalar (L : Plane →L[ℝ] ℝ) (v : Plane) :=
    OffSourceGradientTransport.material_transport hT L v hK hgap ha hflow htransport hμ₀ hc hμ hu hU hspeed hTube
  have hGM (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (L : Plane →L[ℝ] ℝ) (v : Plane) :
      L (gradientMoment a μ t v) = OffSourceGradientTransport.moment L v a μ t := by
    rw [gradientMoment,test_integral (hGI t ht) L v]
    apply integral_congr_ae
    filter_upwards [hgaps t ht] with y hy
    simp only [smul_apply,map_smul,smul_eq_mul]
    by_cases hz : μ t y=0
    · simp only [hz,zero_mul]
    · rw [KernelGradient.fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz)))]
  have hRT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T)
      (hi : Integrable (ExteriorMaterialRate.materialDensity (μ t) (a t) (deriv a t) (u t)) volume)
      (L : Plane →L[ℝ] ℝ) (v : Plane) :
      L (materialRate a μ u t v) = OffSourceGradientTransport.rate L v a μ u t := by
    rw [materialRate,test_integral hi L v]
    apply integral_congr_ae
    filter_upwards [hgaps t ht] with y hy
    simp only [ExteriorMaterialRate.materialDensity,smul_apply,map_smul,smul_eq_mul]
    by_cases hz : μ t y=0
    · simp only [hz,zero_mul]
    · rw [KernelSecondDifference.fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hz)))]
  have hRateTests : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Icc 0 T),
      ∀ L v, L (materialRate a μ u t v)=OffSourceGradientTransport.rate L v a μ u t := by
    filter_upwards [hRows,ae_restrict_mem measurableSet_Icc] with t hi ht
    exact fun L v => hRT t ht hi L v
  have hFTC (L : Plane →L[ℝ] ℝ) (v : Plane) (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) :
      OffSourceGradientTransport.moment L v a μ t=OffSourceGradientTransport.moment L v a μ 0+
        ∫ s in 0..t, OffSourceGradientTransport.rate L v a μ u s := by
    have hf := ((hScalar L v).2.2.2.2 t ht).2
    have hf0 := ((hScalar L v).2.2.2.2 0 ⟨le_rfl,hT.le⟩).2
    simp only [intervalIntegral.integral_same,add_zero] at hf0
    rw [←hf0] at hf
    exact hf
  exact ⟨hGI,hRows,PlaneOperatorScalarLaws.of_scalar_laws hT.le
    (gradientMoment a μ) (materialRate a μ u)
    (fun L v => OffSourceGradientTransport.moment L v a μ)
    (fun L v => OffSourceGradientTransport.rate L v a μ u)
    hGM hRateTests (fun L v => (hScalar L v).2.2.1) (fun L v => (hScalar L v).2.1)
    (fun L v => (hScalar L v).2.2.2.1) hFTC⟩

end EulerLean.Patch.OffSourceGradientOperatorTransport
