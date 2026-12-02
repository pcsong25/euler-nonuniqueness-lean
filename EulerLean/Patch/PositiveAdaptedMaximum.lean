import EulerLean.Patch.PositiveScalarMaximum
import EulerLean.Patch.SupportRadiusMaterialRate

/-!
# Actual adapted radius maximum, including center labels

Source: PDF page 80. The literal physical even power is a local C1
scalar even at the moving centroid. Its compact maximum is AC by the
proved actual label-scalar application. Measure preservation makes the
preimage of the centroid a null set; actual unit initial mass therefore
gives a strictly positive weighted label integral and maximum. Compact
time continuity supplies a positive lower bound for the root calculus.

All-label continuity/trajectory jets and actual MP are explicit physical
flow dependencies here. Their finite Euler instantiation and the support
comparison are separate; no radius derivative at the center is asserted.
-/

noncomputable section
namespace EulerLean.Patch.PositiveAdaptedMaximum

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar
  AdaptedRateDecomposition SupportRadiusMaterialRate CompactLabelScalarMaximum
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem physicalRadius_nonneg (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) (x : Plane) : 0 ≤ physicalRadius ε i Ψ (a, x) := by
  unfold physicalRadius parameterRadius radius
  positivity

theorem physicalRadius_pow (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) (x : Plane) : physicalRadius ε i Ψ (a, x) ^ 24 = scalar ε i Ψ (a, x) := by
  let y := inverseFramePoint i a x
  have hback : framePoint i a y = x := Homeomorph.apply_symm_apply _ _
  have hs := scalar_framePoint ε i Ψ a y
  rw [hback] at hs
  change radius (regularStream ε i Ψ a) (a.2.1 i) a.2.2.1 (ε i) a.2.2.2 y ^ 24 = _
  rw [hs]
  exact (adaptedPower_eq_radius_pow (regularStream ε i Ψ a) (a.2.1 i) a.2.2.1 (ε i) a.2.2.2 12 y).symm

theorem physicalRadius_eq_root (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) (x : Plane) :
    physicalRadius ε i Ψ (a, x) = (scalar ε i Ψ (a, x)) ^ (1 / 24 : ℝ) := by
  rw [← physicalRadius_pow]
  simpa only [Nat.cast_ofNat, one_div] using
    (Real.pow_rpow_inv_natCast (physicalRadius_nonneg ε i Ψ a x) (by norm_num : (24 : ℕ) ≠ 0)).symm

theorem scalar_pos_off_center (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) {x : Plane} (hx : x ≠ a.2.1 i) : 0 < scalar ε i Ψ (a, x) := by
  rw [scalar_eq_physical]
  exact mul_pos (pow_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))) _) (Real.exp_pos _)

/-- True MP removes only a null set of CENTER labels. Actual compact
weighted integrability precedes strict positivity and maximum comparison. -/
theorem maximum_scalar_pos (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) {X : Plane → Plane} {K : Set Plane} (hK : IsCompact K)
    (hX : MeasurePreserving X (volume : Measure Plane) volume)
    (hcont : ContinuousOn (fun x => scalar ε i Ψ (a, X x)) K)
    {μ₀ : Plane → ℝ} (h1 : MemLp μ₀ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x) (hmass : (∫ x : Plane, μ₀ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ₀ x = 0) :
    Integrable (fun x : Plane => μ₀ x * scalar ε i Ψ (a, X x)) volume ∧
      0 < ∫ x : Plane, μ₀ x * scalar ε i Ψ (a, X x) ∧
      0 < CompactMaximumAC.maximum (fun _ x => scalar ε i Ψ (a, X x)) K 0 := by
  have hmean := PositiveScalarMaximum.integral_le_maximum
    (F := fun _ x => scalar ε i Ψ (a, X x)) (t := 0) hK hcont h1 hpos hmass hs
  have hnn : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x * scalar ε i Ψ (a, X x) :=
    hpos.mono fun x hx => mul_nonneg hx (by rw [← physicalRadius_pow]; positivity)
  have hpositive : 0 < ∫ x : Plane, μ₀ x * scalar ε i Ψ (a, X x) := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hnn)
    intro heq
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hmean.1).mp heq.symm
    have hnull := hX.quasiMeasurePreserving.ae ((volume : Measure Plane).ae_ne (a.2.1 i))
    have hμzero : μ₀ =ᵐ[volume] 0 := by
      filter_upwards [hz, hnull] with x hx hxn
      exact (mul_eq_zero.mp hx).resolve_right (ne_of_gt (scalar_pos_off_center ε i Ψ a hxn))
    have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos (memLp_one_iff_integrable.mp h1)).mpr hμzero
    rw [hmass] at hzero
    norm_num at hzero
  exact ⟨hmean.1, hpositive, hpositive.trans_le hmean.2⟩

/-- The actual scalar C1 theorem and true physical label jets derive
smooth-power maximum AC. MP/unit initial mass then discharge positivity,
and the exact root/maximum identity gives the literal RADIUS maximum AC. -/
theorem absolutelyContinuous_maximum (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ}
    {T : ℝ} (hT : 0 < T) {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {a : ℝ → Parameters ι} (ha : AbsolutelyContinuousOnInterval a 0 T)
    {X : ℝ → Plane → Plane} (hX : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) T ×ˢ K))
    (hAC : ∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => X t x) 0 T)
    (hMP : ∀ t ∈ Icc (0 : ℝ) T, MeasurePreserving (X t) (volume : Measure Plane) volume)
    {u : ℝ → Plane → Plane}
    (hjets : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      ∀ x ∈ K, HasDerivAt (fun s => X s x) (u t (X t x)) t)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, ‖u t (X t x)‖ ≤ U)
    {μ₀ : Plane → ℝ} (h1 : MemLp μ₀ 1 volume)
    (hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ x) (hmass : (∫ x : Plane, μ₀ x) = 1)
    (hs : ∀ᵐ x ∂(volume : Measure Plane), x ∉ K → μ₀ x = 0)
    {O : Set (ℝ × Plane)} (hO : IsOpen O) (hΨ : ContDiffOn ℝ 3 Ψ O)
    (hDomain : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ K, (a t, X t x) ∈ domain i O) :
    let F := fun t x => physicalRadius ε i Ψ (a t, X t x)
    AbsolutelyContinuousOnInterval (CompactMaximumAC.maximum F K) 0 T ∧
      ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) T,
        δ ≤ CompactMaximumAC.maximum (fun s x => F s x ^ 24) K t ∧
        CompactMaximumAC.maximum F K t =
          (CompactMaximumAC.maximum (fun s x => F s x ^ 24) K t) ^ (1 / 24 : ℝ) := by
  let F := fun t x => physicalRadius ε i Ψ (a t, X t x)
  let G := labelScalar (scalar ε i Ψ) a X
  have hP := contDiffOn_scalar ε i hO hΨ
  obtain ⟨C, hC, hL1, hLabelAC, hD, hMaxAC⟩ := exists_uniform_control hT hK hne ha hX hAC hjets hU hspeed
    (isOpen_domain i hO) hP hDomain
  have hcont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ContinuousOn (G t) K :=
    hP.continuousOn.comp (continuousOn_const.prodMk
      (hX.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht, hx⟩)))
      (fun x hx => hDomain t ht x hx)
  have heq : (fun t x => F t x ^ 24) = G := by
    funext t x
    exact physicalRadius_pow ε i Ψ (a t) (X t x)
  have hFcont (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : ContinuousOn (F t) K :=
    ((hcont t ht).rpow_const (p := (1 / 24 : ℝ)) (fun _ _ => Or.inr (by norm_num))).congr
      (fun x _ => physicalRadius_eq_root ε i Ψ (a t) (X t x))
  have hpositive : ∀ t ∈ Icc (0 : ℝ) T, 0 < CompactMaximumAC.maximum G K t := by
    intro t ht
    exact (maximum_scalar_pos ε i Ψ (a t) hK (hMP t ht) (hcont t ht) h1 hpos hmass hs).2.2
  have hPowAC : AbsolutelyContinuousOnInterval (CompactMaximumAC.maximum (fun t x => F t x ^ 24) K) 0 T := by
    rw [heq]
    exact hMaxAC
  have hPowPos : ∀ t ∈ Icc (0 : ℝ) T, 0 < CompactMaximumAC.maximum (fun s x => F s x ^ 24) K t := by
    simpa only [heq] using hpositive
  obtain ⟨δ, hδ, hLower⟩ := PositiveScalarMaximum.exists_pos_lower_bound hT.le hPowAC hPowPos
  refine ⟨PositiveScalarMaximum.absolutelyContinuous_maximum_of_positive_power hT.le hK hne hFcont
    (fun t _ x _ => physicalRadius_nonneg ε i Ψ (a t) (X t x)) (by norm_num : 0 < (24 : ℕ)) hPowAC hPowPos,
    δ, hδ, ?_⟩
  intro t ht
  exact ⟨hLower t ht, PositiveScalarMaximum.maximum_eq_root_maximum_pow hK hne (hFcont t ht)
    (fun x _ => physicalRadius_nonneg ε i Ψ (a t) (X t x)) (by norm_num : 0 < (24 : ℕ))⟩

end EulerLean.Patch.PositiveAdaptedMaximum
