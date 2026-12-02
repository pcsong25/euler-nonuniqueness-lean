import EulerLean.Patch.BoundedEulerAdaptedMaximum
import EulerLean.Patch.ClippedScalarRadius

/-!
# Actual finite Euler clipped-label radii and excursion material jets

The constructed finite Euler map supplies joint continuity, every-label
C1 trajectories, actual ODE jets and bounded velocity. The original
local C1 EVEN POWER, including at center labels, supplies genuine scalar
label AC. Positive clipping gives AC of every clipped label radius.
One conull parameter-derivative time set works before ALL labels and
ALL positive barrier levels. On an excursion the actual clipped jet is
the actual physical-radius material derivative, with the center exclusion
derived from that excursion. No maximum derivative or growth bound is
assumed. Scope is the actual physical interval [0,1].
-/

noncomputable section
namespace EulerLean.Patch.BoundedEulerClippedRadius

open Set Filter MeasureTheory Euler CompactLabelTransport AdaptedParameterScalar
  SupportRadiusMaterialRate CompactLabelScalarMaximum ClippedScalarRadius
open scoped ENNReal Topology

theorem label_regularity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w₀ : Plane → ℝ} (h1 : MemLp w₀ 1 volume) (hTop : MemLp w₀ ⊤ volume)
    {R : ℝ} (hsupport : ∀ x : Plane, x ∉ Metric.closedBall (0 : Plane) R → w₀ x = 0)
    {Xn : ℕ → ℝ → C(Labels R, Plane)}
    (hXn : ∀ n, RegularizedEuler.Conclusion w₀ h1 n R (Xn n))
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ}
    {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    {a : ℝ → Parameters ι} (ha : AbsolutelyContinuousOnInterval a 0 1)
    {O : Set (ℝ × Plane)} (hO : IsOpen O) (hΨ : ContDiffOn ℝ 3 Ψ O)
    (hDomain : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K,
      (a t, BoundedEulerFlow.forward w₀ R Xn t x) ∈ domain i O)
    {δ : ℝ} (hδ : 0 < δ) :
    let X := BoundedEulerFlow.forward w₀ R Xn
    let u := BoundedEulerFlow.field w₀ R Xn
    let F := fun t x => clippedRoot δ (scalar ε i Ψ (a t, X t x))
    (∀ x ∈ K, AbsolutelyContinuousOnInterval (fun t => F t x) 0 1) ∧
      (∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), ∀ x ∈ K, ∀ B : ℝ,
        δ ≤ B → B < F t x →
        HasDerivAt (fun s => F s x)
          (fderiv ℝ (physicalRadius ε i Ψ) (a t, X t x) (deriv a t, u t (X t x))) t) := by
  let X := BoundedEulerFlow.forward w₀ R Xn
  let u := BoundedEulerFlow.field w₀ R Xn
  have hp := BoundedEulerAdaptedMaximum.flow_properties h1 hTop hsupport hXn
  have hcont : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) 1 ×ˢ K) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hp.1.comp (show Continuous (fun p : Icc (0 : ℝ) 1 ×ˢ K =>
      ((⟨p.1.1, p.2.1⟩ : Icc (0 : ℝ) 1), p.1.2)) by fun_prop)
  have hAC (x : Plane) (_ : x ∈ K) : AbsolutelyContinuousOnInterval (fun t => X t x) 0 1 :=
    (hp.2.1 x).contDiffOn.absolutelyContinuousOnInterval
  have hJet : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 1)), ∀ x ∈ K,
      HasDerivAt (fun s => X s x) (u t (X t x)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact fun x _ => hp.2.2.1 t (Ioo_subset_Icc_self ht) x
  obtain ⟨C, hC, hL1, hLabelAC, hD, hMaxAC⟩ := exists_uniform_control (by norm_num : (0 : ℝ) < 1)
    hK hne ha hcont hAC hJet
    (mul_nonneg (by positivity) (RegularizedEuler.initialNorm_nonneg w₀))
    (fun t ht x _ => hp.2.2.2.2 t ht _)
    (isOpen_domain i hO) (contDiffOn_scalar ε i hO hΨ) hDomain
  refine ⟨fun x hx => absolutelyContinuous_clippedRoot zero_le_one hδ (hLabelAC x hx), ?_⟩
  have hda := ParameterScalarTransport.ae_hasDerivAt_parameter ha
  filter_upwards [hda.filter_mono (ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)),
    ae_restrict_mem measurableSet_Ioo] with t hta ht
  intro x hx B hδB hB
  have htm : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hd := hDomain t htm x hx
  apply hasDerivAt_clipped_physicalRadius ε i hδ hta (hp.2.2.1 t htm x) hδB hB
  · intro j hj
    exact (hd.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1
  · intro j hj
    exact (hd.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).2
  · exact hΨ.contDiffAt (hO.mem_nhds hd.1)
  · exact hΨ.contDiffAt (hO.mem_nhds hd.2.1)

end EulerLean.Patch.BoundedEulerClippedRadius
