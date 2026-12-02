import EulerLean.Patch.AdaptedParameterScalarC1

/-!
# Closed-time continuity of the ORIGINAL finite-point adapted scalar

Source PDF p.78, equation (7.5). The exact existing regularStream, domain
and scalar are retained, including ALL finite point streams, the actual
spatial derivative at the receiving center, the full circulation divisor
and the 24th power. The proved physical-coordinate identity removes the
rotation without changing the original scalar. Its center is allowed.

The physical set U is arbitrary and may include BOTH closed time
endpoints. Only original stream C0, original spatial differentiability
and C0 of its ACTUAL spatial Frechet derivative are used. Genuine
finite-point derivative identities precede center evaluation and scalar
continuity. No time differentiability, scalar regularity certificate,
assigned jet or endpoint time extension is assumed or inferred. Actual
prescribed compact streams supply these C0 and spatial hypotheses.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedParameterScalarC0
open Set Filter Euler AdaptedRadius AdaptedParameterScalar
open scoped Topology

theorem continuousOn_regularStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hΨ : ContinuousOn Ψ U) :
    ContinuousOn (Function.uncurry (regularStream ε i Ψ)) (domain i U) := by
  have hc (j : ι) : Continuous (fun p : Parameters ι × Plane => p.1.2.1 j) :=
    (continuous_apply j).comp continuous_fst.snd.fst
  have hExt := hΨ.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
    (fun p (hp : p ∈ domain i U) => hp.1)
  change ContinuousOn (fun p : Parameters ι × Plane =>
    (∑ j ∈ Finset.univ.erase i, ε j * G0 (p.2 - p.1.2.1 j)) + Ψ (p.1.1, p.2)) _
  apply ContinuousOn.add _ hExt
  apply continuousOn_finsetSum
  intro j hj p hp
  exact continuousWithinAt_const.mul
    (((contDiffAt_G0 (sub_ne_zero.mpr (hp.2.2 j hj).1)).continuousAt.comp
      (f := fun q : Parameters ι × Plane => q.2 - q.1.2.1 j)
      (continuous_snd.sub (hc j)).continuousAt).continuousWithinAt)

theorem continuousOn_spatialGradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hDiff : ∀ p ∈ U, DifferentiableAt ℝ (fun x => Ψ (p.1, x)) p.2)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => Ψ (p.1, x)) p.2) U) :
    ContinuousOn (fun p : Parameters ι × Plane => fderiv ℝ (regularStream ε i Ψ p.1) p.2)
      (domain i U) := by
  have hc (j : ι) : Continuous (fun p : Parameters ι × Plane => p.1.2.1 j) :=
    (continuous_apply j).comp continuous_fst.snd.fst
  have hExt := hG.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
    (fun p (hp : p ∈ domain i U) => hp.1)
  have hSum : ContinuousOn (fun p : Parameters ι × Plane =>
      ∑ j ∈ Finset.univ.erase i, ε j • fderiv ℝ G0 (p.2 - p.1.2.1 j)) (domain i U) := by
    apply continuousOn_finsetSum
    intro j hj p hp
    exact (((contDiffAt_G0 (sub_ne_zero.mpr (hp.2.2 j hj).1)).continuousAt_fderiv
      (by simp)).comp (f := fun q : Parameters ι × Plane => q.2 - q.1.2.1 j)
        (continuous_snd.sub (hc j)).continuousAt).continuousWithinAt.const_smul (ε j)
  apply (hSum.add hExt).congr
  intro p hp
  exact AdaptedParameterScalarC1.fderiv_regularStream ε i
    (fun j hj => (hp.2.2 j hj).1) (hDiff _ hp.1)

theorem continuousOn_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hΨ : ContinuousOn Ψ U)
    (hDiff : ∀ p ∈ U, DifferentiableAt ℝ (fun x => Ψ (p.1, x)) p.2)
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => Ψ (p.1, x)) p.2) U) :
    ContinuousOn (scalar ε i Ψ) (domain i U) := by
  have hReg := continuousOn_regularStream ε i hΨ
  have hGrad := continuousOn_spatialGradient ε i hDiff hG
  have hc : Continuous (fun p : Parameters ι × Plane => p.1.2.1 i) :=
    (continuous_apply i).comp continuous_fst.snd.fst
  have hMap : MapsTo (fun p : Parameters ι × Plane => (p.1, p.1.2.1 i))
      (domain i U) (domain i U) := by
    intro p hp
    exact ⟨hp.2.1, hp.2.1, fun j hj => ⟨(hp.2.2 j hj).2, (hp.2.2 j hj).2⟩⟩
  have hMapC : ContinuousOn (fun p : Parameters ι × Plane => (p.1, p.1.2.1 i)) (domain i U) :=
    (continuous_fst.prodMk hc).continuousOn
  have hRb := hReg.comp hMapC hMap
  have hGb := hGrad.comp hMapC hMap
  have hz : ContinuousOn (fun p : Parameters ι × Plane => p.2 - p.1.2.1 i) (domain i U) :=
    (continuous_snd.sub hc).continuousOn
  have hjet := hGb.clm_apply hz
  have hnorm := hz.norm.pow 2
  have hΩ : ContinuousOn (fun p : Parameters ι × Plane => p.1.2.2.2 / 2) (domain i U) :=
    continuous_fst.snd.snd.snd.continuousOn.div_const 2
  have hExponent := (continuousOn_const (c := (24 : ℝ))).mul
    ((((hReg.sub hRb).sub hjet).sub (hΩ.mul hnorm)).div_const (ε i))
  have hformula := (hnorm.pow 12).mul (Real.continuous_exp.comp_continuousOn hExponent)
  convert! hformula using 1
  exact funext (scalar_eq_physical ε i Ψ)

end EulerLean.Patch.AdaptedParameterScalarC0
