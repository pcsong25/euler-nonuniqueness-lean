import EulerLean.Patch.AdaptedRadius
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Actual temporal differentiation of the centered rotating stream

Source: PDFp78, the exact exterior-stream derivative following (7.6),
feeding (7.7). The circulation is fixed in time and the entire rotation
stream remains inside1/ε. No q-time derivative or K0 bound is assumed.
-/

noncomputable section

namespace EulerLean.Patch.AdaptedTimeDerivative

open Set Filter AdaptedRadius
open scoped Topology

abbrev SpaceTime := ℝ × Plane

def spatialInjection : Plane →L[ℝ] SpaceTime :=
  (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane)

@[simp] theorem spatialInjection_apply (v : Plane) : spatialInjection v = (0, v) := rfl

def spatialRestrict : (SpaceTime →L[ℝ] ℝ) →L[ℝ] (Plane →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Plane SpaceTime ℝ).flip spatialInjection

@[simp] theorem spatialRestrict_apply (L : SpaceTime →L[ℝ] ℝ) (v : Plane) :
    spatialRestrict L v = L (0, v) := rfl

/-- The actual derivative of the spatial slice, rather than an unrelated jet. -/
def Dx (P : SpaceTime → ℝ) (p : SpaceTime) : Plane →L[ℝ] ℝ :=
  fderiv ℝ (fun x : Plane => P (p.1, x)) p.2

theorem Dx_eq_spatialRestrict {P : SpaceTime → ℝ} {p : SpaceTime}
    (hP : DifferentiableAt ℝ P p) : Dx P p = spatialRestrict (fderiv ℝ P p) := by
  have hinj : HasFDerivAt (𝕜 := ℝ) (fun x : Plane => (p.1, x)) spatialInjection p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hs := hP.hasFDerivAt.comp p.2 hinj
  exact hs.fderiv

/-- Genuine differentiation of the actual slice derivative follows from
joint C² regularity, with the spatial projection explicitly constructed. -/
theorem hasFDerivAt_Dx {P : SpaceTime → ℝ} {p : SpaceTime}
    (hP : ContDiffAt ℝ 2 P p) :
    HasFDerivAt (Dx P) (spatialRestrict.comp (fderiv ℝ (fderiv ℝ P) p)) p := by
  have heq : Dx P =ᶠ[𝓝 p] (fun z => spatialRestrict (fderiv ℝ P z)) := by
    filter_upwards [hP.eventually (by norm_num)] with z hz
    exact Dx_eq_spatialRestrict (hz.differentiableAt (by norm_num))
  have hd := spatialRestrict.hasFDerivAt.comp p
    ((hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact hd.congr_of_eventuallyEq heq

theorem hasDerivAt_rotation {θ : ℝ → ℝ} {t θ' : ℝ}
    (hθ : HasDerivAt θ θ' t) (y : Plane) :
    HasDerivAt (fun s => rotation (Circle.exp (θ s)) y)
      (θ' • perp (rotation (Circle.exp (θ t)) y)) t := by
  have hd := (((hθ.ofReal_comp).mul_const Complex.I).cexp).mul_const y
  convert! hd using 1
  simp only [rotation_apply, Circle.coe_exp, perp, Complex.real_smul]
  ring

def timeCorrection (P : SpaceTime → ℝ) (b : ℝ → Plane) (θ Ω : ℝ → ℝ)
    (ε : ℝ) (t : ℝ) (y : Plane) : ℝ :=
  correction (fun x => P (t, x)) (b t) (θ t) ε (Ω t) y

/-- The literal pointwise derivative before any mixed-partial or moving
frame cancellations. All terms arise from genuine parameter derivatives. -/
theorem hasDerivAt_timeCorrection_raw {P : SpaceTime → ℝ}
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hPb : ContDiffAt ℝ 2 P (t, b t))
    (hPx : DifferentiableAt ℝ P (t, b t + rotation (Circle.exp (θ t)) y)) :
    HasDerivAt (fun s => timeCorrection P b θ Ω ε s y)
      ((fderiv ℝ P (t, b t + rotation (Circle.exp (θ t)) y)
          (1, b' + θ' • perp (rotation (Circle.exp (θ t)) y)) -
        fderiv ℝ P (t, b t) (1, b') -
        fderiv ℝ (fderiv ℝ P) (t, b t) (1, b') (0, rotation (Circle.exp (θ t)) y) -
        Dx P (t, b t) (θ' • perp (rotation (Circle.exp (θ t)) y)) - Ω' / 2 * ‖y‖ ^ 2) / ε) t := by
  have hw := hasDerivAt_rotation hθ y
  have hbase : HasDerivAt (fun s : ℝ => (s, b s)) (1, b') t := (hasDerivAt_id t).prodMk hb
  have hfar : HasDerivAt (fun s : ℝ => (s, b s + rotation (Circle.exp (θ s)) y))
      (1, b' + θ' • perp (rotation (Circle.exp (θ t)) y)) t := (hasDerivAt_id t).prodMk (hb.add hw)
  have hPbase := (hPb.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hbase
  have hPfar := hPx.hasFDerivAt.comp_hasDerivAt t hfar
  have hG := (hasFDerivAt_Dx hPb).comp_hasDerivAt t hbase
  have hpair := hG.clm_apply hw
  have hrot := (hPfar.sub hPbase).sub hpair
  have hquad := (hΩ.mul_const (‖y‖ ^ 2 / 2))
  have hd := (hrot.sub hquad).div_const ε
  convert! hd using 1
  · funext s
    simp only [timeCorrection, correction, rotatedStream, centeredStream, Dx,
      Function.comp_def, Pi.sub_apply, div_eq_mul_inv]
    ring
  · simp only [ContinuousLinearMap.comp_apply, spatialRestrict_apply, Function.comp_def]
    ring

/-- Actual material scalar (∂t+v·∇)P at one fixed velocity v. -/
def materialScalar (P : SpaceTime → ℝ) (t : ℝ) (v x : Plane) : ℝ :=
  fderiv ℝ P (t, x) (1, v)

theorem fderiv_materialScalar_apply {P : SpaceTime → ℝ} {t : ℝ} {x : Plane}
    (hP : ContDiffAt ℝ 2 P (t, x)) (v w : Plane) :
    fderiv ℝ (materialScalar P t v) x w =
      fderiv ℝ (fderiv ℝ P) (t, x) (1, v) (0, w) := by
  have hDP := ((hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have heval := (ContinuousLinearMap.apply ℝ ℝ (1, v)).hasFDerivAt.comp (t, x) hDP
  have hs := heval.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  have hsymm := (hP.isSymmSndFDerivAt (by norm_num)).eq (0, w) (1, v)
  rw [show fderiv ℝ (materialScalar P t v) x = _ from hs.fderiv]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply] using hsymm

def correctionRate (P : SpaceTime → ℝ) (b : Plane) (θ ε Ω' θ' t : ℝ) (b' y : Plane) : ℝ :=
  (centeredStream (materialScalar P t b') b (rotation (Circle.exp θ) y) +
    θ' * fderiv ℝ (centeredStream (fun x => P (t, x)) b)
      (rotation (Circle.exp θ) y) (perp (rotation (Circle.exp θ) y)) - Ω' / 2 * ‖y‖ ^ 2) / ε

/-- The exact exterior centered-material derivative in the manuscript,
including the angular term and the derivative of the rotation stream. -/
theorem hasDerivAt_timeCorrection {P : SpaceTime → ℝ}
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hPb : ContDiffAt ℝ 2 P (t, b t))
    (hPx : DifferentiableAt ℝ P (t, b t + rotation (Circle.exp (θ t)) y)) :
    HasDerivAt (fun s => timeCorrection P b θ Ω ε s y)
      (correctionRate P (b t) (θ t) ε Ω' θ' t b' y) t := by
  apply (hasDerivAt_timeCorrection_raw hb hθ hΩ hPb hPx).congr_deriv
  have hDb := Dx_eq_spatialRestrict (hPb.differentiableAt (by norm_num))
  have hDx := Dx_eq_spatialRestrict hPx
  have hslice : DifferentiableAt ℝ (fun x : Plane => P (t, x)) (b t + rotation (Circle.exp (θ t)) y) :=
    ((hPx.hasFDerivAt.comp _ ((hasFDerivAt_const t _).prodMk (hasFDerivAt_id _))).differentiableAt)
  have hcent := (hasFDerivAt_centeredStream hslice).fderiv
  unfold correctionRate
  rw [hcent]
  unfold centeredStream
  rw [fderiv_materialScalar_apply hPb]
  change _ = _
  have hdir : ((1 : ℝ), b' + θ' • perp (rotation (Circle.exp (θ t)) y)) =
      (1, b') + (0, θ' • perp (rotation (Circle.exp (θ t)) y)) := by simp
  rw [hdir, map_add]
  have hfar : fderiv ℝ P (t, b t + rotation (Circle.exp (θ t)) y)
      (0, θ' • perp (rotation (Circle.exp (θ t)) y)) =
      Dx P (t, b t + rotation (Circle.exp (θ t)) y) (θ' • perp (rotation (Circle.exp (θ t)) y)) := by
    rw [hDx]; rfl
  rw [hfar]
  change _ = _
  simp only [Dx, sub_apply, map_smul, smul_eq_mul, materialScalar]
  ring

/-- The source's angle is chosen by θ'=Ω; ε remains fixed in time. -/
theorem hasDerivAt_timeCorrection_source_angle {P : SpaceTime → ℝ}
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hPb : ContDiffAt ℝ 2 P (t, b t))
    (hPx : DifferentiableAt ℝ P (t, b t + rotation (Circle.exp (θ t)) y)) :
    HasDerivAt (fun s => timeCorrection P b θ Ω ε s y)
      (correctionRate P (b t) (θ t) ε Ω' (Ω t) t b' y) t :=
  hasDerivAt_timeCorrection hb hθ hΩ hPb hPx

theorem hasDerivAt_rotation_vector {θ : ℝ → ℝ} {x : ℝ → Plane} {t θ' : ℝ} {x' : Plane}
    (hθ : HasDerivAt θ θ' t) (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => rotation (Circle.exp (θ s)) (x s))
      (θ' • perp (rotation (Circle.exp (θ t)) (x t)) + rotation (Circle.exp (θ t)) x') t := by
  have hd := (((hθ.ofReal_comp).mul_const Complex.I).cexp).mul hx
  convert! hd using 1
  simp only [rotation_apply, Circle.coe_exp, perp, Complex.real_smul]
  ring

/-- Actual relative-center differentiation cancels both translation and
rigid rotation when θ'=Ω, exactly as on sourcep78. The hypotheses are
genuine center derivatives, not an assumed derivative of the rotated gap. -/
theorem hasDerivAt_rotated_relative_centers {bᵢ bⱼ : ℝ → Plane} {θ : ℝ → ℝ}
    {t ω : ℝ} {c c' Wᵢ Wⱼ δᵢ δⱼ : Plane}
    (hθ : HasDerivAt θ ω t)
    (hbi : HasDerivAt bᵢ (c' + ω • perp (bᵢ t - c) + Wᵢ + δᵢ) t)
    (hbj : HasDerivAt bⱼ (c' + ω • perp (bⱼ t - c) + Wⱼ + δⱼ) t) :
    HasDerivAt (fun s => rotation (Circle.exp (-θ s)) (bᵢ s - bⱼ s))
      (rotation (Circle.exp (-θ t)) (Wᵢ - Wⱼ + δᵢ - δⱼ)) t := by
  apply (hasDerivAt_rotation_vector hθ.neg (hbi.sub hbj)).congr_deriv
  simp only [rotation_apply, perp, Complex.real_smul, Pi.neg_apply, Pi.sub_apply, Complex.ofReal_neg]
  ring

@[simp] theorem correctionRate_zero (P : SpaceTime → ℝ) (b : Plane)
    (θ ε Ω' θ' t : ℝ) (b' : Plane) : correctionRate P b θ ε Ω' θ' t b' 0 = 0 := by
  simp only [correctionRate, centeredStream, map_zero, add_zero, sub_self,
    perp_zero, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]

theorem hasDerivAt_logRadius_time {P : SpaceTime → ℝ}
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hPb : ContDiffAt ℝ 2 P (t, b t))
    (hPx : DifferentiableAt ℝ P (t, b t + rotation (Circle.exp (θ t)) y)) :
    HasDerivAt (fun s => logRadius (fun x => P (s, x)) (b s) (θ s) ε (Ω s) y)
      (correctionRate P (b t) (θ t) ε Ω' θ' t b' y) t :=
  (hasDerivAt_timeCorrection hb hθ hΩ hPb hPx).const_add (G0 y)

/-- The actual time derivative of the smooth even-power expression is
νρ^ν∂tlogρ, including the origin. No temporal growth bound is assumed. -/
theorem hasDerivAt_adaptedPower_time {P : SpaceTime → ℝ}
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hPb : ContDiffAt ℝ 2 P (t, b t))
    (hPx : DifferentiableAt ℝ P (t, b t + rotation (Circle.exp (θ t)) y)) (k : ℕ) :
    HasDerivAt (fun s => adaptedPower (fun x => P (s, x)) (b s) (θ s) ε (Ω s) k y)
      (((2 * k : ℕ) : ℝ) * adaptedPower (fun x => P (t, x)) (b t) (θ t) ε (Ω t) k y *
        correctionRate P (b t) (θ t) ε Ω' θ' t b' y) t := by
  have hq := hasDerivAt_timeCorrection (ε := ε) hb hθ hΩ hPb hPx
  have hd := ((hq.const_mul ((2 * k : ℕ) : ℝ)).exp).const_mul ((‖y‖ ^ 2) ^ k)
  convert! hd using 1
  simp only [adaptedPower, timeCorrection]
  ring

/-- The actual translated logarithmic interaction remainder is
differentiated from a genuine C¹ relative-center curve. No second time
derivative of the centers or assigned remainder derivative is required. -/
theorem hasDerivAt_centeredG0 {a : ℝ → Plane} {t : ℝ} {a' y : Plane}
    (ha : HasDerivAt a a' t) (ha0 : a t ≠ 0) (hay : a t + y ≠ 0) :
    HasDerivAt (fun s => centeredStream G0 (a s) y)
      (fderiv ℝ G0 (a t + y) a' - fderiv ℝ G0 (a t) a' -
        fderiv ℝ (fderiv ℝ G0) (a t) a' y) t := by
  have hfar := (hasFDerivAt_G0 hay).comp_hasDerivAt t (ha.add_const y)
  have hbase := (hasFDerivAt_G0 ha0).comp_hasDerivAt t ha
  have hG : ContDiffAt ℝ 2 G0 (a t) := (contDiffAt_G0 ha0).of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have hD := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ha
  have hpair := hD.clm_apply (hasDerivAt_const t y)
  have hd := (hfar.sub hbase).sub hpair
  convert! hd using 1
  simp only [map_zero, add_zero, (hasFDerivAt_G0 hay).fderiv, (hasFDerivAt_G0 ha0).fderiv]

theorem centeredStream_G0_rotation (Q : Plane ≃ₗᵢ[ℝ] Plane) {a : Plane} (ha : a ≠ 0) (y : Plane) :
    centeredStream G0 (Q a) (Q y) = centeredStream G0 a y := by
  have hQa : Q a ≠ 0 := fun h => ha (Q.injective (h.trans Q.map_zero.symm))
  unfold centeredStream
  rw [← map_add, (hasFDerivAt_G0 hQa).fderiv, (hasFDerivAt_G0 ha).fderiv]
  simp only [G0, LinearIsometryEquiv.norm_map, smul_apply, smul_eq_mul,
    innerSL_apply_apply, LinearIsometryEquiv.inner_map_map]

def rotatedGap (θ : ℝ → ℝ) (bᵢ bⱼ : ℝ → Plane) (t : ℝ) : Plane :=
  rotation (Circle.exp (-θ t)) (bᵢ t - bⱼ t)

/-- Source interaction contribution, with its original fixed ε_j/ε_i.
The rotating-center derivative has no rigid Ω term after the proved
cancellation. This is an exact rate, not yet the quantitative K0 bound. -/
theorem hasDerivAt_rotating_interaction {bᵢ bⱼ : ℝ → Plane} {θ : ℝ → ℝ}
    {t ω εᵢ εⱼ : ℝ} {c c' Wᵢ Wⱼ δᵢ δⱼ y : Plane}
    (hθ : HasDerivAt θ ω t)
    (hbi : HasDerivAt bᵢ (c' + ω • perp (bᵢ t - c) + Wᵢ + δᵢ) t)
    (hbj : HasDerivAt bⱼ (c' + ω • perp (bⱼ t - c) + Wⱼ + δⱼ) t)
    (ha0 : rotatedGap θ bᵢ bⱼ t ≠ 0) (hay : rotatedGap θ bᵢ bⱼ t + y ≠ 0) :
    let a := rotatedGap θ bᵢ bⱼ t
    let a' := rotation (Circle.exp (-θ t)) (Wᵢ - Wⱼ + δᵢ - δⱼ)
    HasDerivAt (fun s => (εⱼ / εᵢ) * centeredStream G0 (rotatedGap θ bᵢ bⱼ s) y)
      ((εⱼ / εᵢ) * (fderiv ℝ G0 (a + y) a' - fderiv ℝ G0 a a' -
        fderiv ℝ (fderiv ℝ G0) a a' y)) t :=
  (hasDerivAt_centeredG0 (hasDerivAt_rotated_relative_centers hθ hbi hbj) ha0 hay).const_mul (εⱼ / εᵢ)

theorem centeredStream_G0_shift (b c h : Plane) :
    centeredStream (fun x => G0 (x - c)) b h = centeredStream G0 (b - c) h := by
  unfold centeredStream
  rw [fderiv_comp_sub]
  congr 2
  abel_nf

/-- The original translated/rotated interaction is exactly the relative
rotated G0 remainder used by the source, with no change of phase. -/
theorem centeredStream_G0_rotated_gap {bᵢ bⱼ : Plane} (θ : ℝ) (hgap : bᵢ - bⱼ ≠ 0) (y : Plane) :
    centeredStream (fun x => G0 (x - bⱼ)) bᵢ (rotation (Circle.exp θ) y) =
      centeredStream G0 (rotation (Circle.exp (-θ)) (bᵢ - bⱼ)) y := by
  rw [centeredStream_G0_shift]
  let Q := rotation (Circle.exp θ)
  have hQ : rotation (Circle.exp (-θ)) = Q.symm := by simp only [Q, rotation_symm, Circle.exp_neg]
  have ha : Q.symm (bᵢ - bⱼ) ≠ 0 := fun h => hgap (Q.symm.injective (h.trans Q.symm.map_zero.symm))
  rw [hQ, ← centeredStream_G0_rotation Q ha y, LinearIsometryEquiv.apply_symm_apply]

theorem hasDerivAt_actual_rotating_interaction {bᵢ bⱼ : ℝ → Plane} {θ : ℝ → ℝ}
    {t ω εᵢ εⱼ : ℝ} {c c' Wᵢ Wⱼ δᵢ δⱼ y : Plane}
    (hθ : HasDerivAt θ ω t)
    (hbi : HasDerivAt bᵢ (c' + ω • perp (bᵢ t - c) + Wᵢ + δᵢ) t)
    (hbj : HasDerivAt bⱼ (c' + ω • perp (bⱼ t - c) + Wⱼ + δⱼ) t)
    (ha0 : rotatedGap θ bᵢ bⱼ t ≠ 0) (hay : rotatedGap θ bᵢ bⱼ t + y ≠ 0) :
    let a := rotatedGap θ bᵢ bⱼ t
    let a' := rotation (Circle.exp (-θ t)) (Wᵢ - Wⱼ + δᵢ - δⱼ)
    HasDerivAt (fun s => (εⱼ / εᵢ) * centeredStream (fun x => G0 (x - bⱼ s)) (bᵢ s)
      (rotation (Circle.exp (θ s)) y))
      ((εⱼ / εᵢ) * (fderiv ℝ G0 (a + y) a' - fderiv ℝ G0 a a' -
        fderiv ℝ (fderiv ℝ G0) a a' y)) t := by
  apply (hasDerivAt_rotating_interaction hθ hbi hbj ha0 hay).congr_of_eventuallyEq
  have hgap : bᵢ t - bⱼ t ≠ 0 := by
    intro h
    apply ha0
    simp only [rotatedGap, h, map_zero]
  have hnear := (hbi.continuousAt.sub hbj.continuousAt).eventually (eventually_ne_nhds hgap)
  filter_upwards [hnear] with s hs
  rw [centeredStream_G0_rotated_gap (θ s) hs]
  rfl

end EulerLean.Patch.AdaptedTimeDerivative
