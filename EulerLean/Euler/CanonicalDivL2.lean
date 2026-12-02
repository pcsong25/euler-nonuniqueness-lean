import EulerLean.Euler.RieszGradientL2
import EulerLean.Euler.PlanarDivCurl

/-!
# The actual normalized K-div correction on L2

Source PDF pp.86--87 retains the POSITIVE correction
`(2*pi)^(-1) K * div(zeta_ext * w)` after cutting off the exterior stream.
The cutoff exterior need not have zero curl away from the physical tube.

This module constructs its order-zero L2 operator from the already proved
physical-gradient L2 map, using the two actual real vector components.
The unnormalized K-div operator has norm at most 16*pi; the normalized
correction has norm at most 8. Every function application requires genuine
L2 membership before forming its class.

For an actual smooth compact vector source F the class is a.e. the genuine
pointwise convolution `(2*pi)^(-1) canonicalVelocity(div F)`. All scalar
kernel rows are integrable before the integration and differentiation
identities are used. This SMOOTH representative has pointwise divergence
zero and physical curl `div F`, verifying the normalization and positive
sign, including the kernel's origin contribution.

For arbitrary real zeta in L-infinity and vector w in L2, the actual product
is L2 and its correction is bounded by `8 * ||zeta||infty * ||w||2`.
A compact smooth exterior supplies the ACTUAL zeta=curl(V), with no
curl-zero hypothesis. Individual self velocities are never required to be
L2. This is an actual correction-operator/PDE prerequisite, not a projected
relative-velocity equation, rough curl-calibration theorem, energy identity
or prescribed-exterior patch uniqueness theorem.
-/

noncomputable section
namespace EulerLean.Euler.CanonicalDivL2
open Set Filter MeasureTheory RieszGradientL2 ContinuousLinearMap
open scoped ENNReal Topology

abbrev VectorL2 := Lp Plane 2 (volume : Measure Plane)

def coordinate (i : Fin 2) : VectorL2 →L[ℝ] RealL2 := (coordinateDual i).compLpL 2 volume

def evaluation (i : Fin 2) : OperatorL2 →L[ℝ] VectorL2 :=
  (ContinuousLinearMap.apply ℝ Plane (SmoothCanonicalRieszL2.basis i)).compLpL 2 volume

def column (i : Fin 2) : VectorL2 →L[ℝ] VectorL2 :=
  (evaluation i).comp (operator.comp (coordinate i))

def divergenceOperator : VectorL2 →L[ℝ] VectorL2 := column 0 + column 1

def correction : VectorL2 →L[ℝ] VectorL2 := (2 * Real.pi)⁻¹ • divergenceOperator

theorem norm_coordinate_le (i : Fin 2) : ‖coordinate i‖ ≤ 1 := by
  apply (norm_compLpL_le (coordinateDual i)).trans
  fin_cases i <;> simp [coordinateDual]

theorem norm_evaluation_le (i : Fin 2) : ‖evaluation i‖ ≤ 1 := by
  apply (norm_compLpL_le (ContinuousLinearMap.apply ℝ Plane (SmoothCanonicalRieszL2.basis i))).trans
  apply opNorm_le_bound _ zero_le_one
  intro A
  have hb : ‖SmoothCanonicalRieszL2.basis i‖ = 1 := by
    fin_cases i <;> simp [SmoothCanonicalRieszL2.basis]
  simpa only [ContinuousLinearMap.apply_apply, hb, mul_one, one_mul] using
    A.le_opNorm (SmoothCanonicalRieszL2.basis i)

theorem norm_column_le (i : Fin 2) : ‖column i‖ ≤ 8 * Real.pi := by
  calc
    _ ≤ ‖evaluation i‖ * (‖operator‖ * ‖coordinate i‖) :=
      ((evaluation i).opNorm_comp_le _).trans
        (mul_le_mul_of_nonneg_left (operator.opNorm_comp_le (coordinate i)) (norm_nonneg _))
    _ ≤ 1 * ((8 * Real.pi) * 1) :=
      mul_le_mul (norm_evaluation_le i)
        (mul_le_mul norm_operator_le (norm_coordinate_le i) (norm_nonneg _) (by positivity))
        (mul_nonneg (norm_nonneg operator) (norm_nonneg (coordinate i))) zero_le_one
    _ = _ := by ring

theorem norm_divergenceOperator_le : ‖divergenceOperator‖ ≤ 16 * Real.pi := by
  exact (_root_.norm_add_le (column 0) (column 1)).trans
    ((add_le_add (norm_column_le 0) (norm_column_le 1)).trans_eq (by ring))

theorem norm_correction_le : ‖correction‖ ≤ 8 := by
  have hc : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  calc
    _ ≤ ‖(2 * Real.pi)⁻¹‖ * ‖divergenceOperator‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ (2 * Real.pi)⁻¹ * (16 * Real.pi) := by
      rw [Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left norm_divergenceOperator_le hc
    _ = _ := by field_simp; ring

theorem norm_correction_apply_le (F : VectorL2) : ‖correction F‖ ≤ 8 * ‖F‖ :=
  (correction.le_opNorm F).trans (mul_le_mul_of_nonneg_right norm_correction_le (norm_nonneg _))

def applyFunction {F : Plane → Plane} (hF : MemLp F 2 volume) : VectorL2 := correction (hF.toLp F)

theorem memLp_applyFunction {F : Plane → Plane} (hF : MemLp F 2 volume) :
    MemLp (applyFunction hF : Plane → Plane) 2 volume := Lp.memLp _

theorem norm_applyFunction_le {F : Plane → Plane} (hF : MemLp F 2 volume) :
    (eLpNorm (applyFunction hF : Plane → Plane) 2 volume).toReal ≤ 8 * (eLpNorm F 2 volume).toReal := by
  have hh := norm_correction_apply_le (hF.toLp F)
  rw [Lp.norm_toLp] at hh
  simpa only [CanonicalDivL2.applyFunction, Lp.norm_def] using hh

theorem coeFn_coordinate (i : Fin 2) (F : VectorL2) :
    (coordinate i F : Plane → ℝ) =ᵐ[volume] fun x => coordinateDual i (F x) :=
  (coordinateDual i).coeFn_compLpL F

theorem coeFn_column (i : Fin 2) (F : VectorL2) :
    (column i F : Plane → Plane) =ᵐ[volume]
      fun x => operator (coordinate i F) x (SmoothCanonicalRieszL2.basis i) :=
  (ContinuousLinearMap.apply ℝ Plane (SmoothCanonicalRieszL2.basis i)).coeFn_compLpL _

theorem coeFn_correction (F : VectorL2) :
    (correction F : Plane → Plane) =ᵐ[volume] fun x => (2 * Real.pi)⁻¹ •
      (operator (coordinate 0 F) x (1 : Plane) + operator (coordinate 1 F) x Complex.I) := by
  filter_upwards [Lp.coeFn_smul (2 * Real.pi)⁻¹ ((column 0 + column 1) F),
    Lp.coeFn_add (column 0 F) (column 1 F), coeFn_column 0 F, coeFn_column 1 F] with x hx hsum h0 h1
  change ((2 * Real.pi)⁻¹ • ((column 0 + column 1) F) : VectorL2) x = _
  rw [hx]
  change (2 * Real.pi)⁻¹ • ((column 0 F + column 1 F) : VectorL2) x = _
  rw [hsum]
  simp only [Pi.add_apply]
  rw [h0, h1]
  simp only [SmoothCanonicalRieszL2.basis_zero, SmoothCanonicalRieszL2.basis_one]

def component (F : Plane → Plane) (i : Fin 2) (x : Plane) : ℝ := coordinateDual i (F x)

def divergence (F : Plane → Plane) (x : Plane) : ℝ := PlanarDivCurl.divergenceMap (fderiv ℝ F x)

theorem contDiff_component {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (component F i) := (coordinateDual i).contDiff.comp hF

theorem hasCompactSupport_component {F : Plane → Plane} (hc : HasCompactSupport F) (i : Fin 2) :
    HasCompactSupport (component F i) := hc.comp_left (by simp only [map_zero])

theorem hasFDerivAt_component {F : Plane → Plane} {D : Plane →L[ℝ] Plane} {x : Plane}
    (hF : HasFDerivAt F D x) (i : Fin 2) :
    HasFDerivAt (component F i) ((coordinateDual i).comp D) x :=
  (coordinateDual i).hasFDerivAt.comp x hF

theorem divergence_eq_directional {F : Plane → Plane} {x : Plane} (hF : DifferentiableAt ℝ F x) :
    divergence F x = RegularizedKernel.directionalKernel (component F 0) 1 x +
      RegularizedKernel.directionalKernel (component F 1) Complex.I x := by
  unfold RegularizedKernel.directionalKernel
  rw [(hasFDerivAt_component hF.hasFDerivAt 0).fderiv, (hasFDerivAt_component hF.hasFDerivAt 1).fderiv]
  simp [divergence, PlanarDivCurl.divergenceMap, coordinateDual]

theorem coordinate_toLp {F : Plane → Plane} (hF : MemLp F 2 volume) (i : Fin 2)
    (hFi : MemLp (component F i) 2 volume) :
    coordinate i (hF.toLp F) = hFi.toLp (component F i) := by
  apply Lp.ext
  filter_upwards [coeFn_coordinate i (hF.toLp F), hF.coeFn_toLp, hFi.coeFn_toLp] with x hx hF hFi
  rw [hx, hF, hFi]
  rfl

theorem canonical_divergence_eq {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (x : Plane) :
    canonicalVelocity (divergence F) x =
      fderiv ℝ (canonicalVelocity (component F 0)) x (1 : Plane) +
        fderiv ℝ (canonicalVelocity (component F 1)) x Complex.I := by
  have h0 := contDiff_component hF 0
  have h1 := contDiff_component hF 1
  have hc0 := hasCompactSupport_component hc 0
  have hc1 := hasCompactSupport_component hc 1
  have hD0 : ContDiff ℝ (⊤ : ℕ∞) (RegularizedKernel.directionalKernel (component F 0) 1) :=
    ConvolutionDirectionalDerivative.contDiff_directionalKernel h0 (1 : Plane)
  have hD1 : ContDiff ℝ (⊤ : ℕ∞) (RegularizedKernel.directionalKernel (component F 1) Complex.I) :=
    ConvolutionDirectionalDerivative.contDiff_directionalKernel h1 Complex.I
  have hcD0 := RegularizedKernel.hasCompactSupport_directionalKernel hc0 (1 : Plane)
  have hcD1 := RegularizedKernel.hasCompactSupport_directionalKernel hc1 Complex.I
  have hi0 := RegularizedKernel.integrable_integrand hD0 hcD0 x
  have hi1 := RegularizedKernel.integrable_integrand hD1 hcD1 x
  have he : divergence F = fun y => RegularizedKernel.directionalKernel (component F 0) 1 y +
      RegularizedKernel.directionalKernel (component F 1) Complex.I y :=
    funext fun y => divergence_eq_directional ((hF.differentiable (by simp)) y)
  rw [he]
  change (∫ y : Plane, (_ + _) • kernel (x - y)) = _
  simp_rw [add_smul]
  rw [integral_add hi0 hi1]
  rw [show fderiv ℝ (canonicalVelocity (component F 0)) x = RegularizedKernel.gradient (component F 0) x from
      (RegularizedKernel.hasFDerivAt_regularized h0 hc0 x).fderiv,
    show fderiv ℝ (canonicalVelocity (component F 1)) x = RegularizedKernel.gradient (component F 1) x from
      (RegularizedKernel.hasFDerivAt_regularized h1 hc1 x).fderiv,
    RegularizedKernel.gradient_apply_eq_canonicalVelocity h0 hc0,
    RegularizedKernel.gradient_apply_eq_canonicalVelocity h1 hc1]
  rfl

theorem applyFunction_smooth_ae {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) :
    (applyFunction (hF.continuous.memLp_of_hasCompactSupport hc : MemLp F 2 volume) : Plane → Plane) =ᵐ[volume]
      fun x => (2 * Real.pi)⁻¹ • canonicalVelocity (divergence F) x := by
  let hF2 : MemLp F 2 volume := hF.continuous.memLp_of_hasCompactSupport hc
  have h0 := contDiff_component hF 0
  have h1 := contDiff_component hF 1
  have hc0 := hasCompactSupport_component hc 0
  have hc1 := hasCompactSupport_component hc 1
  have he0 := coordinate_toLp hF2 0 (h0.continuous.memLp_of_hasCompactSupport hc0)
  have he1 := coordinate_toLp hF2 1 (h1.continuous.memLp_of_hasCompactSupport hc1)
  have he := coeFn_correction (hF2.toLp F)
  rw [he0, he1] at he
  filter_upwards [he, RieszGradientL2.applyFunction_smooth_ae h0 hc0,
    RieszGradientL2.applyFunction_smooth_ae h1 hc1] with x hx hJ0 hJ1
  change correction (hF2.toLp F) x = _
  rw [hx, canonical_divergence_eq hF hc x]
  change operator ((h0.continuous.memLp_of_hasCompactSupport hc0 : MemLp (component F 0) 2 volume).toLp
    (component F 0)) x = _ at hJ0
  change operator ((h1.continuous.memLp_of_hasCompactSupport hc1 : MemLp (component F 1) 2 volume).toLp
    (component F 1)) x = _ at hJ1
  rw [hJ0, hJ1]

def smoothField (F : Plane → Plane) (x : Plane) : Plane :=
  (2 * Real.pi)⁻¹ • canonicalVelocity (divergence F) x

theorem contDiff_divergence {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (divergence F) :=
  PlanarDivCurl.divergenceMap.contDiff.comp ((contDiff_infty_iff_fderiv.mp hF).2)

theorem hasCompactSupport_divergence {F : Plane → Plane} (hc : HasCompactSupport F) :
    HasCompactSupport (divergence F) := (hc.fderiv ℝ).comp_left (by simp only [map_zero])

theorem integrable_smoothField_integrand {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (x : Plane) :
    Integrable (fun y : Plane => divergence F y • kernel (x - y)) volume :=
  RegularizedKernel.integrable_integrand (contDiff_divergence hF) (hasCompactSupport_divergence hc) x

theorem memLp_and_norm_smoothField {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) :
    MemLp (smoothField F) 2 volume ∧
      (eLpNorm (smoothField F) 2 volume).toReal ≤ 8 * (eLpNorm F 2 volume).toReal := by
  let hF2 : MemLp F 2 volume := hF.continuous.memLp_of_hasCompactSupport hc
  have he := applyFunction_smooth_ae hF hc
  refine ⟨(memLp_applyFunction hF2).ae_eq he, ?_⟩
  change (eLpNorm (fun x => (2 * Real.pi)⁻¹ • canonicalVelocity (divergence F) x) 2 volume).toReal ≤ _
  rw [← eLpNorm_congr_ae he]
  exact norm_applyFunction_le hF2

theorem contDiff_smoothField {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) : ContDiff ℝ (⊤ : ℕ∞) (smoothField F) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x => (2 * Real.pi)⁻¹ • RegularizedKernel.regularized (divergence F) x)
  exact (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Plane => (2 * Real.pi)⁻¹)).smul
    (RegularizedKernel.contDiff_regularized (contDiff_divergence hF) (hasCompactSupport_divergence hc))

theorem curl_smoothField {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (x : Plane) :
    PlanarConvection.curlMap (fderiv ℝ (smoothField F) x) = divergence F x := by
  have hd := (RegularizedKernel.hasFDerivAt_regularized
    (contDiff_divergence hF) (hasCompactSupport_divergence hc) x).const_smul (2 * Real.pi)⁻¹
  change HasFDerivAt (smoothField F) ((2 * Real.pi)⁻¹ • RegularizedKernel.gradient (divergence F) x) x at hd
  rw [hd.fderiv, map_smul, SmoothCanonicalDivCurl.curl_gradient_eq_vorticity
    (contDiff_divergence hF) (hasCompactSupport_divergence hc), smul_eq_mul]
  field_simp

theorem divergence_smoothField {F : Plane → Plane} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hc : HasCompactSupport F) (x : Plane) : divergence (smoothField F) x = 0 := by
  have hd := (RegularizedKernel.hasFDerivAt_regularized
    (contDiff_divergence hF) (hasCompactSupport_divergence hc) x).const_smul (2 * Real.pi)⁻¹
  change HasFDerivAt (smoothField F) ((2 * Real.pi)⁻¹ • RegularizedKernel.gradient (divergence F) x) x at hd
  unfold divergence
  rw [hd.fderiv, map_smul, PlanarDivCurl.divergenceMap_apply,
    RegularizedKernel.trace_gradient_eq_zero (contDiff_divergence hF) (hasCompactSupport_divergence hc), smul_zero]

def weightedCorrection {ζ : Plane → ℝ} {w : Plane → Plane}
    (hζ : MemLp ζ ⊤ volume) (hw : MemLp w 2 volume) : VectorL2 := applyFunction (hw.smul hζ)

theorem weighted_correction_bound {ζ : Plane → ℝ} {w : Plane → Plane}
    (hζ : MemLp ζ ⊤ volume) (hw : MemLp w 2 volume) :
    MemLp (weightedCorrection hζ hw : Plane → Plane) 2 volume ∧
      (eLpNorm (weightedCorrection hζ hw : Plane → Plane) 2 volume).toReal ≤
        8 * (eLpNorm ζ ⊤ volume).toReal * (eLpNorm w 2 volume).toReal := by
  have hp : MemLp (ζ • w) 2 volume := hw.smul hζ
  have he := eLpNorm_smul_le_mul_eLpNorm (p := ⊤) (q := 2) (r := 2)
    hw.aestronglyMeasurable hζ.aestronglyMeasurable
  have hre := ENNReal.toReal_mono (ENNReal.mul_ne_top hζ.eLpNorm_ne_top hw.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul] at hre
  refine ⟨Lp.memLp _, ?_⟩
  change (eLpNorm (applyFunction hp : Plane → Plane) 2 volume).toReal ≤ _
  calc
    _ ≤ 8 * (eLpNorm (ζ • w) 2 volume).toReal := norm_applyFunction_le hp
    _ ≤ 8 * ((eLpNorm ζ ⊤ volume).toReal * (eLpNorm w 2 volume).toReal) :=
      mul_le_mul_of_nonneg_left hre (by norm_num)
    _ = _ := by ring

def exteriorCurl (V : Plane → Plane) (x : Plane) : ℝ := PlanarConvection.curlMap (fderiv ℝ V x)

theorem contDiff_exteriorCurl {V : Plane → Plane} (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) (exteriorCurl V) :=
  PlanarConvection.curlMap.contDiff.comp ((contDiff_infty_iff_fderiv.mp hV).2)

theorem hasCompactSupport_exteriorCurl {V : Plane → Plane} (hc : HasCompactSupport V) :
    HasCompactSupport (exteriorCurl V) := (hc.fderiv ℝ).comp_left (by simp only [map_zero])

theorem memLp_top_exteriorCurl {V : Plane → Plane} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hc : HasCompactSupport V) : MemLp (exteriorCurl V) ⊤ volume :=
  (contDiff_exteriorCurl hV).continuous.memLp_of_hasCompactSupport (hasCompactSupport_exteriorCurl hc)

theorem cutoff_exterior_correction_bound {V : Plane → Plane} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hc : HasCompactSupport V) {w : Plane → Plane} (hw : MemLp w 2 volume) :
    MemLp (weightedCorrection (memLp_top_exteriorCurl hV hc) hw : Plane → Plane) 2 volume ∧
      (eLpNorm (weightedCorrection (memLp_top_exteriorCurl hV hc) hw : Plane → Plane) 2 volume).toReal ≤
        8 * (eLpNorm (exteriorCurl V) ⊤ volume).toReal * (eLpNorm w 2 volume).toReal :=
  weighted_correction_bound _ hw

theorem cutoff_exterior_curl {V : Plane → Plane} (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hc : HasCompactSupport V) {w : Plane → Plane} (hw : ContDiff ℝ (⊤ : ℕ∞) w) (x : Plane) :
    PlanarConvection.curlMap (fderiv ℝ (smoothField ((exteriorCurl V) • w)) x) =
      divergence ((exteriorCurl V) • w) x :=
  curl_smoothField ((contDiff_exteriorCurl hV).smul hw) (hasCompactSupport_exteriorCurl hc).smul_right x

end EulerLean.Euler.CanonicalDivL2
