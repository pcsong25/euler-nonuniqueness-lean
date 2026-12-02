import EulerLean.Patch.AdaptedTimeDerivative
import EulerLean.Foundation.MaterialDirectionSpatialDerivative

/-!
# The ORIGINAL rotating-stream time derivative with only actual C1 data

Source PDF p.78, equation (7.5) and its exact material remainder. Actual
centroid/angle/Omega first derivatives, C1 of the original scalar and its
ACTUAL spatial gradient give the literal time derivative. The proved
frozen-direction mixed derivative identifies the spatial derivative of
its genuine material scalar before any centered-remainder cancellation.

The original correctionRate, full angular term, minus Omega-prime/2,
fixed circulation denominator and theta-prime=Omega equation are retained.
The even-power derivative holds at the origin as well. No pure second or
third time derivative, joint time C2/infinity, assumed material identity,
quantitative time bound or transported moment equation is supplied.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedTimeDerivativeC1
open Set Filter AdaptedRadius AdaptedTimeDerivative
open scoped Topology

theorem hasDerivAt_timeCorrection_raw {P : SpaceTime → ℝ}
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hPb : DifferentiableAt ℝ P (t,b t)) (hDPb : DifferentiableAt ℝ (Dx P) (t,b t))
    (hPx : DifferentiableAt ℝ P (t,b t+rotation (Circle.exp (θ t)) y)) :
    HasDerivAt (fun s => timeCorrection P b θ Ω ε s y)
      ((fderiv ℝ P (t,b t+rotation (Circle.exp (θ t)) y)
          (1,b'+θ' • perp (rotation (Circle.exp (θ t)) y))-
        fderiv ℝ P (t,b t) (1,b')-
        fderiv ℝ (Dx P) (t,b t) (1,b') (rotation (Circle.exp (θ t)) y)-
        Dx P (t,b t) (θ' • perp (rotation (Circle.exp (θ t)) y))-
        Ω'/2*‖y‖^2)/ε) t := by
  have hw := hasDerivAt_rotation hθ y
  have hbase := (hasDerivAt_id t).prodMk hb
  have hfar := (hasDerivAt_id t).prodMk (hb.add hw)
  have hPbase := hPb.hasFDerivAt.comp_hasDerivAt t hbase
  have hPfar := hPx.hasFDerivAt.comp_hasDerivAt t hfar
  have hG := hDPb.hasFDerivAt.comp_hasDerivAt t hbase
  have hpair := hG.clm_apply hw
  have hd := (((hPfar.sub hPbase).sub hpair).sub (hΩ.mul_const (‖y‖^2/2))).div_const ε
  convert! hd using 1
  · funext s
    simp only [timeCorrection,correction,rotatedStream,centeredStream,Dx,
      Function.comp_def,Pi.sub_apply,Pi.add_apply,id_eq,div_eq_mul_inv]
    ring
  · dsimp only [ContinuousLinearMap.comp_apply,Function.comp_apply,id_eq,Pi.add_apply]
    ring

theorem hasDerivAt_timeCorrection {S : Set SpaceTime} (hS : IsOpen S)
    {P : SpaceTime → ℝ} (hP : ContDiffOn ℝ 1 P S) (hD : ContDiffOn ℝ 1 (Dx P) S)
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hbase : (t,b t) ∈ S) (hfar : (t,b t+rotation (Circle.exp (θ t)) y) ∈ S) :
    HasDerivAt (fun s => timeCorrection P b θ Ω ε s y)
      (correctionRate P (b t) (θ t) ε Ω' θ' t b' y) t := by
  have hPb := (hP.contDiffAt (hS.mem_nhds hbase)).differentiableAt (by norm_num)
  have hPx := (hP.contDiffAt (hS.mem_nhds hfar)).differentiableAt (by norm_num)
  have hDPb := (hD.contDiffAt (hS.mem_nhds hbase)).differentiableAt (by norm_num)
  apply (hasDerivAt_timeCorrection_raw hb hθ hΩ hPb hDPb hPx).congr_deriv
  have hDx := Dx_eq_spatialRestrict hPx
  have hslice : DifferentiableAt ℝ (fun x : Plane => P (t,x))
      (b t+rotation (Circle.exp (θ t)) y) :=
    hPx.comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  have hcent := (hasFDerivAt_centeredStream hslice).fderiv
  have hMat := MaterialDirectionSpatialDerivative.hasFDerivAt_material hS hP hD hbase b'
  change HasFDerivAt (materialScalar P t b') (fderiv ℝ (Dx P) (t,b t) (1,b')) (b t) at hMat
  unfold correctionRate
  rw [hcent]
  unfold centeredStream
  rw [hMat.fderiv]
  have hdir : ((1 : ℝ),b'+θ' • perp (rotation (Circle.exp (θ t)) y))=
      (1,b')+(0,θ' • perp (rotation (Circle.exp (θ t)) y)) := by simp
  rw [hdir,map_add]
  have he : fderiv ℝ P (t,b t+rotation (Circle.exp (θ t)) y)
      (0,θ' • perp (rotation (Circle.exp (θ t)) y))=
      Dx P (t,b t+rotation (Circle.exp (θ t)) y)
        (θ' • perp (rotation (Circle.exp (θ t)) y)) := by rw [hDx];rfl
  rw [he]
  simp only [Dx,sub_apply,map_smul,smul_eq_mul,materialScalar]
  ring

theorem hasDerivAt_timeCorrection_source_angle {S : Set SpaceTime} (hS : IsOpen S)
    {P : SpaceTime → ℝ} (hP : ContDiffOn ℝ 1 P S) (hD : ContDiffOn ℝ 1 (Dx P) S)
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω Ω' t)
    (hbase : (t,b t) ∈ S) (hfar : (t,b t+rotation (Circle.exp (θ t)) y) ∈ S) :
    HasDerivAt (fun s => timeCorrection P b θ Ω ε s y)
      (correctionRate P (b t) (θ t) ε Ω' (Ω t) t b' y) t :=
  hasDerivAt_timeCorrection hS hP hD hb hθ hΩ hbase hfar

theorem hasDerivAt_adaptedPower_time {S : Set SpaceTime} (hS : IsOpen S)
    {P : SpaceTime → ℝ} (hP : ContDiffOn ℝ 1 P S) (hD : ContDiffOn ℝ 1 (Dx P) S)
    {b : ℝ → Plane} {θ Ω : ℝ → ℝ} {t θ' Ω' ε : ℝ} {b' y : Plane}
    (hb : HasDerivAt b b' t) (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t)
    (hbase : (t,b t) ∈ S) (hfar : (t,b t+rotation (Circle.exp (θ t)) y) ∈ S) (k : ℕ) :
    HasDerivAt (fun s => adaptedPower (fun x => P (s,x)) (b s) (θ s) ε (Ω s) k y)
      (((2*k : ℕ) : ℝ)*adaptedPower (fun x => P (t,x)) (b t) (θ t) ε (Ω t) k y*
        correctionRate P (b t) (θ t) ε Ω' θ' t b' y) t := by
  have hq := hasDerivAt_timeCorrection (ε := ε) hS hP hD hb hθ hΩ hbase hfar
  have hd := ((hq.const_mul ((2*k : ℕ) : ℝ)).exp).const_mul ((‖y‖^2)^k)
  convert! hd using 1
  simp only [adaptedPower,timeCorrection]
  ring

end EulerLean.Patch.AdaptedTimeDerivativeC1
