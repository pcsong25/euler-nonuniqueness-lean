import EulerLean.Patch.AdaptedParameterScalar
import EulerLean.Patch.AdaptedTimeDerivative
import EulerLean.Patch.AdaptedTotalTimeBounds
import EulerLean.Patch.CanonicalRotatingDensity

/-!
# Actual parameter calculus for the moving adapted moment

Source: the moving coordinates and rate decomposition on PDF pp.78--79.
The logarithmic point stream is differentiated in its finite-dimensional
center parameters. Only genuine first derivatives of parameter paths are
used; no joint C2 time regularity of an AC moving point stream is imposed.
The time correction below is the literal correction, and its time rate
is its actual derivative. This module supplies pointwise calculus, not
the full weighted-integral decomposition or the source moment estimate.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedRateDecomposition

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar AdaptedTimeDerivative
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def framePoint (i : ι) (a : Parameters ι) (y : Plane) : Plane :=
  CenteredRotatingDensity.coordinates (a.2.1 i) a.2.2.1 y

def parameterCorrection (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (p : Parameters ι × Plane) : ℝ :=
  correction (regularStream ε i Ψ p.1) (p.1.2.1 i) p.1.2.2.1 (ε i) p.1.2.2.2 p.2

def parameterPower (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (p : Parameters ι × Plane) : ℝ :=
  adaptedPower (regularStream ε i Ψ p.1) (p.1.2.1 i) p.1.2.2.1 (ε i) p.1.2.2.2 12 p.2

omit [DecidableEq ι] in
theorem contDiffAt_framePoint (i : ι) {p : Parameters ι × Plane} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun q : Parameters ι × Plane => framePoint i q.1 q.2) p := by
  have hc : ContDiffAt ℝ n (fun q : Parameters ι × Plane => q.1.2.1 i) p :=
    (contDiffAt_apply ℝ Plane i _).comp p contDiffAt_fst.snd.fst
  have hθ : ContDiffAt ℝ n (fun q : Parameters ι × Plane => q.1.2.2.1) p :=
    contDiffAt_fst.snd.snd.fst
  have hr := (((Complex.ofRealCLM.contDiff.contDiffAt.comp p hθ).mul
    (contDiffAt_const (c := Complex.I))).cexp).mul contDiffAt_snd
  convert! hc.add hr using 1

/-- Joint C1 of the entire correction, including at the self center.
The actual parametric spatial derivative at the moving center is used. -/
theorem contDiffAt_parameterCorrection (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {p : Parameters ι × Plane}
    (hx : ∀ j, j ≠ i → framePoint i p.1 p.2 ≠ p.1.2.1 j)
    (hb : ∀ j, j ≠ i → p.1.2.1 i ≠ p.1.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (p.1.1, framePoint i p.1 p.2))
    (hΨb : ContDiffAt ℝ 3 Ψ (p.1.1, p.1.2.1 i)) :
    ContDiffAt ℝ 1 (parameterCorrection ε i Ψ) p := by
  have hc0 : ContDiffAt ℝ 1 (fun a : Parameters ι => a.2.1 i) p.1 :=
    (contDiffAt_apply ℝ Plane i _).comp p.1 contDiffAt_snd.fst
  have hc := hc0.comp p contDiffAt_fst
  have hpoint := contDiffAt_framePoint i (p := p) (n := 1)
  have hr : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      rotation (Circle.exp q.1.2.2.1) q.2) p := by
    convert! hpoint.sub hc using 1
    funext q
    simp only [framePoint, CenteredRotatingDensity.coordinates_apply, Function.comp_apply,
      add_sub_cancel_left]
  have hCP := contDiffAt_regularStream ε i (p := (p.1, p.1.2.1 i)) hb hΨb
  have hD : ContDiffAt ℝ 1 (fun a : Parameters ι =>
      fderiv ℝ (regularStream ε i Ψ a) (a.2.1 i)) p.1 :=
    hCP.fderiv hc0 (by norm_num)
  have hp : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      regularStream ε i Ψ q.1 (framePoint i q.1 q.2)) p :=
    ((contDiffAt_regularStream ε i hx hΨx).of_le (by norm_num)).comp p
      (f := fun q : Parameters ι × Plane => (q.1, framePoint i q.1 q.2))
      (contDiffAt_fst.prodMk hpoint)
  have hpb : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      regularStream ε i Ψ q.1 (q.1.2.1 i)) p :=
    (hCP.of_le (by norm_num)).comp p
      (f := fun q : Parameters ι × Plane => (q.1, q.1.2.1 i)) (contDiffAt_fst.prodMk hc)
  have hjet := (hD.comp p contDiffAt_fst).clm_apply hr
  have hΩ : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.2.2 / 2) p :=
    contDiffAt_fst.snd.snd.snd.div_const 2
  have hn : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => ‖q.2‖ ^ 2) p :=
    contDiffAt_snd.norm_sq ℝ
  exact (((hp.sub hpb).sub hjet).sub (hΩ.mul hn)).div_const (ε i)

theorem contDiffAt_parameterPower (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {p : Parameters ι × Plane}
    (hx : ∀ j, j ≠ i → framePoint i p.1 p.2 ≠ p.1.2.1 j)
    (hb : ∀ j, j ≠ i → p.1.2.1 i ≠ p.1.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (p.1.1, framePoint i p.1 p.2))
    (hΨb : ContDiffAt ℝ 3 Ψ (p.1.1, p.1.2.1 i)) :
    ContDiffAt ℝ 1 (parameterPower ε i Ψ) p := by
  exact ((contDiffAt_snd.norm_sq ℝ).pow 12).mul
    ((contDiffAt_const (c := (24 : ℝ))).mul
      (contDiffAt_parameterCorrection ε i hx hb hΨx hΨb)).exp

theorem scalar_framePoint (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) (y : Plane) :
    scalar ε i Ψ (a, framePoint i a y) = parameterPower ε i Ψ (a, y) := by
  have hr : rotation (Circle.exp (-a.2.2.1)) = (rotation (Circle.exp a.2.2.1)).symm := by
    simp only [rotation_symm, Circle.exp_neg]
  simp only [scalar, parameterPower, framePoint, CenteredRotatingDensity.coordinates_apply,
    add_sub_cancel_left, hr, LinearIsometryEquiv.symm_apply_apply]

/-- Genuine first derivatives of the parameter curve suffice to
differentiate the actual correction. The derivative here is not a
selected or assigned temporal field. -/
theorem hasDerivAt_parameterCorrection (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) :
    HasDerivAt (fun s => parameterCorrection ε i Ψ (a s, y))
      (deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t) t := by
  have hpath : HasDerivAt (fun s => (a s, y)) (a', 0) t := ha.prodMk (hasDerivAt_const t y)
  have hq : HasFDerivAt (parameterCorrection ε i Ψ)
      (fderiv ℝ (parameterCorrection ε i Ψ) (a t, y)) (a t, y) :=
    ((contDiffAt_parameterCorrection ε i (p := (a t, y)) hx hb hΨx hΨb).differentiableAt
      (by norm_num)).hasFDerivAt
  have hactual : HasDerivAt (fun s => parameterCorrection ε i Ψ (a s, y))
      (fderiv ℝ (parameterCorrection ε i Ψ) (a t, y) (a', 0)) t :=
    hq.comp_hasDerivAt (f := fun s => (a s, y)) t hpath
  exact hactual.differentiableAt.hasDerivAt

/-- The time rate of the genuine even power is 24 times that power
times the literal correction derivative, including y=0. -/
theorem hasDerivAt_parameterPower (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) :
    HasDerivAt (fun s => parameterPower ε i Ψ (a s, y))
      (24 * parameterPower ε i Ψ (a t, y) *
        deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t) t := by
  have hq := hasDerivAt_parameterCorrection ε i ha hx hb hΨx hΨb
  have hd := ((hq.const_mul 24).exp).const_mul ((‖y‖ ^ 2) ^ 12)
  convert! hd using 1
  norm_num only [parameterPower, adaptedPower, parameterCorrection, Nat.cast_mul, Nat.cast_ofNat]
  ring

omit [DecidableEq ι] in
/-- The actual forward-coordinate curve has the velocity obtained from
the genuine parameter jet; no center equation is needed for this chain rule. -/
theorem hasDerivAt_framePoint (i : ι) {a : ℝ → Parameters ι} {a' : Parameters ι}
    {t : ℝ} (ha : HasDerivAt a a' t) (y : Plane) :
    HasDerivAt (fun s => framePoint i (a s) y)
      (a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)) t := by
  have hb : HasDerivAt (fun s => (a s).2.1 i) (a'.2.1 i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Plane) i).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (a s).2.1) t ha.snd.fst
  exact hb.add (hasDerivAt_rotation ha.snd.snd.fst y)

/-- The spatial derivative is the actual scalar derivative restricted
to the rotated direction. This includes the origin. -/
theorem fderiv_parameterPower_apply (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : Parameters ι} {y : Plane}
    (hx : ∀ j, j ≠ i → framePoint i a y ≠ a.2.1 j)
    (hb : ∀ j, j ≠ i → a.2.1 i ≠ a.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (a.1, framePoint i a y))
    (hΨb : ContDiffAt ℝ 3 Ψ (a.1, a.2.1 i)) (v : Plane) :
    fderiv ℝ (fun z => parameterPower ε i Ψ (a, z)) y v =
      fderiv ℝ (scalar ε i Ψ) (a, framePoint i a y) (0, rotation (Circle.exp a.2.2.1) v) := by
  have hs : HasFDerivAt (scalar ε i Ψ)
      (fderiv ℝ (scalar ε i Ψ) (a, framePoint i a y)) (a, framePoint i a y) :=
    ((contDiffAt_scalar ε i (p := (a, framePoint i a y)) hx hb hΨx hΨb).differentiableAt
      (by norm_num)).hasFDerivAt
  have hf : HasFDerivAt (fun z => framePoint i a z)
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap y := by
    convert! (hasFDerivAt_const (a.2.1 i) y).add
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap.hasFDerivAt using 1
    simp only [zero_add]
  have hd := hs.comp y ((hasFDerivAt_const a y).prodMk hf)
  have he : (fun z => parameterPower ε i Ψ (a, z)) =
      (fun z => scalar ε i Ψ (a, framePoint i a z)) :=
    funext fun z => (scalar_framePoint ε i Ψ a z).symm
  rw [he]
  change fderiv ℝ (scalar ε i Ψ ∘ fun z => (a, framePoint i a z)) y v = _
  rw [hd.fderiv]
  rfl

/-- Exact actual material-rate chain rule. All moving-point time
regularity follows from the supplied genuine first parameter jet.
The temporal term is the derivative of the literal correction. -/
theorem material_chain (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) (v : Plane) :
    fderiv ℝ (scalar ε i Ψ) (a t, framePoint i (a t) y) (a', v) =
      24 * parameterPower ε i Ψ (a t, y) *
        deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t +
      fderiv ℝ (fun z => parameterPower ε i Ψ (a t, z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm
          (v - (a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)))) := by
  let w := a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)
  have hs : HasFDerivAt (scalar ε i Ψ)
      (fderiv ℝ (scalar ε i Ψ) (a t, framePoint i (a t) y)) (a t, framePoint i (a t) y) :=
    ((contDiffAt_scalar ε i (p := (a t, framePoint i (a t) y)) hx hb hΨx hΨb).differentiableAt
      (by norm_num)).hasFDerivAt
  have hpath : HasDerivAt (fun s => (a s, framePoint i (a s) y)) (a', w) t :=
    ha.prodMk (hasDerivAt_framePoint i ha y)
  have ht0 := hs.comp_hasDerivAt t hpath
  have ht : HasDerivAt (fun s => parameterPower ε i Ψ (a s, y))
      (fderiv ℝ (scalar ε i Ψ) (a t, framePoint i (a t) y) (a', w)) t := by
    convert! ht0 using 1
    exact funext fun s => (scalar_framePoint ε i Ψ (a s) y).symm
  have htime := ht.unique (hasDerivAt_parameterPower ε i ha hx hb hΨx hΨb)
  rw [fderiv_parameterPower_apply ε i (a := a t) hx hb hΨx hΨb,
    LinearIsometryEquiv.apply_symm_apply, ← htime]
  rw [← map_add]
  congr 1
  simp only [Prod.mk_add_mk, add_zero]
  congr 1
  dsimp only [w]
  abel

/-- At a genuine source angle jet theta'=Omega the rotated material
velocity has the exact subtraction used by the frozen source field. -/
theorem material_chain_source_angle (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t) (hθ : a'.2.2.1 = (a t).2.2.2)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) (v : Plane) :
    fderiv ℝ (scalar ε i Ψ) (a t, framePoint i (a t) y) (a', v) =
      24 * parameterPower ε i Ψ (a t, y) *
        deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t +
      fderiv ℝ (fun z => parameterPower ε i Ψ (a t, z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm (v - a'.2.1 i) - (a t).2.2.2 • perp y) := by
  rw [material_chain ε i ha hx hb hΨx hΨb v]
  congr 2
  rw [show v - (a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)) =
      (v - a'.2.1 i) - a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y) by abel,
    map_sub, map_smul, AdaptedRadius.perp_rotation, LinearIsometryEquiv.symm_apply_apply, hθ]

/-- The literal parameter correction specializes definitionally to the
actual correction already differentiated in the source time bounds. -/
theorem parameterCorrection_parameterPath (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ) (s : ℝ) (y : Plane) :
    parameterCorrection ε i Ψ (parameterPath b θ Ω s, y) =
      AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y := rfl

omit [DecidableEq ι] in
/-- Genuine center, angle and angular-speed jets reconstruct the
actual complete parameter jet. In particular AC paths may use this at
their common finite-dimensional almost-everywhere differentiability times. -/
theorem hasDerivAt_parameterPath {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    {b' : ι → Plane} {θ' Ω' t : ℝ}
    (hb : ∀ j, HasDerivAt (b j) (b' j) t)
    (hθ : HasDerivAt θ θ' t) (hΩ : HasDerivAt Ω Ω' t) :
    HasDerivAt (parameterPath b θ Ω) (1, b', θ', Ω') t :=
  (hasDerivAt_id t).prodMk ((hasDerivAt_pi.mpr hb).prodMk (hθ.prodMk hΩ))

end EulerLean.Patch.AdaptedRateDecomposition
