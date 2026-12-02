import EulerLean.Patch.AdaptedPhysicalRate
import EulerLean.Patch.AdaptedMomentTransport

/-!
# Genuine parameter and material derivatives of the source radius

Source: PDF pp.79--80, the calculus prerequisite for (7.9). The radius
is the literal norm times the exponential of the unchanged correction.
Only first jets of the actual finite-dimensional parameter curve occur.
Radius differentiability is proved off the center; it is never asserted
at zero. The frozen Hamiltonian contribution is proved to vanish.
No radius ODE, support maximum or characteristic-growth law is assumed.
-/

noncomputable section
namespace EulerLean.Patch.SupportRadiusMaterialRate

open Set Filter MeasureTheory Euler AdaptedRadius AdaptedParameterScalar
  AdaptedRateDecomposition TransportMoment
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def inverseFramePoint (i : ι) (a : Parameters ι) (x : Plane) : Plane :=
  (CenteredRotatingDensity.coordinates (a.2.1 i) a.2.2.1).symm x

def parameterRadius (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ) (p : Parameters ι × Plane) : ℝ :=
  radius (regularStream ε i Ψ p.1) (p.1.2.1 i) p.1.2.2.1 (ε i) p.1.2.2.2 p.2

def physicalRadius (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ) (p : Parameters ι × Plane) : ℝ :=
  parameterRadius ε i Ψ (p.1, inverseFramePoint i p.1 p.2)

omit [DecidableEq ι] in
theorem contDiffAt_inverseFramePoint (i : ι) {p : Parameters ι × Plane} {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun q : Parameters ι × Plane => inverseFramePoint i q.1 q.2) p := by
  have hc : ContDiffAt ℝ n (fun q : Parameters ι × Plane => q.1.2.1 i) p :=
    (contDiffAt_apply ℝ Plane i _).comp p contDiffAt_fst.snd.fst
  have hθ : ContDiffAt ℝ n (fun q : Parameters ι × Plane => -q.1.2.2.1) p :=
    contDiffAt_fst.snd.snd.fst.neg
  have hr := (((Complex.ofRealCLM.contDiff.contDiffAt.comp p hθ).mul
    (contDiffAt_const (c := Complex.I))).cexp).mul (contDiffAt_snd.sub hc)
  convert! hr using 1
  funext q
  simp only [inverseFramePoint, AdaptedMomentTransport.coordinates_symm_eq_inverseRotation,
    rotation_apply, Circle.coe_exp, Function.comp_def, Complex.ofRealCLM_apply]

theorem contDiffAt_parameterRadius (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {p : Parameters ι × Plane} (hy : p.2 ≠ 0)
    (hx : ∀ j, j ≠ i → framePoint i p.1 p.2 ≠ p.1.2.1 j)
    (hb : ∀ j, j ≠ i → p.1.2.1 i ≠ p.1.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (p.1.1, framePoint i p.1 p.2))
    (hΨb : ContDiffAt ℝ 3 Ψ (p.1.1, p.1.2.1 i)) :
    ContDiffAt ℝ 1 (parameterRadius ε i Ψ) p := by
  have hn := (contDiffAt_norm ℝ hy : ContDiffAt ℝ 1 norm p.2).comp p contDiffAt_snd
  exact hn.mul (contDiffAt_parameterCorrection ε i hx hb hΨx hΨb).exp

theorem contDiffAt_physicalRadius (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {p : Parameters ι × Plane} (hy : p.2 ≠ p.1.2.1 i)
    (hx : ∀ j, j ≠ i → p.2 ≠ p.1.2.1 j)
    (hb : ∀ j, j ≠ i → p.1.2.1 i ≠ p.1.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (p.1.1, p.2))
    (hΨb : ContDiffAt ℝ 3 Ψ (p.1.1, p.1.2.1 i)) :
    ContDiffAt ℝ 1 (physicalRadius ε i Ψ) p := by
  let y := inverseFramePoint i p.1 p.2
  have hback : framePoint i p.1 y = p.2 := Homeomorph.apply_symm_apply _ _
  have hy0 : y ≠ 0 := by
    apply norm_ne_zero_iff.mp
    simpa only [y, inverseFramePoint, CenteredRotatingDensity.norm_coordinates_symm] using
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
  have hreg := contDiffAt_parameterRadius ε i (p := (p.1, y)) hy0
    (by simpa only [hback] using hx) hb (by simpa only [hback] using hΨx) hΨb
  exact hreg.comp p (f := fun q : Parameters ι × Plane => (q.1, inverseFramePoint i q.1 q.2))
    (contDiffAt_fst.prodMk (contDiffAt_inverseFramePoint i))

theorem physicalRadius_framePoint (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ)
    (a : Parameters ι) (y : Plane) :
    physicalRadius ε i Ψ (a, framePoint i a y) = parameterRadius ε i Ψ (a, y) := by
  simp only [physicalRadius, inverseFramePoint, framePoint, Homeomorph.symm_apply_apply]

/-- A genuine physical characteristic jet gives the actual radius
derivative through the proved local C1 scalar. This is a chain-rule
conclusion, not an assumed scalar evolution equation. -/
theorem hasDerivAt_physicalRadius (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι}
    {γ : ℝ → Plane} {v : Plane} {t : ℝ} (ha : HasDerivAt a a' t) (hγ : HasDerivAt γ v t)
    (hy : γ t ≠ (a t).2.1 i) (hx : ∀ j, j ≠ i → γ t ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, γ t))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) :
    HasDerivAt (fun s => physicalRadius ε i Ψ (a s, γ s))
      (fderiv ℝ (physicalRadius ε i Ψ) (a t, γ t) (a', v)) t :=
  ((contDiffAt_physicalRadius ε i hy hx hb hΨx hΨb).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
    t (ha.prodMk hγ)

/-- Actual fixed-y temporal derivative of the radius. The rate is the
derivative of the LITERAL correction, rather than a selected field. -/
theorem hasDerivAt_parameterRadius (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) :
    HasDerivAt (fun s => parameterRadius ε i Ψ (a s, y))
      (parameterRadius ε i Ψ (a t, y) * deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t) t := by
  have hq := hasDerivAt_parameterCorrection ε i ha hx hb hΨx hΨb
  have hd := hq.exp.const_mul ‖y‖
  convert! hd using 1
  dsimp only [parameterRadius, radius, parameterCorrection]
  ring

/-- The true spatial derivative equals the physical derivative on the
rotated spatial direction, without differentiating the norm at zero. -/
theorem fderiv_parameterRadius_apply (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : Parameters ι} {y : Plane} (hy : y ≠ 0)
    (hx : ∀ j, j ≠ i → framePoint i a y ≠ a.2.1 j)
    (hb : ∀ j, j ≠ i → a.2.1 i ≠ a.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (a.1, framePoint i a y))
    (hΨb : ContDiffAt ℝ 3 Ψ (a.1, a.2.1 i)) (v : Plane) :
    fderiv ℝ (fun z => parameterRadius ε i Ψ (a, z)) y v =
      fderiv ℝ (physicalRadius ε i Ψ) (a, framePoint i a y) (0, rotation (Circle.exp a.2.2.1) v) := by
  have hoff : framePoint i a y ≠ a.2.1 i := sub_ne_zero.mp (norm_pos_iff.mp (by
    simpa only [framePoint, CenteredRotatingDensity.norm_coordinates_sub] using norm_pos_iff.mpr hy))
  have hs := ((contDiffAt_physicalRadius ε i (p := (a, framePoint i a y)) hoff hx hb hΨx hΨb).differentiableAt
    (by norm_num)).hasFDerivAt
  have hf : HasFDerivAt (fun z => framePoint i a z)
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap y := by
    convert! (hasFDerivAt_const (a.2.1 i) y).add
      (rotation (Circle.exp a.2.2.1)).toContinuousLinearMap.hasFDerivAt using 1
    simp only [zero_add]
  have hd := hs.comp y ((hasFDerivAt_const a y).prodMk hf)
  have he : (fun z => parameterRadius ε i Ψ (a, z)) = fun z => physicalRadius ε i Ψ (a, framePoint i a z) :=
    funext fun z => (physicalRadius_framePoint ε i Ψ a z).symm
  rw [he]
  change fderiv ℝ (physicalRadius ε i Ψ ∘ fun z => (a, framePoint i a z)) y v = _
  rw [hd.fderiv]
  rfl

/-- The actual physical material derivative of rho, from a genuine
first parameter jet and the original inverse moving coordinates. -/
theorem material_chain (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t) (hy : y ≠ 0)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) (v : Plane) :
    fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) (a', v) =
      parameterRadius ε i Ψ (a t, y) * deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t +
      fderiv ℝ (fun z => parameterRadius ε i Ψ (a t, z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm
          (v - (a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)))) := by
  let w := a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)
  have hoff : framePoint i (a t) y ≠ (a t).2.1 i := sub_ne_zero.mp (norm_pos_iff.mp (by
    simpa only [framePoint, CenteredRotatingDensity.norm_coordinates_sub] using norm_pos_iff.mpr hy))
  have hs := ((contDiffAt_physicalRadius ε i (p := (a t, framePoint i (a t) y)) hoff hx hb hΨx hΨb).differentiableAt
    (by norm_num)).hasFDerivAt
  have hpath : HasDerivAt (fun s => (a s, framePoint i (a s) y)) (a', w) t :=
    ha.prodMk (hasDerivAt_framePoint i ha y)
  have ht0 := hs.comp_hasDerivAt t hpath
  have ht : HasDerivAt (fun s => parameterRadius ε i Ψ (a s, y))
      (fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) (a', w)) t := by
    convert! ht0 using 1
    exact funext fun s => (physicalRadius_framePoint ε i Ψ (a s) y).symm
  have htime := ht.unique (hasDerivAt_parameterRadius ε i ha hx hb hΨx hΨb)
  rw [fderiv_parameterRadius_apply ε i hy hx hb hΨx hΨb,
    LinearIsometryEquiv.apply_symm_apply, ← htime, ← map_add]
  congr 1
  simp only [Prod.mk_add_mk, add_zero]
  congr 1
  dsimp only [w]
  abel

theorem material_chain_source_angle (ε : ι → ℝ) (i : ι)
    {Ψ : ℝ × Plane → ℝ} {a : ℝ → Parameters ι} {a' : Parameters ι} {t : ℝ} {y : Plane}
    (ha : HasDerivAt a a' t) (hy : y ≠ 0) (hθ : a'.2.2.1 = (a t).2.2.2)
    (hx : ∀ j, j ≠ i → framePoint i (a t) y ≠ (a t).2.1 j)
    (hb : ∀ j, j ≠ i → (a t).2.1 i ≠ (a t).2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ ((a t).1, framePoint i (a t) y))
    (hΨb : ContDiffAt ℝ 3 Ψ ((a t).1, (a t).2.1 i)) (v : Plane) :
    fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y) (a', v) =
      parameterRadius ε i Ψ (a t, y) * deriv (fun s => parameterCorrection ε i Ψ (a s, y)) t +
      fderiv ℝ (fun z => parameterRadius ε i Ψ (a t, z)) y
        ((rotation (Circle.exp (a t).2.2.1)).symm (v - a'.2.1 i) - (a t).2.2.2 • perp y) := by
  rw [material_chain ε i ha hy hx hb hΨx hΨb v]
  congr 2
  rw [show v - (a'.2.1 i + a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y)) =
      (v - a'.2.1 i) - a'.2.2.1 • perp (rotation (Circle.exp (a t).2.2.1) y) by abel,
    map_sub, map_smul, AdaptedRadius.perp_rotation, LinearIsometryEquiv.symm_apply_apply, hθ]

/-- Actual Hamiltonian tangency of rho off zero follows from the
genuine logarithmic Hamiltonian identity and the exponential chain rule. -/
theorem radius_tangent {P : Plane → ℝ} {b y : Plane} {θ ε Ω : ℝ}
    (hy : y ≠ 0) (hε : ε ≠ 0)
    (hP : DifferentiableAt ℝ P (b + rotation (Circle.exp θ) y)) :
    fderiv ℝ (radius P b θ ε Ω) y (frozenField P b θ ε Ω y) = 0 := by
  have hlog : DifferentiableAt ℝ (logRadius P b θ ε Ω) y :=
    (hasFDerivAt_G0 hy).differentiableAt.add (hasFDerivAt_correction hP).differentiableAt
  have heq : radius P b θ ε Ω =ᶠ[𝓝 y] (fun z => Real.exp (logRadius P b θ ε Ω z)) := by
    filter_upwards [eventually_ne_nhds hy] with z hz
    rw [← log_radius hz, Real.exp_log (radius_pos hz)]
  have hd := hlog.hasFDerivAt.exp.congr_of_eventuallyEq heq
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, logRadius_tangent hy hε hP, mul_zero]

/-- Actual selected-jet radius decomposition for the SAME physical
field, transported centroids and centered rotating density. The frozen
part vanishes by proved tangency; no radius evolution law is assumed. -/
theorem material_rate_decomposition (ε : ι → ℝ) (μ : ι → ℝ → Plane → ℝ)
    (u : ℝ → Plane → Plane) (i : ι) {Ψ : ℝ × Plane → ℝ} {θ Ω : ℝ → ℝ} {t : ℝ} {y : Plane}
    (hbJet : ∀ j, HasDerivAt (centroid (μ j)) (deriv (centroid (μ j)) t) t)
    (hθ : HasDerivAt θ (Ω t) t) (hΩ : HasDerivAt Ω (deriv Ω t) t)
    (hy : y ≠ 0) (hε : ε i ≠ 0) (h1 : MemLp (μ i t) 1 volume) (hTop : MemLp (μ i t) ⊤ volume)
    (hb : ∀ j, j ≠ i → centroid (μ i) t ≠ centroid (μ j) t)
    (hx : ∀ j, j ≠ i →
      CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y ≠ centroid (μ j) t)
    (hΨb : ContDiffAt ℝ 3 Ψ (t, centroid (μ i) t))
    (hΨx : ContDiffAt ℝ 3 Ψ (t, CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y))
    (hstreamb : perp (gradient (fun x => Ψ (t, x)) (centroid (μ i) t)) =
      PointwiseClusterReplacement.exteriorVelocity ε μ u t (centroid (μ i) t))
    (hstreamx : perp (gradient (fun x => Ψ (t, x))
        (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y)) =
      PointwiseClusterReplacement.exteriorVelocity ε μ u t
        (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y)) :
    let b := fun j => centroid (μ j)
    let a := parameterPath b θ Ω
    let F := fun z => parameterRadius ε i Ψ (a t, z)
    fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y)
        (deriv a t, u t (framePoint i (a t) y)) =
      fderiv ℝ F y (ε i • (canonicalVelocity (CenteredRotatingDensity.density (μ i t) (b i t) (θ t)) y - kernel y)) +
      F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t +
      fderiv ℝ F y (IntervalClusterRemainder.rotatedRemainder ε μ u i t (θ t) y) := by
  let b := fun j => centroid (μ j)
  let a := parameterPath b θ Ω
  let F := fun z => parameterRadius ε i Ψ (a t, z)
  have ha : HasDerivAt a (1, fun j => deriv (centroid (μ j)) t, Ω t, deriv Ω t) t :=
    hasDerivAt_parameterPath (b := b) (θ := θ) (Ω := Ω) hbJet hθ hΩ
  have hchain := material_chain_source_angle ε i (a := a) (Ψ := Ψ) (t := t) (y := y) ha hy rfl hx hb hΨx hΨb
    (u t (framePoint i (a t) y))
  have hΨbSlice : DifferentiableAt ℝ (fun x => Ψ (t, x)) (b i t) :=
    (hΨb.comp (b i t) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hΨxSlice : DifferentiableAt ℝ (fun x => Ψ (t, x)) (framePoint i (a t) y) :=
    (hΨx.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hsplit := AdaptedPhysicalRate.rotated_velocity_decomposition ε μ u i t (θ t) (Ω t)
    (Ψ := fun x => Ψ (t, x)) (y := y)
    h1 hTop hb hx hΨbSlice hΨxSlice hstreamb hstreamx
  have hreg : ContDiffAt ℝ 3 (regularStream ε i Ψ (a t)) (framePoint i (a t) y) :=
    (contDiffAt_regularStream ε i (p := (a t, framePoint i (a t) y)) hx hΨx).comp _
      (contDiffAt_const.prodMk contDiffAt_id)
  have htangent : fderiv ℝ F y
      (frozenField (regularPointStream ε (fun j => b j t) i (fun x => Ψ (t, x)))
        (b i t) (θ t) (ε i) (Ω t) y) = 0 :=
    radius_tangent (P := regularStream ε i Ψ (a t)) (b := b i t) (θ := θ t) (ε := ε i) (Ω := Ω t)
      hy hε (hreg.differentiableAt (by norm_num))
  change fderiv ℝ (physicalRadius ε i Ψ) (a t, framePoint i (a t) y)
    (deriv a t, u t (framePoint i (a t) y)) = _
  rw [ha.deriv, hchain]
  change F y * deriv (fun s => AdaptedTotalTimeBounds.totalCorrection ε b θ Ω Ψ i s y) t +
    fderiv ℝ F y ((rotation (Circle.exp (θ t))).symm
      (u t (CenteredRotatingDensity.coordinates (centroid (μ i) t) (θ t) y) - deriv (centroid (μ i)) t) - Ω t • perp y) = _
  rw [hsplit, map_add, map_add, htangent, zero_add]
  ring

end EulerLean.Patch.SupportRadiusMaterialRate
