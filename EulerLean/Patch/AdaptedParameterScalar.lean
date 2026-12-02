import EulerLean.Patch.AdaptedRadius
import EulerLean.Patch.ParameterScalarTransport

/-!
# The actual adapted scalar as a finite-dimensional parameter function

Source: (7.5), PDF page 78. The literal definition retains time, ALL
centers, angle, Omega, the inverse rotation of the physical point and the
entire rotating-stream bracket divided by the actual circulation.
An exact inverse-rotation identity is proved before using its physical
formula for regularity. The even power is smooth at the patch center.
Parameter paths are genuinely AC; no centroid ODE or scalar transport
identity is supplied as a regularity oracle.
-/

noncomputable section
namespace EulerLean.Patch.AdaptedParameterScalar

open Set Filter MeasureTheory Euler AdaptedRadius TransportMoment
open scoped ENNReal Topology

abbrev Parameters (ι : Type*) := ℝ × (ι → Plane) × ℝ × ℝ

def regularStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ) (a : Parameters ι) (x : Plane) : ℝ :=
  regularPointStream ε a.2.1 i (fun z => Ψ (a.1, z)) x

/-- Literal source scalar in the physical variable x. -/
def scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ) (p : Parameters ι × Plane) : ℝ :=
  adaptedPower (regularStream ε i Ψ p.1) (p.1.2.1 i) p.1.2.2.1 (ε i) p.1.2.2.2 12
    (rotation (Circle.exp (-p.1.2.2.1)) (p.2 - p.1.2.1 i))

/-- The angle cancellation in PHYSICAL coordinates is a proved exact
identity, rather than a change of the source definition or frame. -/
theorem scalar_eq_physical {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) (Ψ : ℝ × Plane → ℝ) (p : Parameters ι × Plane) :
    scalar ε i Ψ p = (‖p.2 - p.1.2.1 i‖ ^ 2) ^ 12 *
      Real.exp (24 * ((regularStream ε i Ψ p.1 p.2 - regularStream ε i Ψ p.1 (p.1.2.1 i) -
        fderiv ℝ (regularStream ε i Ψ p.1) (p.1.2.1 i) (p.2 - p.1.2.1 i) -
          p.1.2.2.2 / 2 * ‖p.2 - p.1.2.1 i‖ ^ 2) / ε i)) := by
  have hrot : rotation (Circle.exp (-p.1.2.2.1)) = (rotation (Circle.exp p.1.2.2.1)).symm := by
    simp only [rotation_symm, Circle.exp_neg]
  simp only [scalar, adaptedPower, correction, rotatedStream, centeredStream, hrot,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel,
    Nat.cast_mul, Nat.cast_ofNat]
  norm_num

/-- Joint regularity of the genuine finite point/exterior stream. -/
theorem contDiffAt_regularStream {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {p : Parameters ι × Plane}
    (hsep : ∀ j, j ≠ i → p.2 ≠ p.1.2.1 j)
    (hΨ : ContDiffAt ℝ 3 Ψ (p.1.1, p.2)) :
    ContDiffAt ℝ 3 (Function.uncurry (regularStream ε i Ψ)) p := by
  have hc (j : ι) : ContDiffAt ℝ 3 (fun q : Parameters ι × Plane => q.1.2.1 j) p :=
    (contDiffAt_apply (𝕜 := ℝ) Plane j _).comp p contDiffAt_fst.snd.fst
  have ht : ContDiffAt ℝ 3 (fun q : Parameters ι × Plane => (q.1.1, q.2)) p :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  change ContDiffAt ℝ 3 (fun q : Parameters ι × Plane =>
    (∑ j ∈ Finset.univ.erase i, ε j * G0 (q.2 - q.1.2.1 j)) + Ψ (q.1.1, q.2)) p
  apply ContDiffAt.add _ (hΨ.comp p ht)
  apply ContDiffAt.sum
  intro j hj
  have hG : ContDiffAt ℝ 3 G0 (p.2 - p.1.2.1 j) :=
    (contDiffAt_G0 (sub_ne_zero.mpr (hsep j (Finset.mem_erase.mp hj).1))).of_le
      (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  exact contDiffAt_const.mul (hG.comp p (f := fun q : Parameters ι × Plane => q.2 - q.1.2.1 j)
    (contDiffAt_snd.sub (hc j)))

/-- The actual spatial derivative at the moving center is a jointly C1
parameter function by the primary PARAMETRIC fderiv theorem. All centers
are differentiated as parameters; no spatial-jet regularity is assumed. -/
theorem contDiffAt_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {p : Parameters ι × Plane}
    (hx : ∀ j, j ≠ i → p.2 ≠ p.1.2.1 j)
    (hb : ∀ j, j ≠ i → p.1.2.1 i ≠ p.1.2.1 j)
    (hΨx : ContDiffAt ℝ 3 Ψ (p.1.1, p.2))
    (hΨb : ContDiffAt ℝ 3 Ψ (p.1.1, p.1.2.1 i)) :
    ContDiffAt ℝ 1 (scalar ε i Ψ) p := by
  have hcenter : ContDiffAt ℝ 1 (fun a : Parameters ι => a.2.1 i) p.1 :=
    (contDiffAt_apply ℝ Plane i _).comp p.1 contDiffAt_snd.fst
  have hcenterP := contDiffAt_regularStream ε i (p := (p.1, p.1.2.1 i)) hb hΨb
  have hD : ContDiffAt ℝ 1 (fun a : Parameters ι => fderiv ℝ (regularStream ε i Ψ a) (a.2.1 i)) p.1 :=
    hcenterP.fderiv hcenter (by norm_num)
  have hc : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.1 i) p :=
    hcenter.comp p contDiffAt_fst
  have hz : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.2 - q.1.2.1 i) p :=
    contDiffAt_snd.sub hc
  have hp : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => regularStream ε i Ψ q.1 q.2) p :=
    (contDiffAt_regularStream ε i hx hΨx).of_le (by norm_num)
  have hpb : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => regularStream ε i Ψ q.1 (q.1.2.1 i)) p :=
    by
      have hCP : ContDiffAt ℝ 1 (Function.uncurry (regularStream ε i Ψ)) (p.1, p.1.2.1 i) :=
        hcenterP.of_le (by norm_num)
      exact hCP.comp p (f := fun q : Parameters ι × Plane => (q.1, q.1.2.1 i)) (contDiffAt_fst.prodMk hc)
  have hjet : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane =>
      fderiv ℝ (regularStream ε i Ψ q.1) (q.1.2.1 i) (q.2 - q.1.2.1 i)) p :=
    (hD.comp p contDiffAt_fst).clm_apply hz
  have hnorm := hz.norm_sq ℝ
  have hΩ : ContDiffAt ℝ 1 (fun q : Parameters ι × Plane => q.1.2.2.2 / 2) p :=
    contDiffAt_fst.snd.snd.snd.div_const 2
  have hformula := (hnorm.pow 12).mul
    ((contDiffAt_const (c := (24 : ℝ))).mul
      ((((hp.sub hpb).sub hjet).sub (hΩ.mul hnorm)).div_const (ε i))).exp
  convert! hformula using 1
  exact funext (scalar_eq_physical ε i Ψ)

/-- An actual open exterior tube domain with every other physical pole
and every other center excluded. The self point x=b_i is allowed. -/
def domain {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (U : Set (ℝ × Plane)) :
    Set (Parameters ι × Plane) :=
  {p | (p.1.1, p.2) ∈ U ∧ (p.1.1, p.1.2.1 i) ∈ U ∧
    ∀ j ∈ Finset.univ.erase i, p.2 ≠ p.1.2.1 j ∧ p.1.2.1 i ≠ p.1.2.1 j}

theorem isOpen_domain {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {U : Set (ℝ × Plane)} (hU : IsOpen U) : IsOpen (domain i U) := by
  have hc (j : ι) : Continuous (fun p : Parameters ι × Plane => p.1.2.1 j) :=
    (continuous_apply j).comp continuous_fst.snd.fst
  have hsep : IsOpen {p : Parameters ι × Plane | ∀ j ∈ Finset.univ.erase i,
      p.2 ≠ p.1.2.1 j ∧ p.1.2.1 i ≠ p.1.2.1 j} := by
    convert (isOpen_biInter_finset (s := Finset.univ.erase i) (fun j _ =>
      (isOpen_ne_fun continuous_snd (hc j)).inter (isOpen_ne_fun (hc i) (hc j)))) using 1
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff]
  exact (hU.preimage (continuous_fst.fst.prodMk continuous_snd)).inter
    ((hU.preimage (continuous_fst.fst.prodMk (hc i))).inter hsep)

/-- Genuine local C3 exterior smoothness supplies actual joint C1 of
the literal adapted scalar on the OPEN physical support domain. This
includes x=b_i and retains the entire Omega/(2 epsilon_i) term. -/
theorem contDiffOn_scalar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℝ) (i : ι) {Ψ : ℝ × Plane → ℝ} {U : Set (ℝ × Plane)}
    (hU : IsOpen U) (hΨ : ContDiffOn ℝ 3 Ψ U) :
    ContDiffOn ℝ 1 (scalar ε i Ψ) (domain i U) := by
  intro p hp
  exact (contDiffAt_scalar ε i
    (fun j hj => (hp.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1)
    (fun j hj => (hp.2.2 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).2)
    (hΨ.contDiffAt (hU.mem_nhds hp.1)) (hΨ.contDiffAt (hU.mem_nhds hp.2.1))).contDiffWithinAt

/-- Actual separated centers and a receiving support ball supply the
domain clearance. There is no self-point exclusion in this conclusion. -/
theorem mem_domain_of_separation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {U : Set (ℝ × Plane)} {p : Parameters ι × Plane} {ell r : ℝ}
    (hell : 0 < ell) (hrl : r ≤ ell / 16)
    (hsep : ∀ j, j ≠ i → ell ≤ ‖p.1.2.1 i - p.1.2.1 j‖)
    (hx : ‖p.2 - p.1.2.1 i‖ < r) (hUx : (p.1.1, p.2) ∈ U)
    (hUb : (p.1.1, p.1.2.1 i) ∈ U) : p ∈ domain i U := by
  refine ⟨hUx, hUb, fun j hj => ?_⟩
  have hji := (Finset.mem_erase.mp hj).1
  have hs := hsep j hji
  constructor
  · intro heq
    have hn : ‖p.1.2.1 i - p.1.2.1 j‖ = ‖p.2 - p.1.2.1 i‖ := by rw [← heq, norm_sub_rev]
    rw [hn] at hs
    linarith
  · exact sub_ne_zero.mp (norm_pos_iff.mp (hell.trans_le hs))

/-- The literal finite-dimensional source parameter. Theta is retained
even though its cancellation in the PHYSICAL scalar is proved above. -/
def parameterPath {ι : Type*} (b : ι → ℝ → Plane) (θ Ω : ℝ → ℝ) (t : ℝ) : Parameters ι :=
  (t, (fun j => b j t), θ t, Ω t)

/-- True finite coordinate AC reconstructs the entire center vector via
continuous linear coordinate injections and a finite sum. -/
theorem ac_centers {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℝ → Plane}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 1) :
    AbsolutelyContinuousOnInterval (fun t => fun j => b j t) 0 1 := by
  let L (j : ι) := ContinuousLinearMap.single ℝ (fun _ : ι => Plane) j
  have hj (j : ι) : AbsolutelyContinuousOnInterval (fun t => L j (b j t)) 0 1 :=
    absolutelyContinuousOnInterval_comp_lipschitz (hb j) (L j).lipschitz
  have hsum (s : Finset ι) : AbsolutelyContinuousOnInterval (fun t => ∑ j ∈ s, L j (b j t)) 0 1 := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty] using
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (0 : ι → Plane))).contDiffOn.absolutelyContinuousOnInterval
    | @insert j s hjnot hs =>
      convert! (hj j).add hs using 1
      funext t
      simp only [Finset.sum_insert hjnot, Pi.add_apply]
  have heq : (fun t => ∑ j, L j (b j t)) = fun t => fun j => b j t := by
    funext t
    change (∑ j, Pi.single j (b j t)) = _
    exact LinearMap.sum_single_apply (fun _ : ι => Plane) (fun j => b j t)
  simpa only [heq] using hsum Finset.univ

theorem ac_parameterPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : ι → ℝ → Plane} {θ Ω : ℝ → ℝ}
    (hb : ∀ j, AbsolutelyContinuousOnInterval (b j) 0 1)
    (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1) :
    AbsolutelyContinuousOnInterval (parameterPath b θ Ω) 0 1 := by
  have hid : AbsolutelyContinuousOnInterval (id : ℝ → ℝ) 0 1 :=
    (contDiff_id : ContDiff ℝ 1 (id : ℝ → ℝ)).contDiffOn.absolutelyContinuousOnInterval
  exact absolutelyContinuousOnInterval_prodMk hid
    (absolutelyContinuousOnInterval_prodMk (ac_centers hb) (absolutelyContinuousOnInterval_prodMk hθ hΩ))

/-- The actual transported centroids supply the AC center paths. All
parameter derivative integrability and AE jets are then derived from
finite-dimensional AC, with only AC required of Theta and Omega. -/
theorem material_parameterPath {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlow u X Y)
    {μ : ι → ℝ → Plane → ℝ} {μ₀ : ι → Plane → ℝ}
    (htransport : ∀ j, Flow.ExactTransport (μ j) (μ₀ j) X)
    (hμ₀ : ∀ j, Integrable (μ₀ j) volume) (hc : ∀ j, HasCompactSupport (μ₀ j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ j)) WeakEquation.spacetimeVolume)
    (hu : AEStronglyMeasurable (Function.uncurry u) WeakEquation.spacetimeVolume)
    {U : ℝ} (hU : 0 ≤ U) (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖u t x‖ ≤ U)
    {θ Ω : ℝ → ℝ} (hθ : AbsolutelyContinuousOnInterval θ 0 1) (hΩ : AbsolutelyContinuousOnInterval Ω 0 1) :
    let a := parameterPath (fun j => centroid (μ j)) θ Ω
    AbsolutelyContinuousOnInterval a 0 1 ∧ Integrable (deriv a) timeMeasure ∧
      ∀ᵐ t ∂timeMeasure, HasDerivAt a (deriv a t) t := by
  have hb (j : ι) : AbsolutelyContinuousOnInterval (centroid (μ j)) 0 1 :=
    (centroid_transport hflow (htransport j) (hμ₀ j) (hc j) (hμ j) hu hU hspeed).2.1
  have ha := ac_parameterPath hb hθ hΩ
  exact ⟨ha, ParameterScalarTransport.integrable_deriv_parameter ha,
    ParameterScalarTransport.ae_hasDerivAt_parameter ha⟩

end EulerLean.Patch.AdaptedParameterScalar
