import EulerLean.Euler.IntervalContinuousFlow
import EulerLean.Euler.CanonicalSpatialRescaling

/-!
# Actual moving affine coordinates for the same physical point maps

The ORIGINAL physical map X is evaluated at core clock eta²*s and at the
original label b+eta*y. Subtracting the SAME current center and dividing
by eta gives the actual core map. True affine inverse identities derive
its pointwise inverse, bijectivity and initial identity; actual closed-time
path continuity is transferred on the correct physical interval.

The genuine chain rule retains the ENTIRE clock factor. The core jet is
eta*u(eta²*s,c(s)+eta*y)-eta⁻¹*c'(s). When the actual center jet equals
eta times the literal mean, this is eta*u-minus-mean. No second center
derivative, smooth moving-frame stream, RLF, MP, canonicality, transport or
Euler equation is assumed or claimed by this calculus module. Endpoint
jets are asserted only where the displayed true input jets are available.
-/

noncomputable section
namespace EulerLean.Euler.MovingAffineFlow
open Set Filter MeasureTheory
open scoped Topology

def physical (η : ℝ) (c y : Plane) : Plane := c+η • y

def core (η : ℝ) (c x : Plane) : Plane := η⁻¹ • (x-c)

lemma core_physical {η : ℝ} (hη : η ≠ 0) (c y : Plane) :
    core η c (physical η c y)=y := by
  simp only [core,physical,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hη,one_smul]

lemma physical_core {η : ℝ} (hη : η ≠ 0) (c x : Plane) :
    physical η c (core η c x)=x := by
  simp only [physical,core,smul_smul,mul_inv_cancel₀ hη,one_smul]
  abel

lemma bijective_physical {η : ℝ} (hη : η ≠ 0) (c : Plane) :
    Function.Bijective (physical η c) := by
  have hl : Function.LeftInverse (core η c) (physical η c) := core_physical hη c
  have hr : Function.RightInverse (core η c) (physical η c) := physical_core hη c
  exact ⟨hl.injective,hr.surjective⟩

lemma bijective_core {η : ℝ} (hη : η ≠ 0) (c : Plane) :
    Function.Bijective (core η c) := by
  have hl : Function.LeftInverse (physical η c) (core η c) := physical_core hη c
  have hr : Function.RightInverse (physical η c) (core η c) := core_physical hη c
  exact ⟨hl.injective,hr.surjective⟩

def forward (η : ℝ) (b : Plane) (c : ℝ → Plane) (X : ℝ → Plane → Plane)
    (s : ℝ) (y : Plane) : Plane := core η (c s) (X (η^2*s) (physical η b y))

def inverse (η : ℝ) (b : Plane) (c : ℝ → Plane) (Y : ℝ → Plane → Plane)
    (s : ℝ) (y : Plane) : Plane := core η b (Y (η^2*s) (physical η (c s) y))

lemma physical_forward {η : ℝ} (hη : η ≠ 0) (b : Plane) (c : ℝ → Plane)
    (X : ℝ → Plane → Plane) (s : ℝ) (y : Plane) :
    physical η (c s) (forward η b c X s y)=X (η^2*s) (physical η b y) :=
  physical_core hη _ _

theorem inverse_identities {η : ℝ} (hη : η ≠ 0) (b : Plane) (c : ℝ → Plane)
    {X Y : ℝ → Plane → Plane} {s : ℝ}
    (hXY : ∀ x, Y (η^2*s) (X (η^2*s) x)=x ∧ X (η^2*s) (Y (η^2*s) x)=x) (y : Plane) :
    inverse η b c Y s (forward η b c X s y)=y ∧
      forward η b c X s (inverse η b c Y s y)=y := by
  constructor
  · change core η b (Y (η^2*s) (physical η (c s) (core η (c s) (X (η^2*s) (physical η b y)))))=y
    rw [physical_core hη,(hXY _).1,core_physical hη]
  · change core η (c s) (X (η^2*s) (physical η b (core η b (Y (η^2*s) (physical η (c s) y)))))=y
    rw [physical_core hη,(hXY _).2,core_physical hη]

theorem bijective_forward {η : ℝ} (hη : η ≠ 0) (b : Plane) (c : ℝ → Plane)
    {X : ℝ → Plane → Plane} {s : ℝ} (hX : Function.Bijective (X (η^2*s))) :
    Function.Bijective (forward η b c X s) :=
  (bijective_core hη (c s)).comp (hX.comp (bijective_physical hη b))

theorem forward_zero {η : ℝ} (hη : η ≠ 0) {b : Plane} {c : ℝ → Plane}
    {X : ℝ → Plane → Plane} (hc : c 0=b) (hX : ∀ x, X 0 x=x) (y : Plane) :
    forward η b c X 0 y=y := by
  simp only [forward,mul_zero,hX,hc,core_physical hη]

theorem continuousOn_forward {η T : ℝ} {b : Plane} {c : ℝ → Plane}
    {X : ℝ → Plane → Plane} (hc : ContinuousOn c (Icc 0 T))
    (hX : ∀ x, ContinuousOn (fun t ↦ X t x) (Icc 0 (η^2*T))) (y : Plane) :
    ContinuousOn (fun s ↦ forward η b c X s y) (Icc 0 T) := by
  have ht : ContinuousOn (fun s : ℝ ↦ η^2*s) (Icc 0 T) := (continuous_const.mul continuous_id).continuousOn
  have hm : MapsTo (fun s : ℝ ↦ η^2*s) (Icc 0 T) (Icc 0 (η^2*T)) := by
    intro s hs
    exact ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  exact ((hX (physical η b y)).comp ht hm |>.sub hc).const_smul η⁻¹

theorem hasDerivAt_forward {η s : ℝ} (hη : η ≠ 0) {b v y : Plane}
    {c : ℝ → Plane} {X u : ℝ → Plane → Plane}
    (hc : HasDerivAt c v s)
    (hX : HasDerivAt (fun t ↦ X t (physical η b y))
      (u (η^2*s) (X (η^2*s) (physical η b y))) (η^2*s)) :
    HasDerivAt (fun t ↦ forward η b c X t y)
      (η • u (η^2*s) (physical η (c s) (forward η b c X s y))-η⁻¹ • v) s := by
  have ht := (hasDerivAt_id s).const_mul (η^2)
  have hh := ((hX.scomp s ht).sub hc).const_smul η⁻¹
  apply hh.congr_deriv
  rw [physical_forward hη,smul_sub,smul_smul]
  congr 1
  field_simp

def velocity (η : ℝ) (c mean : ℝ → Plane) (u : ℝ → Plane → Plane) (s : ℝ) (y : Plane) : Plane :=
  η • u (η^2*s) (physical η (c s) y)-mean s

theorem hasDerivAt_forward_of_center_rate {η s : ℝ} (hη : η ≠ 0) {b y : Plane}
    {c mean : ℝ → Plane} {X u : ℝ → Plane → Plane}
    (hc : HasDerivAt c (η • mean s) s)
    (hX : HasDerivAt (fun t ↦ X t (physical η b y))
      (u (η^2*s) (X (η^2*s) (physical η b y))) (η^2*s)) :
    HasDerivAt (fun t ↦ forward η b c X t y)
      (velocity η c mean u s (forward η b c X s y)) s := by
  simpa only [velocity,smul_smul,inv_mul_cancel₀ hη,one_smul] using hasDerivAt_forward hη hc hX

end EulerLean.Euler.MovingAffineFlow
