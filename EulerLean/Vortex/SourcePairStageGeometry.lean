import EulerLean.Vortex.ReferenceMargins

/-!
# Static source pair-stage geometry from the actual outgoing reference

Source PDF pp.28--29, Definition 4.1(1),(4), and the actual reference section
in Proposition 2.2, PDF pp.15--16. The original integral-defined outgoing
direction and its proved margins give entry pair lengths comparable to the
physical scale d. Current pair drift and the literal longitudinal cone then
give all six point separations with the fixed pair allowance 3/4. The exact
source radius min(entry lengths)/(64*d) fits the corresponding fixed core
and receiving balls.

This is a static conditional geometry leaf. It does not construct a crossing,
prove entry closeness for an Euler history, choose a phase, or define a new
stage predicate. The finest triggered pair may use its initial outgoing entry;
no earlier chart is required. A common constant across mixed compact/arc/pair
stages and the actual simultaneous stopped regime remain separate consumers.
No endpoint material derivative or complete Lemma 4.2 is asserted.
-/

set_option autoImplicit false

noncomputable section
namespace EulerLean.Vortex.SourcePairStageGeometry
open ConfigurationField GeneralPairs

private theorem norm_bounds {v w : Plane} {d : ℝ} (hw : ‖w‖=d)
    (hvw : ‖v-w‖≤d/16) : 15*d/16≤‖v‖ ∧ ‖v‖≤17*d/16 := by
  have h₁ := norm_sub_norm_le v w
  have h₂ := norm_sub_norm_le w v
  rw [norm_sub_rev] at h₂
  rw [hw] at h₁ h₂
  constructor <;> linarith


/-- The entry direction is the original integral-defined outgoing direction.
Actual normalized closeness to its proved reference section gives the physical
pair-length margins; no alignment or phase is selected for the entry. -/
theorem outgoing_entry {u : ℝ → VortexState} {a K d : ℝ} {entry : Configuration}
    (center : Plane) (hd : 0<d) (ha : a<0) (hK : 1024≤K)
    (hu : ∀ t∈Set.Ioi a, HasDerivAt u (isolatedField (u t)) t)
    (hfree : ∀ t∈Set.Ioi a, u t∈EulerLean.Vortex.collisionFree)
    (hA : Intrinsic.A (u 0).1 (u 0).2=1)
    (hV : ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU : 0<ActualSaddle.U (u 0).1 (u 0).2)
    (hC : 0<Intrinsic.C (u 0).1 (u 0).2)
    (hR : Intrinsic.R (u 0).1 (u 0).2=8*K^2)
    (hnear : ∀ i : Fin 4,
      ‖d⁻¹ • (entry i-center)-ReferenceMargins.reference u i‖<1/4096) :
    let e := OutgoingAsymptotics.outDirection u
    ‖e‖=1 ∧ ‖d₁ entry-d • perp e‖≤d/16 ∧
      ‖d₂ entry- -(d • perp e)‖≤d/16 ∧ 2*K*d ≤ inner ℝ (q entry) e := by
  let x : Configuration := fun i => d⁻¹ • (entry i-center)
  obtain ⟨he,h₁,h₂,hpar,htrans⟩ := ReferenceMargins.reference_margins ha hK hu hfree hA hV hU hC hR
  have hEntry := ReferenceMargins.nearby_initial_margins hK he h₁ h₂ hpar htrans hnear
  have hx₁ : d • d₁ x=d₁ entry := by
    simp only [x,d₁,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  have hx₂ : d • d₂ x=d₂ entry := by
    simp only [x,d₂,smul_sub,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  have hxq : d • q x=q entry := by
    simp only [x,q,m₁,m₂,smul_sub,← smul_div_assoc,smul_add,smul_smul,
      mul_inv_cancel₀ hd.ne',one_smul]
    ring
  dsimp only
  refine ⟨he,?_,?_,?_⟩
  · calc
      ‖d₁ entry-d • perp (OutgoingAsymptotics.outDirection u)‖
          = d*‖d₁ x-perp (OutgoingAsymptotics.outDirection u)‖ := by
              rw [← hx₁,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      _ ≤ d*(1/256) := mul_le_mul_of_nonneg_left hEntry.1 hd.le
      _ ≤ d/16 := by linarith
  · calc
      ‖d₂ entry- -(d • perp (OutgoingAsymptotics.outDirection u))‖
          = d*‖d₂ x- -perp (OutgoingAsymptotics.outDirection u)‖ := by
              rw [← hx₂,← smul_neg,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd]
      _ ≤ d*(1/256) := mul_le_mul_of_nonneg_left hEntry.2.1 hd.le
      _ ≤ d/16 := by linarith
  · have hp := mul_le_mul_of_nonneg_left hEntry.2.2.1 hd.le
    rw [← hxq,real_inner_smul_left]
    nlinarith

/-- The literal physical pair-stage cone supplies the fixed longitudinal
margin once its constants are chosen before the history. The elapsed age is
nonnegative only in the current pair stage. -/
theorem cone_lower {d c₀ Kout speed elapsed : ℝ} {Q e : Plane}
    (hd : 0≤d) (hc : 0≤c₀) (hK : 4≤c₀*Kout)
    (hSpeed : 0≤speed) (hAge : 0≤elapsed)
    (hCone : c₀*(Kout*d+speed*elapsed) ≤ inner ℝ Q e) :
    4*d ≤ inner ℝ Q e := by
  have hGrowth := mul_nonneg hc (mul_nonneg hSpeed hAge)
  have hStart := mul_le_mul_of_nonneg_right hK hd
  nlinarith

/-- Entry closeness and current pair drift give uniform gaps for ALL labels.
The cone is used only for the four cross-pair distances. -/
theorem pair_geometry {entry current : Configuration} {d : ℝ} {e : Plane}
    (hd : 0<d) (he : ‖e‖=1)
    (hEntry₁ : ‖d₁ entry-d • perp e‖≤d/16)
    (hEntry₂ : ‖d₂ entry- -(d • perp e)‖≤d/16)
    (hDrift₁ : ‖d₁ current-d₁ entry‖≤d/16)
    (hDrift₂ : ‖d₂ current-d₂ entry‖≤d/16)
    (hCone : 4*d ≤ inner ℝ (q current) e) :
    (15*d/16≤min ‖d₁ entry‖ ‖d₂ entry‖ ∧ min ‖d₁ entry‖ ‖d₂ entry‖≤17*d/16) ∧
    ∀ i j : Fin 4, i≠j → (3/4:ℝ)*d≤‖current i-current j‖ := by
  have hUnit : ‖d • perp e‖=d := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, NeighborBootstrap.norm_perp, he, mul_one]
  have hEntryBounds₁ := norm_bounds hUnit hEntry₁
  have hEntryBounds₂ := norm_bounds (by simpa using hUnit : ‖-(d • perp e)‖=d) hEntry₂
  have hBounds₁ : 7*d/8≤‖d₁ current‖ ∧ ‖d₁ current‖≤9*d/8 := by
    have h₁ := norm_sub_norm_le (d₁ current) (d₁ entry)
    have h₂ := norm_sub_norm_le (d₁ entry) (d₁ current)
    rw [norm_sub_rev] at h₂
    constructor <;> linarith [hEntryBounds₁.1,hEntryBounds₁.2]
  have hBounds₂ : 7*d/8≤‖d₂ current‖ ∧ ‖d₂ current‖≤9*d/8 := by
    have h₁ := norm_sub_norm_le (d₂ current) (d₂ entry)
    have h₂ := norm_sub_norm_le (d₂ entry) (d₂ current)
    rw [norm_sub_rev] at h₂
    constructor <;> linarith [hEntryBounds₂.1,hEntryBounds₂.2]
  have hQ : 4*d≤‖q current‖ := by
    have hInner := real_inner_le_norm (q current) e
    rw [he,mul_one] at hInner
    exact hCone.trans hInner
  have hMinus : ‖(d₁ current-d₂ current)/2‖≤9*d/8 := by
    rw [norm_div]
    norm_num
    linarith [norm_sub_le (d₁ current) (d₂ current),hBounds₁.2,hBounds₂.2]
  have hPlus : ‖(d₁ current+d₂ current)/2‖≤9*d/8 := by
    rw [norm_div]
    norm_num
    linarith [norm_add_le (d₁ current) (d₂ current),hBounds₁.2,hBounds₂.2]
  have hCross (v : Plane) (hv : ‖v‖≤9*d/8) :
      2*d≤‖q current+v‖ ∧ 2*d≤‖q current-v‖ := by
    have hp := norm_sub_le (q current+v) v
    have hm := norm_add_le (q current-v) v
    rw [add_sub_cancel_right] at hp
    rw [sub_add_cancel] at hm
    constructor <;> linarith
  have h01eq : current 0-current 1=q current+(d₁ current-d₂ current)/2 := by
    unfold q m₁ m₂ d₁ d₂; ring
  have h03eq : current 0-current 3=q current+(d₁ current+d₂ current)/2 := by
    unfold q m₁ m₂ d₁ d₂; ring
  have h21eq : current 2-current 1=q current-(d₁ current+d₂ current)/2 := by
    unfold q m₁ m₂ d₁ d₂; ring
  have h23eq : current 2-current 3=q current-(d₁ current-d₂ current)/2 := by
    unfold q m₁ m₂ d₁ d₂; ring
  have h01 : (3/4:ℝ)*d≤‖current 0-current 1‖ := by rw [h01eq]; linarith [(hCross _ hMinus).1]
  have h03 : (3/4:ℝ)*d≤‖current 0-current 3‖ := by rw [h03eq]; linarith [(hCross _ hPlus).1]
  have h21 : (3/4:ℝ)*d≤‖current 2-current 1‖ := by rw [h21eq]; linarith [(hCross _ hPlus).2]
  have h23 : (3/4:ℝ)*d≤‖current 2-current 3‖ := by rw [h23eq]; linarith [(hCross _ hMinus).2]
  have h02 : (3/4:ℝ)*d≤‖current 0-current 2‖ := by change _≤‖d₁ current‖; linarith [hBounds₁.1]
  have h13 : (3/4:ℝ)*d≤‖current 1-current 3‖ := by change _≤‖d₂ current‖; linarith [hBounds₂.1]
  have h10 : (3/4:ℝ)*d≤‖current 1-current 0‖ := by rw [norm_sub_rev]; exact h01
  have h30 : (3/4:ℝ)*d≤‖current 3-current 0‖ := by rw [norm_sub_rev]; exact h03
  have h12 : (3/4:ℝ)*d≤‖current 1-current 2‖ := by rw [norm_sub_rev]; exact h21
  have h32 : (3/4:ℝ)*d≤‖current 3-current 2‖ := by rw [norm_sub_rev]; exact h23
  have h20 : (3/4:ℝ)*d≤‖current 2-current 0‖ := by rw [norm_sub_rev]; exact h02
  have h31 : (3/4:ℝ)*d≤‖current 3-current 1‖ := by rw [norm_sub_rev]; exact h13
  refine ⟨⟨le_min hEntryBounds₁.1 hEntryBounds₂.1,(min_le_left _ _).trans hEntryBounds₁.2⟩,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | assumption

/-- The paper's exact entry-defined radius fits fixed pair-core and receiver
balls. This does not choose the entry minimum as a history-dependent analytic
constant. -/
theorem entry_radius {d ell₀ : ℝ} (hd : 0<d)
    (hell : 15*d/16≤ell₀) (hellHi : ell₀≤17*d/16) :
    let r := ell₀/(64*d)
    0<r ∧ r≤1/32 ∧ r*d≤(3/4:ℝ)*d/32 ∧ 2*r*d≤(3/4:ℝ)*d/4 := by
  have hellPos : 0<ell₀ := by linarith
  have hden : 0<64*d := by positivity
  dsimp only
  refine ⟨div_pos hellPos hden,?_,?_,?_⟩
  · apply (div_le_iff₀ hden).2
    linarith
  · have heq : ell₀/(64*d)*d=ell₀/64 := by field_simp
    rw [heq]
    linarith
  · have heq : 2*(ell₀/(64*d))*d=ell₀/32 := by field_simp; norm_num
    rw [heq]
    linarith
end EulerLean.Vortex.SourcePairStageGeometry
