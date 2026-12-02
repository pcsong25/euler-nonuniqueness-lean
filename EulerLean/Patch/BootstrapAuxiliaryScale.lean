import EulerLean.Patch.BootstrapCoupledPrice
import EulerLean.Scales.ReceiverComparisonMargins

/-! The fine feedback width and the preceding time ratio are uniformly
small after every fixed power of the permitted receiver horizon. The
zeroth level has no preceding clock. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAuxiliaryScale
open Set Filter Scales BootstrapCoarserEnvelope
open scoped Topology

def base (q L:ℝ) (n:ℕ) : ℝ := outerRatio q L n+ReferenceBox.width q L n+(positionRatio q L n)^2

theorem bounds (q L:ℝ) (n:ℕ) : 0≤base q L n ∧ BootstrapCoupledPrice.feedback q L n≤base q L n ∧
    ReferenceBox.width q L n+(positionRatio q L n)^2≤base q L n := by
  have ho:=outer_nonneg q L n
  have ha:=mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le (beta q))
  unfold base BootstrapCoupledPrice.feedback ReferenceBox.width
  refine ⟨add_nonneg (add_nonneg ho (add_nonneg ha (sq_nonneg _))) (sq_nonneg _),?_,?_⟩
  · linarith only [sq_nonneg (eta q L n)]
  · linarith only [ho]

theorem eventually_small {q Cs tol:ℝ} (h3:3≤q) (hCs:0≤Cs) (htol:0<tol) (m:ℕ) :
    ∀ᶠ L:ℝ in atTop,∀n:ℕ,∀S∈Icc (0:ℝ) (Cs*(1+ell q L n)),(1+S)^m*base q L n≤tol := by
  let F:=(1+Cs)^m
  have hF:0<F:=pow_pos (by linarith only [hCs]) m
  let b:=tol/(2*F)
  have hb:0<b:=div_pos htol (by positivity)
  filter_upwards [ReceiverComparisonMargins.comparison h3 hb m,ReceiverComparisonMargins.adjacent h3 hb m,
    eventually_ge_atTop (Real.log 8)] with L cmp ratios hl
  intro n S hs
  let T:=1+ell q L n
  have he:=ell_nonneg h3 hl n
  have hT:0≤T:=by dsimp only [T];linarith only [he]
  have p0:0≤T^m:=pow_nonneg hT _
  have ho:T^m*outerRatio q L n≤b:=by
    cases n with
    | zero=>simpa only [outerRatio,mul_zero] using hb.le
    | succ j=>exact ratios j (j+1) le_rfl
  have hv:=div_nonneg (sq_nonneg (eta q L n)) (epsilon_pos (L_pos_of_log_eight_le hl) q n).le
  have hrest:T^m*(ReferenceBox.width q L n+(positionRatio q L n)^2)≤b:=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hv) p0).trans (cmp n)
  have hbase:T^m*base q L n≤2*b:=by dsimp only [base];nlinarith only [ho,hrest]
  have ht:1+S≤(1+Cs)*T:=by dsimp only [T] at *;nlinarith only [hs.2,he]
  calc
    (1+S)^m*base q L n≤((1+Cs)*T)^m*base q L n:=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hs.1]) ht _) (bounds ..).1
    _=F*(T^m*base q L n):=by rw [mul_pow];ring
    _≤F*(2*b):=mul_le_mul_of_nonneg_left hbase hF.le
    _=tol:=by dsimp only [b];field_simp

end EulerLean.Patch.BootstrapAuxiliaryScale
