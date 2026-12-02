import EulerLean.Patch.ReceiverFineResidualPrice

/-! The quadratic offset feedback in the signed shape and lifted-phase rows,
with the upper source kept separate. The quadratic term retains its fine ratio. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapTriangularPrice
open ReceiverFineResidualPrice

def feedback (w p evt age xi ef el η:ℝ) : ℝ :=
  w*(1+age)*(ef+el)+p^2*(evt*p^2*age*xi+xi^2)+η^2

theorem nonneg {w p evt age xi ef el η:ℝ} (hw:0≤w) (hevt:0≤evt) (ha:0≤age)
    (hxi:0≤xi) (hf:0≤ef) (hl:0≤el) : 0≤feedback w p evt age xi ef el η:=by
  unfold feedback
  positivity

theorem price_le {cq cl cp cv evt cy:ℝ} (hq:0≤cq) (hl:0≤cl) (hp:0≤cp)
    (hv:0≤cv) (he:0≤evt) (hy:0≤cy) :
    ∃M≥(1:ℝ),∀ {a w p η age x f l upper:ℝ},0≤a → a≤w → 0≤age → 0≤x → 0≤f → 0≤l →
    price 1 cq cl cp cv p a η evt cy age x x f l upper ≤ M*feedback w p evt age x f l η+upper := by
  let B:=2*cq*evt+32*cl+135168*cl*(5+4*cy)
  let M:=1+2*cq+B+16*cp*cv
  have hB:0≤B:=by dsimp only [B];positivity
  have hM:1≤M:=by dsimp only [M];linarith only [hB,hq,mul_nonneg hp hv]
  refine ⟨M,hM,?_⟩
  intro a w p η age x f l upper ha hw hage hx hf hl0
  let P:=w*(1+age)*(f+l)
  let Q:=p^2*(evt*p^2*age*x+x^2)
  have hw0:0≤w:=ha.trans hw
  have hP:0≤P:=by dsimp only [P];positivity
  have hQ:0≤Q:=by dsimp only [Q];positivity
  have hwP:w*f≤P:=by
    exact mul_le_mul (le_mul_of_one_le_right hw0 (le_add_of_nonneg_right hage)) (le_add_of_nonneg_right hl0) hf (by positivity)
  have haP:a*age*f≤P:=by
    exact mul_le_mul (mul_le_mul hw (le_add_of_nonneg_left zero_le_one) hage hw0)
      (le_add_of_nonneg_right hl0) hf (by positivity)
  have haf:a*f≤P:=(mul_le_mul_of_nonneg_right hw hf).trans hwP
  have hal:a*l≤P:=by
    exact mul_le_mul (hw.trans (le_mul_of_one_le_right hw0 (le_add_of_nonneg_right hage))) (le_add_of_nonneg_left hf) hl0 (by positivity)
  have hsplit:price 1 cq cl cp cv p a η evt cy age x x f l upper≤
      2*cq*Q+B*P+16*cp*cv*η^2+upper:=by
    dsimp only [price,Q,B]
    nlinarith only [mul_le_mul_of_nonneg_left haP (mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤2) hq) he),
      mul_le_mul_of_nonneg_left haf (show 0≤32*cl by positivity),
      mul_le_mul_of_nonneg_left hal (show 0≤135168*cl*(5+4*cy) by positivity)]
  have h₁:2*cq≤M:=by dsimp only [M];linarith only [hB,mul_nonneg hp hv]
  have h₂:B≤M:=by dsimp only [M];linarith only [hq,mul_nonneg hp hv]
  have h₃:16*cp*cv≤M:=by dsimp only [M];linarith only [hB,hq]
  have htotal:=add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ hQ) (mul_le_mul_of_nonneg_right h₂ hP))
    (mul_le_mul_of_nonneg_right h₃ (sq_nonneg η))
  apply hsplit.trans
  unfold feedback
  nlinarith only [htotal]

end EulerLean.Patch.BootstrapTriangularPrice
