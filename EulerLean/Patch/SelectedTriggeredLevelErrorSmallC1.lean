import EulerLean.Scales.SourceErrorSmall

/-! Literal triggered level-state error with one all-later scale.
Printed22,(3.9);59--60,Lemma5.7. Fixed constants precede L and
ALL indices/cutoffs. The original physical t in [0,1] is retained: the
actual eta_n^2/tau_n cost is paid before using t<=1. No crossing, new
family/phase, contained arc, outgoing constant identification or Main.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedTriggeredLevelErrorSmallHelper
open Filter Set
open scoped Topology

def stateError (q L B CA CV Cchi:ℝ) (n:ℕ) (t:ℝ):ℝ:=
  max (|CA| *(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/Scales.tau q L n)*t)
    (max (|B| *Scales.ReferenceBox.width q L n)
      (max (|CV| *Scales.ReferenceBox.width q L n)
        (|Cchi| *Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q))))

theorem exists_threshold {q:ℝ} (hq:3≤q)
    (B CA CV Cchi Cmatch:ℝ) {ε:ℝ} (hε:0<ε):
    ∃L₀:ℝ,0≤L₀ ∧ ∀L:ℝ,L₀≤L→
      ∀n:ℕ,∀t∈Icc (0:ℝ) 1,
        0≤stateError q L B CA CV Cchi n t ∧
        stateError q L B CA CV Cchi n t<ε ∧
        |Cmatch| *stateError q L B CA CV Cchi n t<ε :=by
  let D:=1+|Cmatch|
  let P:=max |CA| |Cchi|
  let Q:=max |B| |CV|
  have hD:0<D:=by dsimp only [D];positivity
  have hP:0≤P:=(abs_nonneg CA).trans (le_max_left _ _)
  have hQ:0≤Q:=(abs_nonneg B).trans (le_max_left _ _)
  have hTarget:0<ε/D:=div_pos hε hD
  have hAll:∀ᶠL:ℝ in atTop,0<L ∧
      (∀n:ℕ,P*Scales.SourceErrorSmall.cost q L n<ε/D) ∧
      ∀n:ℕ,Q*Scales.ReferenceBox.width q L n<ε/D:=by
    filter_upwards [Scales.SourceErrorSmall.eventually_all_small hq hP hTarget,
      Scales.ReferenceBox.eventually_all_small hq hQ hTarget] with L hCost hWidth
    exact ⟨hCost.1,hCost.2,hWidth.2⟩
  obtain ⟨Lbase,hLate⟩:=eventually_atTop.mp hAll
  refine ⟨max 0 Lbase,le_max_left _ _,?_⟩
  intro L hL n t ht
  have hSmall:=hLate L ((le_max_right _ _).trans hL)
  have hL0:0≤L:=hSmall.1.le
  have hτ:0<Scales.tau q L n:=Scales.tau_pos q L n
  have hBeta:0≤Scales.h L^Scales.beta q:=
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hVariance:0≤(Scales.eta q L n)^2/Scales.tau q L n:=
    div_nonneg (sq_nonneg _) hτ.le
  have hRest:0≤Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q):=
    mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  have hBase:Scales.h L^Scales.beta q+(Scales.eta q L n)^2/Scales.tau q L n≤
      Scales.SourceErrorSmall.cost q L n:=le_add_of_nonneg_right hRest
  have hCost0:0≤Scales.SourceErrorSmall.cost q L n:=
    (add_nonneg hBeta hVariance).trans hBase
  have hBetaCost:Scales.h L^Scales.beta q≤Scales.SourceErrorSmall.cost q L n:=
    (le_add_of_nonneg_right hVariance).trans hBase
  have hWidth0:0≤Scales.ReferenceBox.width q L n:=by
    unfold Scales.ReferenceBox.width
    positivity
  have hAction:|CA| *(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/Scales.tau q L n)*t≤
      P*Scales.SourceErrorSmall.cost q L n:=by
    calc
      _≤|CA| *(Scales.h L^Scales.beta q+(Scales.eta q L n)^2/Scales.tau q L n):=
        mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (add_nonneg hBeta hVariance)) ht.2
      _≤|CA| *Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_left hBase (abs_nonneg _)
      _≤P*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_right (le_max_left _ _) hCost0
  have hH:Scales.h L≤1:=by
    rw [Scales.h,Real.exp_le_one_iff]
    linarith only [hL0]
  have hR:Scales.R L n^(5*Scales.alpha q)≤1:=
    Scales.ExteriorHierarchySums.radius_power_le_one hL0
      (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) n
  have hOffset:Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q)≤
      Scales.h L^Scales.beta q:=by
    calc
      _≤Scales.h L^(Scales.beta q+1):=
        mul_le_of_le_one_right (Real.rpow_pos_of_pos (Scales.h_pos L) _).le hR
      _=Scales.h L^Scales.beta q*Scales.h L:=by
        rw [Real.rpow_add (Scales.h_pos L),Real.rpow_one]
      _≤Scales.h L^Scales.beta q:=mul_le_of_le_one_right hBeta hH
  have hChi:|Cchi| *Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q)≤
      P*Scales.SourceErrorSmall.cost q L n:=by
    calc
      _=|Cchi| *(Scales.h L^(Scales.beta q+1)*Scales.R L n^(5*Scales.alpha q)):=mul_assoc _ _ _
      _≤|Cchi| *Scales.SourceErrorSmall.cost q L n:=
        mul_le_mul_of_nonneg_left (hOffset.trans hBetaCost) (abs_nonneg _)
      _≤P*Scales.SourceErrorSmall.cost q L n:=mul_le_mul_of_nonneg_right (le_max_right _ _) hCost0
  have hB:|B| *Scales.ReferenceBox.width q L n≤Q*Scales.ReferenceBox.width q L n:=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hWidth0
  have hV:|CV| *Scales.ReferenceBox.width q L n≤Q*Scales.ReferenceBox.width q L n:=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hWidth0
  have hError:stateError q L B CA CV Cchi n t<ε/D:=
    max_lt (hAction.trans_lt (hSmall.2.1 n))
      (max_lt (hB.trans_lt (hSmall.2.2 n))
        (max_lt (hV.trans_lt (hSmall.2.2 n)) (hChi.trans_lt (hSmall.2.1 n))))
  have hError0:0≤stateError q L B CA CV Cchi n t:=
    (mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hBeta hVariance)) ht.1).trans
      (le_max_left _ _)
  have hScaled:D*stateError q L B CA CV Cchi n t<ε:=by
    simpa only [mul_comm] using (lt_div_iff₀ hD).mp hError
  have hD1:1≤D:=by dsimp only [D];exact le_add_of_nonneg_right (abs_nonneg _)
  have hCm:|Cmatch|≤D:=by dsimp only [D];exact le_add_of_nonneg_left zero_le_one
  exact ⟨hError0,(le_mul_of_one_le_left hError0 hD1).trans_lt hScaled,
    (mul_le_mul_of_nonneg_right hCm hError0).trans_lt hScaled⟩

end EulerLean.Patch.SelectedTriggeredLevelErrorSmallHelper
