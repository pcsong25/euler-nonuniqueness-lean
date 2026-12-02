import EulerLean.Patch.HierarchySourceTotalBudgetC1
import EulerLean.Scales.SourceErrorSmall

/-!
# Scalar smallness of the actual source-budget RHS

Frozen source PDF pp.23--24,34--35,(3.12),(4.8)--(4.9). The literal
numeric RHS from HierarchySourceTotalBudgetC1 is bounded by the fixed
chart cost 2+Cshape/24 and one nonnegative coefficient times the three
actual source remainders. Cshape and Cfr are fixed BEFORE concentration;
the paper's allowance has NO Cvar argument. Only afterwards does ONE L
make the remainder less than one for ALL indices, retaining every old
scale/time/distance/receiver/reference margin.

This is scalar algebra, not a PDE/stopped-history producer, weighted
improvement or crossing construction. The current terminal |U|<=1/16
remains an honest premise; it is not inferred from a future event.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceBudgetSmallC1
open Set Scales

def numericRhs (q L : ℝ) (n : ℕ) (Cvar c T σ Uend Uinit : ℝ) : ℝ :=
  (2+64*(h L)^2)+(65856+131072/c)*h L^beta q+
  4*HierarchySourceActionIntegralC1.actionConstant Cvar*
    (h L^beta q+(eta q L n)^2/tau q L n)*(tau q L n*σ)+
  (HierarchySourceDefectBoundC1.shapeConstant*
    ((2/3:ℝ)*(|Uend|-|Uinit|+HierarchySourceStableBoundC1.stableConstant Cvar*
        (h L^beta q+(eta q L n)^2/tau q L n)*(tau q L n*σ))+
      HierarchySourceStableBoundC1.stableConstant Cvar*
        (h L^beta q+(eta q L n)^2/tau q L n)*(tau q L n*σ)+
      HierarchySourceMidpointScaleC1.offsetConstant Cvar*h L^(2*beta q-1)*R L n^(4*alpha q))+
    256*h L^beta q*T+4*Cvar*(8192+256)*(eta q L n)^2/tau q L n)

def remainderCoefficient (Cvar c : ℝ) : ℝ :=
  64+(65856+131072/c)+4*HierarchySourceActionIntegralC1.actionConstant Cvar+
    (5/3:ℝ)*HierarchySourceDefectBoundC1.shapeConstant*HierarchySourceStableBoundC1.stableConstant Cvar+
    HierarchySourceDefectBoundC1.shapeConstant*HierarchySourceMidpointScaleC1.offsetConstant Cvar+
    256+4*Cvar*(8192+256)

/-- The paper's allowance is fixed without a concentration constant argument. -/
def sourceAllowance (Cfr hStar sEnt CW cw lambda : ℝ) : ℝ :=
  10+Cfr*(2+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2)))

private theorem coefficient_signs {Cvar c : ℝ} (hCvar : 0≤Cvar) (hc : 0<c) :
    0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar ∧
    0≤HierarchySourceActionIntegralC1.actionConstant Cvar ∧
    0≤HierarchySourceStableBoundC1.stableConstant Cvar ∧
    0≤HierarchySourceDefectBoundC1.shapeConstant ∧ 0≤65856+131072/c := by
  have hChi : 0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
    (sq_nonneg _).trans (le_max_right _ _)
  have hShape : 0≤HierarchySourceDefectBoundC1.shapeConstant:=
    (by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hStableShape : 0<HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1
  refine ⟨hChi,?_,?_,hShape,by positivity⟩
  · dsimp only [HierarchySourceActionIntegralC1.actionConstant]
    positivity
  · dsimp only [HierarchySourceStableBoundC1.stableConstant]
    positivity

theorem remainderCoefficient_nonneg {Cvar c : ℝ} (hCvar : 0≤Cvar) (hc : 0<c) :
    0≤remainderCoefficient Cvar c := by
  obtain ⟨hChi,hAct,hStable,hShape,hExt⟩:=coefficient_signs hCvar hc
  unfold remainderCoefficient
  positivity

theorem square_le_beta {q L : ℝ} (hq : 3≤q) (hL : 0≤L) :
    (h L)^2≤h L^beta q := by
  have hh : h L≤1:=by rw [h,Real.exp_le_one_iff];linarith
  simpa only [Real.rpow_two] using
    (Real.rpow_le_rpow_of_exponent_ge (h_pos L) hh (beta_lt_two hq).le)

/-- The unchanged complete numeric RHS, with only the negative initial term dropped. -/
theorem numeric_bound {q L Cvar c T σ Uend Uinit : ℝ} (n : ℕ)
    (hq : 3≤q) (hL : 0≤L) (hCvar : 0≤Cvar) (hc : 0<c)
    (hT : T∈Icc (0:ℝ) 1) (hσ : 0≤σ) (hClock : tau q L n*σ≤T) (hU : |Uend|≤1/16) :
    numericRhs q L n Cvar c T σ Uend Uinit≤
      2+HierarchySourceDefectBoundC1.shapeConstant/24+
        remainderCoefficient Cvar c*SourceErrorSmall.cost q L n := by
  obtain ⟨hChi,hAct,hStable,hShape,hExt⟩:=coefficient_signs hCvar hc
  let x:=h L^beta q
  let y:=(eta q L n)^2/tau q L n
  let z:=h L^(2*beta q-1)*R L n^(4*alpha q)
  let e:=SourceErrorSmall.cost q L n
  have hx : 0≤x:=(Real.rpow_pos_of_pos (h_pos L) _).le
  have hy : 0≤y:=div_nonneg (sq_nonneg _) (tau_pos q L n).le
  have hz : 0≤z:=mul_nonneg (Real.rpow_pos_of_pos (h_pos L) _).le (Real.rpow_pos_of_pos (R_pos L n) _).le
  have hxE : x≤e:=by change x≤x+y+z;linarith only [hy,hz]
  have hyE : y≤e:=by change y≤x+y+z;linarith only [hx,hz]
  have hzE : z≤e:=by change z≤x+y+z;linarith only [hx,hy]
  have hxyE : x+y≤e:=by change x+y≤x+y+z;linarith only [hz]
  have hDuration : tau q L n*σ∈Icc (0:ℝ) 1:=
    ⟨mul_nonneg (tau_pos q L n).le hσ,hClock.trans hT.2⟩
  have hProduct : (x+y)*(tau q L n*σ)≤x+y:=
    mul_le_of_le_one_right (add_nonneg hx hy) hDuration.2
  have hStableTerm : HierarchySourceStableBoundC1.stableConstant Cvar*(x+y)*(tau q L n*σ)≤
      HierarchySourceStableBoundC1.stableConstant Cvar*(x+y):=by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hProduct hStable
  have hUdiff : |Uend|-|Uinit|≤1/16:=by linarith only [hU,abs_nonneg Uinit]
  have hInside :
      (2/3:ℝ)*(|Uend|-|Uinit|+HierarchySourceStableBoundC1.stableConstant Cvar*(x+y)*(tau q L n*σ))+
        HierarchySourceStableBoundC1.stableConstant Cvar*(x+y)*(tau q L n*σ)+
        HierarchySourceMidpointScaleC1.offsetConstant Cvar*z≤
      1/24+(5/3:ℝ)*HierarchySourceStableBoundC1.stableConstant Cvar*(x+y)+
        HierarchySourceMidpointScaleC1.offsetConstant Cvar*z:=by
    linarith only [hStableTerm,hUdiff]
  have hActTerm : 4*HierarchySourceActionIntegralC1.actionConstant Cvar*(x+y)*(tau q L n*σ)≤
      4*HierarchySourceActionIntegralC1.actionConstant Cvar*(x+y):=by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hProduct (by positivity : 0≤4*HierarchySourceActionIntegralC1.actionConstant Cvar)
  have hRemTerm : 256*x*T≤256*x:=mul_le_of_le_one_right (by positivity) hT.2
  have hFirst : numericRhs q L n Cvar c T σ Uend Uinit≤
      (2+64*x)+(65856+131072/c)*x+4*HierarchySourceActionIntegralC1.actionConstant Cvar*(x+y)+
      (HierarchySourceDefectBoundC1.shapeConstant*
        (1/24+(5/3:ℝ)*HierarchySourceStableBoundC1.stableConstant Cvar*(x+y)+
          HierarchySourceMidpointScaleC1.offsetConstant Cvar*z)+256*x+4*Cvar*(8192+256)*y):=by
    have hShapeTerm:=mul_le_mul_of_nonneg_left hInside hShape
    have hSq:=mul_le_mul_of_nonneg_left (square_le_beta hq hL) (by norm_num : (0:ℝ)≤64)
    have hCollected:=add_le_add
      (add_le_add (add_le_add_right (add_le_add_left hSq 2) ((65856+131072/c)*x)) hActTerm)
      (add_le_add_right (add_le_add hShapeTerm hRemTerm) (4*Cvar*(8192+256)*y))
    convert! hCollected using 1 <;> (try dsimp only [numericRhs,x,y,z]) <;> ring
  calc
    _ ≤ (2+64*x)+(65856+131072/c)*x+4*HierarchySourceActionIntegralC1.actionConstant Cvar*(x+y)+
        (HierarchySourceDefectBoundC1.shapeConstant*
          (1/24+(5/3:ℝ)*HierarchySourceStableBoundC1.stableConstant Cvar*(x+y)+
            HierarchySourceMidpointScaleC1.offsetConstant Cvar*z)+256*x+4*Cvar*(8192+256)*y):=hFirst
    _ ≤ (2+64*e)+(65856+131072/c)*e+4*HierarchySourceActionIntegralC1.actionConstant Cvar*e+
        (HierarchySourceDefectBoundC1.shapeConstant*
          (1/24+(5/3:ℝ)*HierarchySourceStableBoundC1.stableConstant Cvar*e+
            HierarchySourceMidpointScaleC1.offsetConstant Cvar*e)+256*e+4*Cvar*(8192+256)*e):=by
      gcongr
    _ = _:=by dsimp only [remainderCoefficient,e];ring

/-- The source allowance is chosen independently of every concentration coefficient. -/
theorem allowance_gap {Cfr hStar sEnt CW cw lambda : ℝ}
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0 : 0≤hStar) (hEnt : 0≤sEnt) (hCW : 0≤CW) (hcw : 0<cw) (hlambda : 0<lambda) :
    2+HierarchySourceDefectBoundC1.shapeConstant/24+1<sourceAllowance Cfr hStar sEnt CW cw lambda := by
  have hfr1 : 1≤Cfr:=(le_max_left _ _).trans hCfr
  have hfrS : HierarchySourceDefectBoundC1.shapeConstant≤Cfr:=(le_max_right _ _).trans hCfr
  have hfr0 : 0≤Cfr:=by linarith
  have hExtra : 0≤2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2)):=by positivity
  have hLower : 10+2*Cfr≤sourceAllowance Cfr hStar sEnt CW cw lambda:=by
    have hh:=mul_nonneg hfr0 hExtra
    dsimp only [sourceAllowance]
    nlinarith only [hh]
  linarith only [hfr1,hfrS,hLower]

/-- ONE L precedes all indices and all current prefix/terminal data, preserving all margins. -/
theorem exists_one_large_L {q Cfr hStar sEnt CW cw lambda Cvar c B ε δ : ℝ}
    (hq : 3≤q) (hCvar : 0≤Cvar) (hc : 0<c)
    (hCfr : max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0 : 0≤hStar) (hEnt : 0≤sEnt) (hCW : 0≤CW) (hcw : 0<cw) (hlambda : 0<lambda)
    (hB : 0≤B) (hε : 0<ε) (hδ : 0<δ) (cstar : ℝ) (degrees : Finset ℕ) (L₀ : ℝ) :
    ∃ L : ℝ,L₀≤L ∧ Real.log 8≤L ∧ Real.log 2≤3*alpha q*L ∧
      h L*cstar/2≤δ ∧ ScaleMarginsAt q L ∧
      (∀ m∈degrees,varianceMarginSup q L m<ε) ∧ distanceMarginSup q L<ε ∧
      (∑' n:ℕ,tau q L n*(1+ell q L n))<ε ∧
      (∀ n:ℕ,B*ReferenceBox.width q L n<1/16) ∧
      (∀ n:ℕ,remainderCoefficient Cvar c*SourceErrorSmall.cost q L n<1) ∧
      ∀ (n:ℕ) (T σ Uend Uinit:ℝ),T∈Icc (0:ℝ) 1 → 0≤σ → tau q L n*σ≤T → |Uend|≤1/16 →
        numericRhs q L n Cvar c T σ Uend Uinit<sourceAllowance Cfr hStar sEnt CW cw lambda := by
  obtain ⟨L,hLower,hL8,hL2,hMargin,hMargins,hVariance,hDistance,hTime,hBox,hSmall⟩:=
    SourceErrorSmall.exists_one_large_L hq hB (remainderCoefficient_nonneg hCvar hc)
      (lt_min hε (by norm_num : (0:ℝ)<1)) hδ cstar degrees L₀
  have hSmall1 (n:ℕ) : remainderCoefficient Cvar c*SourceErrorSmall.cost q L n<1:=
    (hSmall n).trans_le (min_le_right _ _)
  refine ⟨L,hLower,hL8,hL2,hMargin,hMargins,?_,hDistance.trans_le (min_le_left _ _),
    hTime.trans_le (min_le_left _ _),hBox,hSmall1,?_⟩
  · exact fun m hm=>(hVariance m hm).trans_le (min_le_left _ _)
  · intro n T σ Uend Uinit hT hσ hClock hU
    have hL0 : 0≤L:=(Real.log_nonneg (by norm_num : (1:ℝ)≤8)).trans hL8
    have hStrict : 2+HierarchySourceDefectBoundC1.shapeConstant/24+
        remainderCoefficient Cvar c*SourceErrorSmall.cost q L n<
        2+HierarchySourceDefectBoundC1.shapeConstant/24+1:=by linarith only [hSmall1 n]
    exact (numeric_bound n hq hL0 hCvar hc hT hσ hClock hU).trans_lt
      (hStrict.trans (allowance_gap hCfr hStar0 hEnt hCW hcw hlambda))

end EulerLean.Patch.HierarchySourceBudgetSmallC1
