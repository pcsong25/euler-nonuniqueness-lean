import EulerLean.Vortex.ReceiverPositiveMarginEntrance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The manuscript's prescribed increasing shooting phase interval

Printed19--20,69. The endpoints are the literal arctangent/arcsine
expressions with mStar=exp(-12). Exact trigonometric identities and
rational inequalities prove their coefficient values, strict increase
and width. This is a STATIC scalar construction; no phase is retuned,
no Euler history or crossing is selected, and no variable-weight law is
assumed. The generic auxiliary entrance can use this interval directly.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ReceiverShootingPhaseInterval
open Set Filter MeasureTheory SignedCoefficient ReceiverCoefficient Intrinsic
open scoped Topology

def mStar:ℝ:=Real.exp (-12)
def thetaH:ℝ:=Real.arctan (1/Real.sqrt 2)
def psiC:ℝ:=(thetaH-Real.pi/2)/2
def psiMinus:ℝ:=psiC+Real.arcsin (mStar/(2*Real.sqrt 3))/2
def psiPlus:ℝ:=psiC+Real.arcsin (1/(2*Real.sqrt 3))/2

private theorem phase_coefficients:
    Real.sqrt 3*Real.cos thetaH=Real.sqrt 2 ∧ Real.sqrt 3*Real.sin thetaH=1:=by
  have h2:0<Real.sqrt 2:=Real.sqrt_pos.mpr (by norm_num)
  have h3:0<Real.sqrt 3:=Real.sqrt_pos.mpr (by norm_num)
  have h2sq:(Real.sqrt 2)^2=2:=Real.sq_sqrt (by norm_num)
  have h3sq:(Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
  have hD:Real.sqrt (1+(1/Real.sqrt 2)^2)=Real.sqrt 3/Real.sqrt 2:=by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_pos h3 h2).le).mpr
    norm_num [div_pow,h2sq,h3sq]
  constructor
  · rw [thetaH,Real.cos_arctan,hD]
    field_simp
  · rw [thetaH,Real.sin_arctan,hD]
    field_simp

/-- The literal coefficient has precisely the source's shifted-cosine form. -/
theorem H_eq_shifted_cos (ψ:ℝ):H ψ=2*Real.sqrt 3*Real.cos (2*ψ-thetaH):=by
  obtain ⟨hc,hs⟩:=phase_coefficients
  calc
    H ψ=2*(Real.sqrt 2*Real.cos (2*ψ)+Real.sin (2*ψ)):=rfl
    _=2*(Real.sqrt 3*Real.cos thetaH*Real.cos (2*ψ)+
      Real.sqrt 3*Real.sin thetaH*Real.sin (2*ψ)):=by rw [hc,hs,one_mul]
    _=2*Real.sqrt 3*Real.cos (2*ψ-thetaH):=by rw [Real.cos_sub];ring

/-- The same coefficient increases along the principal sine branch to the right of psiC. -/
theorem H_eq_shifted_sin (ψ:ℝ):H ψ=2*Real.sqrt 3*Real.sin (2*(ψ-psiC)):=by
  rw [H_eq_shifted_cos]
  have he:2*(ψ-psiC)=2*ψ-thetaH+Real.pi/2:=by unfold psiC;ring
  rw [he,Real.sin_add_pi_div_two]

/-- Exact endpoints, strict monotonicity and the manuscript's strict width bound. -/
theorem properties:
    0<mStar ∧ mStar<1 ∧ psiMinus<psiPlus ∧ H psiMinus=mStar ∧ H psiPlus=1 ∧
    StrictMonoOn H (Icc psiMinus psiPlus) ∧ psiPlus-psiMinus<1/6 ∧
    ∀ψ∈Icc psiMinus psiPlus,mStar≤H ψ ∧ H ψ≤1:=by
  have hm0:0<mStar:=Real.exp_pos _
  have hm1:mStar<1:=by unfold mStar;exact Real.exp_lt_one_iff.mpr (by norm_num)
  have h3:0<Real.sqrt 3:=Real.sqrt_pos.mpr (by norm_num)
  have h3sq:(Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
  have h3lo:(5/3:ℝ)<Real.sqrt 3:=by nlinarith only [h3,h3sq]
  have hDen:0<2*Real.sqrt 3:=mul_pos (by norm_num) h3
  let xLo:=mStar/(2*Real.sqrt 3)
  let xHi:=1/(2*Real.sqrt 3)
  have hLo0:0<xLo:=div_pos hm0 hDen
  have hHi0:0<xHi:=div_pos zero_lt_one hDen
  have hLoHi:xLo<xHi:=(div_lt_div_iff_of_pos_right hDen).mpr hm1
  have hHiRat:xHi<(3/10:ℝ):=by
    apply (div_lt_iff₀ hDen).mpr
    nlinarith only [h3lo]
  have hHi1:xHi<1:=hHiRat.trans (by norm_num)
  have hLo1:xLo<1:=hLoHi.trans hHi1
  have hAsinLo:0<Real.arcsin xLo:=Real.arcsin_pos.mpr hLo0
  have hAsinOrder:Real.arcsin xLo<Real.arcsin xHi:=
    Real.arcsin_lt_arcsin (by linarith only [hLo0]) hLoHi hHi1.le
  have hMinus:2*(psiMinus-psiC)=Real.arcsin xLo:=by dsimp only [psiMinus,xLo];ring
  have hPlus:2*(psiPlus-psiC)=Real.arcsin xHi:=by dsimp only [psiPlus,xHi];ring
  have hOrder:psiMinus<psiPlus:=by linarith only [hAsinOrder,hMinus,hPlus]
  have hHMinus:H psiMinus=mStar:=by
    rw [H_eq_shifted_sin,hMinus,Real.sin_arcsin (by linarith only [hLo0]) hLo1.le]
    dsimp only [xLo]
    field_simp
  have hHPlus:H psiPlus=1:=by
    rw [H_eq_shifted_sin,hPlus,Real.sin_arcsin (by linarith only [hHi0]) hHi1.le]
    dsimp only [xHi]
    field_simp
  have hAngle (ψ:ℝ) (hψ:ψ∈Icc psiMinus psiPlus):
      2*(ψ-psiC)∈Icc (-(Real.pi/2)) (Real.pi/2):=by
    have hHi:=Real.arcsin_le_pi_div_two xHi
    constructor <;> linarith only [hψ.1,hψ.2,hMinus,hPlus,hAsinLo,hHi,Real.pi_pos]
  have hMono:StrictMonoOn H (Icc psiMinus psiPlus):=by
    intro ψ hψ φ hφ hlt
    rw [H_eq_shifted_sin,H_eq_shifted_sin]
    exact mul_lt_mul_of_pos_left
      (Real.strictMonoOn_sin (hAngle ψ hψ) (hAngle φ hφ) (by linarith only [hlt])) hDen
  have hSin:(3/10:ℝ)<Real.sin (1/3):=by
    have hh:=Real.sin_gt_sub_cube (by norm_num:(0:ℝ)<1/3)
    norm_num at hh
    linarith only [hh]
  have hPrincipal:(1/3:ℝ)∈Icc (-(Real.pi/2)) (Real.pi/2):=by
    constructor <;> linarith only [Real.pi_gt_three]
  have hAsinHi:Real.arcsin xHi<(1/3:ℝ):=
    (Real.arcsin_lt_iff_lt_sin ⟨by linarith only [hHi0],hHi1.le⟩ hPrincipal).mpr (hHiRat.trans hSin)
  have hWidth:psiPlus-psiMinus<(1/6:ℝ):=by
    linarith only [hMinus,hPlus,hAsinLo,hAsinHi]
  refine ⟨hm0,hm1,hOrder,hHMinus,hHPlus,hMono,hWidth,?_⟩
  intro ψ hψ
  have hLeft:=hMono.monotoneOn (left_mem_Icc.mpr hOrder.le) hψ hψ.1
  have hRight:=hMono.monotoneOn hψ (right_mem_Icc.mpr hOrder.le) hψ.2
  exact ⟨by simpa only [hHMinus] using hLeft,by simpa only [hHPlus] using hRight⟩

def cw:ℝ:=mStar/4
def CW:ℝ:=2

theorem coefficient_constants:0<cw ∧ cw<CW:=by
  have hm0:=properties.1
  have hm1:=properties.2.1
  dsimp only [cw,CW]
  constructor <;> linarith only [hm0,hm1]

/-- The actual AUXILIARY forcing uses this literal interval without retuning it.
The entrance and numerical cw/CW are fixed before every outgoing orbit. -/
theorem exists_auxiliary_entrance:
    ∃sEnt>0,∀(u:ℝ → VortexState) (a K:ℝ),a<0 → 16≤K →
    (∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t) →
    (∀t∈Ioi a,u t∈collisionFree) →
    A (u 0).1 (u 0).2=1 → ActualSaddle.V (u 0).1 (u 0).2=0 →
    0<ActualSaddle.U (u 0).1 (u 0).2 → 0<C (u 0).1 (u 0).2 →
    R (u 0).1 (u 0).2=8*K^2 → OutgoingAsymptotics.outDirection u=1 →
    ∃r₀>0,∀ψ∈Icc psiMinus psiPlus,∀r:ℝ,0<r → r≤r₀ → ∀s:ℝ,sEnt≤s →
      IntervalIntegrable (fun t=>Real.exp (-lambda*t)*actualForcing u r ψ t) volume 0 s ∧
      |(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)-H ψ|≤mStar/16 ∧
      cw≤(∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t) ∧
      (∫t in 0..s,Real.exp (-lambda*t)*actualForcing u r ψ t)≤CW:=by
  obtain ⟨hm0,hm1,_,_,_,_,_,hPhase⟩:=properties
  obtain ⟨sEnt,hEnt,_,hAll⟩:=ReceiverPositiveMarginEntrance.exists_actual_entrance hm0
  refine ⟨sEnt,hEnt,?_⟩
  intro u a K ha hK hu hfree hA hV hU hC hR hdir
  obtain ⟨r₀,hr₀,hActual⟩:=hAll u a K ha hK hu hfree hA hV hU hC hR hdir
  refine ⟨r₀,hr₀,?_⟩
  intro ψ hψ r hr hrr s hs
  have hData:=hActual ψ r hr hrr s hs
  have hBounds:=hData.2.2 (hPhase ψ hψ).1 (hPhase ψ hψ).2
  refine ⟨hData.1,hData.2.1,?_,?_⟩
  · dsimp only [cw]
    linarith only [hm0,hBounds.1]
  · dsimp only [CW]
    linarith only [hm1,hBounds.2]

end EulerLean.Vortex.ReceiverShootingPhaseInterval
