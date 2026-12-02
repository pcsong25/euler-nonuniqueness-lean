import EulerLean.Vortex.ReceiverShootingPhaseInterval
import Mathlib.Topology.Order.IntermediateValue

/-! The interval restriction on the original real parameter in Section 6.2.
The endpoint error in (6.16) can cost 1/8 at each end. No monotonicity of
the observed output angle is required. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.ReceiverPhaseSubinterval
open Set SignedCoefficient ReceiverShootingPhaseInterval

private theorem closed_between (f : ℝ→ℝ) {a b l r : ℝ} (hab : a≤b)
    (hf : ContinuousOn f (Icc a b)) (hlr : l<r) (ha : f a≤l) (hb : r≤f b) :
    ∃ a' b' : ℝ,a≤a' ∧ a'<b' ∧ b'≤b ∧ f a'=l ∧ f b'=r ∧
      f '' Icc a' b'=Icc l r := by
  let U := {x∈Icc a b | f x=r}
  have hU : IsCompact U := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=r))) (fun _ hx=>hx.1)
  obtain ⟨z,hz,hzr⟩ := intermediate_value_Icc hab hf ⟨ha.trans hlr.le,hb⟩
  obtain ⟨b',hb',hMin⟩ := hU.exists_isMinOn (show U.Nonempty from ⟨z,hz,hzr⟩) (f:=id) continuous_id.continuousOn
  have hUp : f b'=r := hb'.2
  have hab' : a≤b' := hb'.1.1
  have hb'b : b'≤b := hb'.1.2
  let D := {x∈Icc a b' | f x=l}
  have hf' := hf.mono (Icc_subset_Icc_right hb'b)
  have hD : IsCompact D := isCompact_Icc.of_isClosed_subset
    (hf'.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x:=l))) (fun _ hx=>hx.1)
  obtain ⟨z,hz,hzl⟩ := intermediate_value_Icc hab' hf' ⟨ha,hUp ▸ hlr.le⟩
  obtain ⟨a',ha',hMax⟩ := hD.exists_isMaxOn (show D.Nonempty from ⟨z,hz,hzl⟩) (f:=id) continuous_id.continuousOn
  have hLo : f a'=l := ha'.2
  have haa' : a≤a' := ha'.1.1
  have ha'b' : a'<b' := lt_of_le_of_ne ha'.1.2 (fun e=>hlr.ne (hLo.symm.trans ((congrArg f e).trans hUp)))
  have hSub := Icc_subset_Icc haa' hb'b
  refine ⟨a',b',haa',ha'b',hb'b,hLo,hUp,le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    constructor
    · by_contra! hBad
      obtain ⟨y,hy,hyl⟩ := intermediate_value_Icc hx.2 (hf'.mono (Icc_subset_Icc_left (haa'.trans hx.1)))
        ⟨hBad.le,hUp ▸ hlr.le⟩
      have hyD : y∈D := ⟨⟨(haa'.trans hx.1).trans hy.1,hy.2⟩,hyl⟩
      have he : y=x := le_antisymm ((hMax hyD).trans hx.1) hy.1
      exact hBad.ne (he ▸ hyl)
    · by_contra! hBad
      obtain ⟨y,hy,hyr⟩ := intermediate_value_Icc (haa'.trans hx.1) (hf.mono (Icc_subset_Icc_right (hx.2.trans hb'b)))
        ⟨ha.trans hlr.le,hBad.le⟩
      have hyU : y∈U := ⟨⟨hy.1,hy.2.trans (hx.2.trans hb'b)⟩,hyr⟩
      have he : y=x := le_antisymm hy.2 (hx.2.trans (hMin hyU))
      exact hBad.ne (he ▸ hyr.symm)
  · rw [←hLo,←hUp]
    exact intermediate_value_Icc ha'b'.le (hf.mono hSub)

/-- The prescribed endpoints and the literal signed forcing in (6.16)
give more than a full period and one complete next parameter window. -/
theorem of_endpoint_law {a b B α c : ℝ} (next : ℝ→ℝ) (hab : a≤b)
    (hn : ContinuousOn next (Icc a b)) (hα : 0≤α) (hc : 1/lambda≤c)
    (hLeft : |next a-(B+α*psiMinus+c*Real.log (H psiMinus))|≤1/8)
    (hRight : |next b-(B+α*psiPlus+c*Real.log (H psiPlus))|≤1/8) :
    Real.pi+(psiPlus-psiMinus)<next b-next a ∧
      ∃ m : ℤ,∃ a' b' : ℝ,a≤a' ∧ a'<b' ∧ b'≤b ∧
      next a'=psiMinus+(m:ℝ)*Real.pi ∧ next b'=psiPlus+(m:ℝ)*Real.pi ∧
      next '' Icc a' b'=Icc (psiMinus+(m:ℝ)*Real.pi) (psiPlus+(m:ℝ)*Real.pi) := by
  obtain ⟨_,_,hI,hMinus,hPlus,_,hWidth,_⟩ := properties
  rw [hMinus,mStar,Real.log_exp] at hLeft
  rw [hPlus,Real.log_one,mul_zero,add_zero] at hRight
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hspos := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have hvar : 12/lambda=3*Real.sqrt 2 := (div_eq_iff lambda_pos.ne').mpr (by unfold lambda;nlinarith only [hs])
  have hsq : (7/5:ℝ)<Real.sqrt 2 := by nlinarith only [hs,hspos]
  have hPrinted : Real.pi+(psiPlus-psiMinus)+4/8<12/lambda := by rw [hvar];linarith only [hsq,Real.pi_lt_d2,hWidth]
  have hWeight := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤12)
  have hSpan : Real.pi+(psiPlus-psiMinus)<next b-next a := by
    rw [show (12:ℝ)*(1/lambda)=12/lambda by ring] at hWeight
    linarith only [hPrinted,hWeight,(abs_le.mp hLeft).2,(abs_le.mp hRight).1,
      mul_nonneg hα (sub_nonneg.mpr hI.le)]
  let m : ℤ := ⌈(next a-psiMinus)/Real.pi⌉
  have hLo := (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil ((next a-psiMinus)/Real.pi))
  have hCeil : (m:ℝ)<(next a-psiMinus)/Real.pi+1 := Int.ceil_lt_add_one _
  have hNear := mul_lt_mul_of_pos_right hCeil Real.pi_pos
  rw [add_mul,div_mul_cancel₀ _ Real.pi_ne_zero,one_mul] at hNear
  have hTranslated : psiMinus+(m:ℝ)*Real.pi<psiPlus+(m:ℝ)*Real.pi := by linarith only [hI]
  have hStart : next a≤psiMinus+(m:ℝ)*Real.pi := by dsimp only [m];linarith only [hLo]
  have hEnd : psiPlus+(m:ℝ)*Real.pi≤next b := by linarith only [hNear,hSpan]
  exact ⟨hSpan,m,closed_between next hab hn hTranslated hStart hEnd⟩

end EulerLean.Vortex.ReceiverPhaseSubinterval
