import EulerLean.Patch.OriginalReceiverPhaseRecursion
import Mathlib.Topology.Order.ProjIcc

/-! Evaluate the two source laws at the same physical measured times.
The resulting smaller interval contains the original shooting parameters
that admit the next receiver. The numerical tolerances are uniform
over all levels, including the first step from physical time zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalPhysicalPhaseRestriction
open Set Euler Vortex Scales SignedCoefficient ReceiverShootingPhaseInterval OriginalReceiverPhaseRecursion

/-- Original parameters whose relative phase covers a full admissible translate. -/
def Window (a b : ℝ) (m : ℤ) (phase : ℝ→ℝ) : Prop :=
  a<b ∧ ContinuousOn phase (Icc a b) ∧ phase a=psiMinus+(m:ℝ)*Real.pi ∧
    phase b=psiPlus+(m:ℝ)*Real.pi ∧
    phase '' Icc a b=Icc (psiMinus+(m:ℝ)*Real.pi) (psiPlus+(m:ℝ)*Real.pi)

theorem initial : Window psiMinus psiPlus 0 id := by
  obtain ⟨_,_,hI,_⟩ := ReceiverShootingPhaseInterval.properties
  refine ⟨hI,continuous_id.continuousOn,by simp,by simp,?_⟩
  simp only [image_id,Int.cast_zero,zero_mul,add_zero]

theorem admits {a b x : ℝ} {m : ℤ} {phase : ℝ→ℝ} (h : Window a b m phase) (hx : x∈Icc a b) :
    ∃ p∈Icc psiMinus psiPlus,∃ j : ℤ,phase x=p+(j:ℝ)*Real.pi := by
  have hp : phase x∈Icc (psiMinus+(m:ℝ)*Real.pi) (psiPlus+(m:ℝ)*Real.pi) :=
    h.2.2.2.2 ▸ mem_image_of_mem phase hx
  exact ⟨phase x-(m:ℝ)*Real.pi,⟨by linarith only [hp.1],by linarith only [hp.2]⟩,m,by ring⟩

/-- Composing with this map applies a real-parameter uniform estimate
to an interval chosen after the hierarchy scale. On that interval it
preserves the original parameter pointwise. -/
def parameter (a b : ℝ) (h : a≤b) (x : ℝ) : ℝ := projIcc a b h x

theorem continuous_parameter {a b : ℝ} (h : a≤b) : Continuous (parameter a b h) := by
  exact continuous_subtype_val.comp continuous_projIcc

theorem parameter_eq {a b x : ℝ} (h : a≤b) (hx : x∈Icc a b) : parameter a b h x=x := by
  exact congrArg Subtype.val (projIcc_of_mem h hx)

theorem parameter_mem {a b : ℝ} (h : a≤b) (x : ℝ) : parameter a b h x∈Icc a b :=
  (projIcc a b h x).2

def Direction (q L A : ℝ) (k : ℕ) (phase t : ℝ→ℝ) (x : ℝ) : Prop :=
  |phase x-(A-t x/tau q L (k+1)-t x/tau q L k)|≤1/128

def Timing (q L T₀ : ℝ) (n : ℕ) (phase tin tout : ℝ→ℝ) (x : ℝ) : Prop :=
  |tout x/tau q L n-(tin x/tau q L n+T₀-(1/lambda)*Real.log (H (phase x)))|≤7/128

private theorem ratio_time (q L t : ℝ) (k : ℕ) :
    timeRatio q L k*(t/tau q L (k+1))=t/tau q L k := by
  unfold timeRatio
  field_simp [(tau_pos q L k).ne',(tau_pos q L (k+1)).ne']

private theorem direction_at {q L A : ℝ} {k : ℕ} {phase t : ℝ→ℝ} {x : ℝ}
    (h : Direction q L A k phase t x) :
    |phase x-(A-(1+timeRatio q L k)*(t x/tau q L (k+1)))|≤1/128 := by
  simpa only [Direction,add_mul,one_mul,ratio_time,sub_add_eq_sub_sub] using h

/-- The physical rotation is still the original input. The finest time
is zero, or else the finer measured section supplies its direction law. -/
theorem from_measured {q L a b T₀ A' : ℝ} {k : ℕ} {m : ℤ}
    (hq : 3≤q) (hL : 0≤L) (phase next tin tout : ℝ→ℝ) (hW : Window a b m phase)
    (hNext : ContinuousOn next (Icc a b))
    (hTiming : ∀ x∈Icc a b,Timing q L T₀ (k+1) phase tin tout x)
    (hAngle : ∀ x∈Icc a b,Direction q L A' k next tout x)
    (hFine : (∀ x∈Icc a b,tin x=0) ∨ ∃ A : ℝ,∀ x∈Icc a b,Direction q L A (k+1) phase tin x) :
    ∃ a' b' : ℝ,∃ m' : ℤ,a≤a' ∧ b'≤b ∧ Window a' b' m' next := by
  let r := timeRatio q L (k+1)
  let rPrev := timeRatio q L k
  have hr := original_ratios hq hL (k+1)
  have hp := original_ratios hq hL k
  have hResult : ∃ B α : ℝ,0≤α ∧ ∀ x∈Icc a b,
      |next x-(B+α*phase x+logPhase rPrev*Real.log (H (phase x)))|≤1/8 := by
    rcases hFine with hz | ⟨A,hA⟩
    · refine ⟨A'-(1+rPrev)*T₀,0,le_rfl,?_⟩
      intro x hx
      have ht := hTiming x hx
      unfold Timing at ht
      rw [hz x hx,zero_div,zero_add] at ht
      have h := from_finest hp.1 hp.2 ht (direction_at (hAngle x hx))
      simpa only [zero_mul,add_zero] using h.trans (by norm_num : (1:ℝ)/128+2*(7/128)≤1/8)
    · let α := alphaPhase r rPrev
      refine ⟨A'-α*A-(1+rPrev)*T₀,α,(coefficients hr.1 hr.2 hp.1 hp.2).1,?_⟩
      intro x hx
      have ht : |tout x/tau q L (k+1)-(r*(tin x/tau q L (k+2))+T₀-(1/lambda)*Real.log (H (phase x)))|≤7/128 := by
        simpa only [Timing,r,ratio_time] using hTiming x hx
      have h := eliminate hr.1 hr.2 hp.1 hp.2 (direction_at (hA x hx)) ht (direction_at (hAngle x hx))
      exact h.trans (by norm_num : 2*((1:ℝ)/128)+2*(7/128)≤1/8)
  obtain ⟨B,α,hα,hLaw⟩ := hResult
  obtain ⟨m',a',b',ha,hab,hb,ha',hb',hImg⟩ :=
    restrict_original phase next hW.1.le hNext hα (coefficients hr.1 hr.2 hp.1 hp.2).2.2 hW.2.2.1 hW.2.2.2.1 hLaw
  exact ⟨a',b',m',ha,hb,hab,hNext.mono (Icc_subset_Icc ha hb),ha',hb',hImg⟩

end EulerLean.Patch.OriginalPhysicalPhaseRestriction
