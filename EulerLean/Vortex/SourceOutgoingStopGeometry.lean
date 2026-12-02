import EulerLean.Vortex.GeneralPairs

/-!
# The literal six-stop outgoing monitor

Source PDF41--42,80--81. One nested maximum records the physical core
radius and BOTH actual neutral-pair annuli and the quarter-linear pair
separation. All denominators are FIXED positive constants, never a
possibly vanishing current length. The weak and strict level sets are
exact, and genuine continuous input paths give a continuous monitor.
No flow, carrier identity, hitting time, improvement or PDE law is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingStopGeometry
open Set ConfigurationField GeneralPairs

def monitor (d R ap K : ℝ) (σ : ℝ→ℝ) (y : ℝ→Configuration) (s : ℝ) : ℝ :=
  max (σ s/(d*R))
    (max (2-‖d₁ (y s)‖/ap)
      (max (‖d₁ (y s)‖/2)
        (max (2-‖d₂ (y s)‖/ap)
          (max (‖d₂ (y s)‖/2) (1+((K+s)/4-‖q (y s)‖)/K)))))

private theorem lower_le_iff {ap : ℝ} (hap : 0<ap) (v : ℝ) :
    2-v/ap≤1 ↔ ap≤v := by
  rw [sub_le_iff_le_add,show (2:ℝ)=1+1 by norm_num,
    add_le_add_iff_left,le_div_iff₀ hap,one_mul]

private theorem lower_lt_iff {ap : ℝ} (hap : 0<ap) (v : ℝ) :
    2-v/ap<1 ↔ ap<v := by
  rw [sub_lt_iff_lt_add,show (2:ℝ)=1+1 by norm_num,
    add_lt_add_iff_left,lt_div_iff₀ hap,one_mul]

private theorem gap_le_iff {K : ℝ} (hK : 0<K) (D Q : ℝ) :
    1+(D-Q)/K≤1 ↔ D≤Q := by
  rw [add_le_iff_nonpos_right,div_le_iff₀ hK,zero_mul,sub_nonpos]

private theorem gap_lt_iff {K : ℝ} (hK : 0<K) (D Q : ℝ) :
    1+(D-Q)/K<1 ↔ D<Q := by
  rw [add_lt_iff_neg_left,div_lt_iff₀ hK,zero_mul,sub_neg]

theorem le_one_iff {d R ap K : ℝ} (hd : 0<d) (hR : 0<R)
    (hap : 0<ap) (hK : 0<K) (σ : ℝ→ℝ) (y : ℝ→Configuration) (s : ℝ) :
    monitor d R ap K σ y s≤1 ↔
      σ s≤d*R ∧ (ap≤‖d₁ (y s)‖ ∧ ‖d₁ (y s)‖≤2) ∧
        (ap≤‖d₂ (y s)‖ ∧ ‖d₂ (y s)‖≤2) ∧ (K+s)/4≤‖q (y s)‖ := by
  simp only [monitor,max_le_iff,lower_le_iff hap,gap_le_iff hK,
    div_le_iff₀ (mul_pos hd hR),div_le_iff₀ (by norm_num : (0:ℝ)<2),one_mul,and_assoc]

theorem lt_one_iff {d R ap K : ℝ} (hd : 0<d) (hR : 0<R)
    (hap : 0<ap) (hK : 0<K) (σ : ℝ→ℝ) (y : ℝ→Configuration) (s : ℝ) :
    monitor d R ap K σ y s<1 ↔
      σ s<d*R ∧ (ap<‖d₁ (y s)‖ ∧ ‖d₁ (y s)‖<2) ∧
        (ap<‖d₂ (y s)‖ ∧ ‖d₂ (y s)‖<2) ∧ (K+s)/4<‖q (y s)‖ := by
  simp only [monitor,max_lt_iff,lower_lt_iff hap,gap_lt_iff hK,
    div_lt_iff₀ (mul_pos hd hR),div_lt_iff₀ (by norm_num : (0:ℝ)<2),one_mul,and_assoc]

theorem continuousOn {S : ℝ} {σ : ℝ→ℝ} {y : ℝ→Configuration}
    (hσ : ContinuousOn σ (Icc (0:ℝ) S)) (hy : ContinuousOn y (Icc (0:ℝ) S))
    (d R ap K : ℝ) : ContinuousOn (monitor d R ap K σ y) (Icc (0:ℝ) S) := by
  have hc (i : Fin 4) : ContinuousOn (fun s=>y s i) (Icc (0:ℝ) S) :=
    (continuous_apply i).comp_continuousOn hy
  have hd₁ : ContinuousOn (fun s=>d₁ (y s)) (Icc (0:ℝ) S) := (hc 0).sub (hc 2)
  have hd₂ : ContinuousOn (fun s=>d₂ (y s)) (Icc (0:ℝ) S) := (hc 1).sub (hc 3)
  have hq : ContinuousOn (fun s=>q (y s)) (Icc (0:ℝ) S) :=
    (((hc 0).add (hc 2)).div_const 2).sub (((hc 1).add (hc 3)).div_const 2)
  unfold monitor
  fun_prop

end EulerLean.Vortex.SourceOutgoingStopGeometry
