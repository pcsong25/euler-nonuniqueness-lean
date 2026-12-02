import EulerLean.Patch.BootstrapAlignedCenterRate
import EulerLean.Patch.BootstrapCoarserGraphRows
import EulerLean.Patch.BootstrapCoarserParameterRate

/-! One source envelope for every coarser relative center, chart and graph
in (5.10). The outer time ratio is zero at the first level of the hierarchy. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserEnvelope
open Set Filter Real Vortex Scales BootstrapCoarserGraphHistory
open private analyticBound from EulerLean.Patch.BootstrapCoarserGraphHistory

def outerRatio (q L:ℝ) : ℕ→ℝ
  | 0=>0
  | n+1=>timeRatio q L n

theorem outer_nonneg (q L:ℝ) (n:ℕ) : 0≤outerRatio q L n := by
  cases n with
  | zero=>exact le_rfl
  | succ n=>exact (timeRatio_pos q L n).le

def envelope (q L:ℝ) (n:ℕ) (E F Xi Tail:ℝ) : ℝ :=
  (outerRatio q L n+tau q L n*Scales.h L^beta q)*E+(positionRatio q L n)^3*F+
    (positionRatio q L n)^2*Xi+(eta q L n)^2+Tail

private def gap : ℝ := HierarchyCentroidAverage.hessianConstant (1/8)/4+12/(1/8:ℝ)^3

private def weights (K:Parameters) (Cf Cc Cg Cv P:ℝ) : List ℝ :=
  [P,ActualCoarseAlignedCenterPreliminaryPayment.feedback analyticBound K.Cg K.Cy K.Cp,
    64*K.Cg*Cf+(1064+256*BootstrapQuietOffsetGrowth.coefficient)*Cc,8,(22528*K.Cg+16*gap+7680)*Cv,K.Cg+1,
    ActualCoarseGraphPayment.feedback K.Cg K.Cy (1/2),64*K.Cg*Cg,22528*K.Cg*Cv,K.Cg]

def coefficient (K:Parameters) (Cf Cc Cg Cv P:ℝ) : ℝ := (weights K Cf Cc Cg Cv P).foldr max 1

private theorem le_fold {a:ℝ} {l:List ℝ} (ha:a∈l) : a≤l.foldr max 1 := by
  induction l with
  | nil=>simp at ha
  | cons c l ih=>
    rcases List.mem_cons.mp ha with he|ht
    · rw [he]
      exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

theorem coefficient_ge_one (K:Parameters) (Cf Cc Cg Cv P:ℝ) : 1≤coefficient K Cf Cc Cg Cv P := by
  unfold coefficient
  generalize weights K Cf Cc Cg Cv P=l
  induction l with
  | nil=>exact le_rfl
  | cons c l ih=>exact ih.trans (le_max_right _ _)

private theorem combine {a b c d e M x y z w u:ℝ}
    (ha:a≤M) (hb:b≤M) (hc:c≤M) (hd:d≤M) (he:e≤M) (hx:0≤x) (hy:0≤y) (hz:0≤z) (hw:0≤w) (hu:0≤u) :
    a*x+b*y+c*z+d*w+e*u≤M*(x+y+z+w+u) := by
  rw [mul_add,mul_add,mul_add,mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ha hx)
    (mul_le_mul_of_nonneg_right hb hy)) (mul_le_mul_of_nonneg_right hc hz)) (mul_le_mul_of_nonneg_right hd hw))
    (mul_le_mul_of_nonneg_right he hu)

theorem rows {q L E F Xi Tail:ℝ} (h3:3≤q) (hL:Real.log 8≤L) (n:ℕ) (j:Fin n)
    (K:Parameters) (Cf Cc Cg Cv P:ℝ) (hE:0≤E) (hF:0≤F) (hXi:0≤Xi) (hTail:0≤Tail) :
    let M:=coefficient K Cf Cc Cg Cv P
    let B:=M*envelope q L n E F Xi Tail
    ActualCoarseAlignedCenterSharpPayment.price q L analyticBound K.Cg K.Cy K.Cp Cf Cv Cc
      BootstrapQuietOffsetGrowth.coefficient gap n j E F Xi Tail ≤ B ∧
    P*((tau q L n/tau q L j+tau q L n*Scales.h L^beta q)*E+(positionRatio q L n)^3*F+(eta q L n)^2+Tail)≤ B ∧
    ActualCoarseGraphPayment.price q L K.Cg K.Cy (1/2) Cg Cv n E F Tail ≤ B := by
  let M:=coefficient K Cf Cc Cg Cv P
  let x:=(tau q L n/tau q L j+tau q L n*Scales.h L^beta q)*E
  let X:=(outerRatio q L n+tau q L n*Scales.h L^beta q)*E
  let y:=(positionRatio q L n)^3*F
  let z:=(positionRatio q L n)^2*Xi
  let w:=(eta q L n)^2
  have ht:=tau_pos q L n
  have hp:0≤positionRatio q L n:=(positionRatio_pos q L n).le
  have hA:0≤tau q L n*Scales.h L^beta q:=mul_nonneg ht.le (Real.rpow_nonneg (h_pos L).le _)
  have hx:0≤x:=mul_nonneg (add_nonneg (div_nonneg ht.le (tau_pos q L j).le) hA) hE
  have hX:0≤X:=mul_nonneg (add_nonneg (outer_nonneg ..) hA) hE
  have hy:0≤y:=mul_nonneg (pow_nonneg hp _) hF
  have hz:0≤z:=mul_nonneg (sq_nonneg _) hXi
  have hw:0≤w:=sq_nonneg _
  have hn:0<n:=Nat.zero_lt_of_lt j.isLt
  have ho:outerRatio q L n=tau q L n/tau q L (n-1):=by cases n <;> first | omega | rfl
  have hXr:x≤X:=by
    dsimp only [x,X]
    rw [ho]
    exact mul_le_mul_of_nonneg_right (add_le_add (div_le_div_of_nonneg_left ht.le (tau_pos q L (n-1))
      (HierarchyNeutralTailClock.tau_le h3 (L_pos_of_log_eight_le hL).le (Nat.le_pred_of_lt j.isLt))) le_rfl) hE
  have hm:0≤M:=zero_le_one.trans (coefficient_ge_one ..)
  have cap (a:ℝ) (ha:a∈weights K Cf Cc Cg Cv P):a≤M:=le_fold ha
  have hem:x+y+z+w+Tail≤envelope q L n E F Xi Tail:=by
    exact add_le_add (add_le_add (add_le_add (add_le_add hXr le_rfl) le_rfl) le_rfl) le_rfl
  refine ⟨?_,?_,?_⟩
  · have hc:=combine (cap (ActualCoarseAlignedCenterPreliminaryPayment.feedback analyticBound K.Cg K.Cy K.Cp) (by simp [weights]))
      (cap (64*K.Cg*Cf+(1064+256*BootstrapQuietOffsetGrowth.coefficient)*Cc) (by simp [weights]))
      (cap 8 (by simp [weights])) (cap ((22528*K.Cg+16*gap+7680)*Cv) (by simp [weights]))
      (cap (K.Cg+1) (by simp [weights])) hx hy hz hw hTail
    apply le_trans _ (mul_le_mul_of_nonneg_left hem hm)
    simpa only [ActualCoarseAlignedCenterSharpPayment.price,x,y,z,w,mul_assoc] using hc
  · have hP:P≤M:=cap P (by simp [weights])
    have hc:=combine hP hP hm hP hP hx hy hz hw hTail
    apply le_trans _ (mul_le_mul_of_nonneg_left hem hm)
    simpa only [mul_add,mul_zero,zero_mul,add_zero,x,y,z,w,mul_assoc] using hc
  · have hc:=combine (cap (ActualCoarseGraphPayment.feedback K.Cg K.Cy (1/2)) (by simp [weights]))
      (cap (64*K.Cg*Cg) (by simp [weights])) hm (cap (22528*K.Cg*Cv) (by simp [weights]))
      (cap K.Cg (by simp [weights])) hX hy hz hw hTail
    simpa only [envelope,ActualCoarseGraphPayment.price,X,y,z,w,ho,zero_mul,add_zero,mul_assoc] using hc

end EulerLean.Patch.BootstrapCoarserEnvelope
