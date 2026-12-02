import EulerLean.Scales.ChooseL

/-! The physical schedule (6.14) excludes the finest index. Its
initial section is at physical zero. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.OriginalSectionSchedule
open Filter
open scoped Topology

/-- The sum in (6.14), with an empty top schedule. -/
def duration (q L : ℝ) (n N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico n N,tau q L j*(1+ell q L j)

theorem top (q L : ℝ) (N : ℕ) : duration q L N N=0 := by simp [duration]

/-- The exact finite schedule bounds the inclusive estimates used in
the clock and comparison lemmas. -/
theorem le_inclusive {q L : ℝ} (hq : 3≤q) (hL : Real.log 8≤L) (n N : ℕ) :
    duration q L n N ≤ ∑ j ∈ Finset.Icc n N,tau q L j*(1+ell q L j) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (fun j hj=>Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2.le⟩)
  intro j _ _
  exact mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg hq hL j))

/-- One actual receiver interval followed by its transverse arc advances
the previous bound by just the n-th summand. -/
theorem advance {q L Cexit Tplus Csched te v sArc : ℝ} {n N : ℕ}
    (hq : 3≤q) (hL : Real.log 8≤L) (hn : n<N) (hArc : 0≤Tplus) (hC : Cexit+Tplus≤Csched)
    (hEntry : te≤Csched*duration q L (n+1) N) (hv : v≤Cexit*(1+ell q L n)) (hs : sArc≤Tplus) :
    te+tau q L n*(v+sArc)≤Csched*duration q L n N := by
  have hEll := ell_nonneg hq hL n
  have h1 : Tplus ≤ Tplus*(1+ell q L n) := by linarith only [mul_nonneg hArc hEll]
  have hNative : v+sArc≤Csched*(1+ell q L n) := calc
    _ ≤ Cexit*(1+ell q L n)+Tplus*(1+ell q L n) := add_le_add hv (hs.trans h1)
    _ = (Cexit+Tplus)*(1+ell q L n) := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hC (add_nonneg zero_le_one hEll)
  have hRec : duration q L n N=tau q L n*(1+ell q L n)+duration q L (n+1) N := by
    unfold duration
    exact Finset.sum_eq_sum_Ico_succ_bot hn _
  calc
    _ ≤ Csched*duration q L (n+1) N+tau q L n*(Csched*(1+ell q L n)) :=
      add_le_add hEntry (mul_le_mul_of_nonneg_left hNative (tau_pos q L n).le)
    _ = _ := by rw [hRec];ring

/-- Every finite physical deadline fits strictly inside the unit slab at
one scale chosen after the schedule constant and before the cutoff. -/
theorem eventually_inside_unit {q Csched : ℝ} (hq : 3≤q) (hC : 0≤Csched) :
    ∀ᶠ L : ℝ in atTop,∀ n N : ℕ,Csched*duration q L n N<1 := by
  have ht := (weighted_time_sum_tendsto hq).const_mul Csched
  rw [mul_zero] at ht
  filter_upwards [eventually_scale_admissible hq,ht.eventually (gt_mem_nhds zero_lt_one)] with L hL hTotal
  intro n N
  have hsum := (summable_weighted_time hq hL.1 hL.2).sum_le_tsum (Finset.Ico n N)
    (fun j _=>mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg hq hL.1 j)))
  exact (mul_le_mul_of_nonneg_left hsum hC).trans_lt hTotal

end EulerLean.Scales.OriginalSectionSchedule
