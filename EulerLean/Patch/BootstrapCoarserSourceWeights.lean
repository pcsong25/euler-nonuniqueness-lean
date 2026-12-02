import EulerLean.Patch.BootstrapDonorTails
import EulerLean.Patch.ActualCoarseAlignedCenterPreliminaryPayment

/-! The complete source sums in the coarser graph, centroid and impulse
rows of (5.10), measured at the original physical age of both histories. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoarserSourceWeights
open Set MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry Definition41
open HierarchyQuietSelectedNeutralUpperC1

def coefficient (C:Constants) (r:Reference) : ℝ :=
  64*BootstrapDonorTails.impulseCoefficient C r+384*BootstrapDonorCost.coefficient C r

theorem positive (C:Constants) (r:Reference) : 0<coefficient C r := by
  have hcost:=BootstrapDonorCost.coefficient_pos C r
  unfold coefficient BootstrapDonorTails.impulseCoefficient
  positivity

theorem both_histories_of_zero {q L t H:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) (hzero : BootstrapDonorImpulse.InitiallyZero h)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hl:Real.log 8≤L) (hscale:Real.log 2≤3*alpha q*L) (ht:t∈Icc (0:ℝ) H) (n:ℕ) :
    ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n (canonicalTags h) 16 96 ≤
      coefficient C r*epsilon q L n*(1+t/tau q L n)^2 := by
  let τ:=tau q L n
  let s:=t/τ
  let ρ:=timeRatio q L n
  let ε:=epsilon q L n
  let p:=positionRatio q L n
  let CI:=BootstrapDonorTails.impulseCoefficient C r
  let CB:=BootstrapDonorCost.coefficient C r
  let μ:=canonicalTags h
  have hCB:0≤CB:=(BootstrapDonorCost.coefficient_pos C r).le
  have hCI:0≤CI:=by dsimp only [CI,BootstrapDonorTails.impulseCoefficient];positivity
  have hs:0≤s:=div_nonneg ht.1 (tau_pos q L n).le
  have he:0≤ε:=(epsilon_pos (L_pos_of_log_eight_le hl) q n).le
  have hr:ρ≤1:=(div_le_one (tau_pos q L n)).mpr
    (HierarchyNeutralTailClock.tau_le hg.1 (L_pos_of_log_eight_le hl).le (Nat.le_succ n))
  have hpow:p^2≤1:=pow_le_one₀ (positionRatio_pos q L n).le ((positionRatio_le_one_eighth hg.1 hl n).trans (by norm_num))
  have hIbase:p^2*(ρ*s+s^2)≤(1+s)^2:=by
    apply (mul_le_of_le_one_left (add_nonneg (mul_nonneg (timeRatio_pos q L n).le hs) (sq_nonneg _)) hpow).trans
    nlinarith only [mul_le_of_le_one_left hs hr,hs]
  have hCbase:ρ+s≤(1+s)^2:=by nlinarith only [hr,hs,sq_nonneg s]
  let b:=fun mode:Fin 2=>16*(τ/(R L n)^3)*(∑j∈Finset.Ico (n+1) (N+1),‖impulse q L (μ mode) j t‖)+
    96*(τ/(R L n)^4)*(∑j∈Finset.Ico (n+1) (N+1),Gamma q L j*groupedCost (μ mode) j t)
  have one (mode:Fin 2):b mode≤(32*CI+192*CB)*ε*(1+s)^2:=by
    have hw:=DeepNeutralTail.weights hg.1 hl hCI hCB ht.1 ht.1 n n N
      (fun j=>‖impulse q L (μ mode) j t‖) (fun j=>groupedCost (μ mode) j t)
      (fun j hj=>(BootstrapDonorImpulse.growth_of_zero hg hzero hu hδ ha hk hl hscale mode
        (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht).trans_eq
        (by dsimp only [CI,BootstrapDonorTails.impulseCoefficient,BootstrapDonorImpulse.hessian];ring))
      (fun j hj=>BootstrapDonorCost.all hg hu hδ ha hk mode (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2) ht)
    simp only [div_self (Gamma_pos q L (n+1)).ne',one_pow,
      div_self (Real.rpow_pos_of_pos (R_pos L n) (nu q-3)).ne',mul_one] at hw
    have hI:τ/(R L n)^3*(∑j∈Finset.Ico (n+1) (N+1),‖impulse q L (μ mode) j t‖)≤2*CI*ε*(1+s)^2:=
      hw.1.trans ((by ring : 2*CI*ε*p^2*(ρ*s+s^2)=2*CI*ε*(p^2*(ρ*s+s^2))).le.trans
        (mul_le_mul_of_nonneg_left hIbase (by positivity)))
    have hC:τ/(R L n)^4*(∑j∈Finset.Ico (n+1) (N+1),Gamma q L j*groupedCost (μ mode) j t)≤2*CB*ε*(1+s)^2:=
      hw.2.trans (mul_le_mul_of_nonneg_left hCbase (by positivity))
    dsimp only [b]
    linarith only [hI,hC]
  change (∑mode:Fin 2,b mode)≤coefficient C r*ε*(1+s)^2
  rw [Fin.sum_univ_two]
  change _≤(64*CI+384*CB)*ε*(1+s)^2
  linarith only [one 0,one 1]

theorem both_histories {q L t H:ℝ} {N:ℕ} {hq:1<q} {h:Pair q L N hq}
    {C:Constants} {B:BootstrapRegimeComparison.Constants} {r:Reference}
    (hg:Regime C B r h H) {P ψ:ℝ} {w:VortexState} (hp:Prepared h P w ψ)
    (hu:2*C.hStar≤1/16) (hδ:C.δstar≤1/16) (ha:C.δarc≤1/128) (hk:4≤C.c₀*C.Kout)
    (hl:Real.log 8≤L) (hscale:Real.log 2≤3*alpha q*L) (ht:t∈Icc (0:ℝ) H) (n:ℕ) :
    ActualCoarseAlignedCenterPreliminaryPayment.tail q L t (fun _=>N) n (canonicalTags h) 16 96 ≤
      coefficient C r*epsilon q L n*(1+t/tau q L n)^2 := by
  exact both_histories_of_zero hg (BootstrapDonorImpulse.initiallyZero_of_prepared hg hp) hu hδ ha hk hl hscale ht n

end EulerLean.Patch.BootstrapCoarserSourceWeights
