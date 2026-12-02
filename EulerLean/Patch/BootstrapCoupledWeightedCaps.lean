import EulerLean.Patch.BootstrapCoupledPrice
import EulerLean.Patch.BootstrapReceiverComponentCaps
import EulerLean.Patch.BootstrapNeutralIntegralPrice

/-! The closed impulse and coarser-maximum Green estimates from their two
actual differential rows. Neither sum uses a provisional auxiliary height. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoupledWeightedCaps
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapCoarserEnvelope SourceNormalizationJetsC1 BootstrapCoupledIntegralRows BootstrapCoupledPrice
open ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral HierarchyQuietSelectedLowerCoordinateC1
open CurrentWeightedDifferenceIntegral BootstrapReceiverComponentCaps ReceiverMaterialSupremum
open scoped Topology

theorem from_rows (M:ℝ) (hM:0≤M) :
    ∃C₀≥(1:ℝ),∀{q L te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n},
      3≤q → Real.log 8≤L → 0≤S → te/tau q L n∈Icc (0:ℝ) 1 →
      At C B h n Φ G te (time te (tau q L n) S) →
      (∀ᵐs∂((volume:Measure ℝ).restrict (Ioo 0 S)),lambda/2≤rate h te n Φ s) →
      (∀s∈Ioo (0:ℝ) S,BootstrapCoarserMaximumTransfer.AtTime h B n Φ G te s M) →
      BootstrapFineImpulseInequality.Bound h B n Φ G te S M →
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G te≤epsilon q L n →
      let v:=values B h n Φ G te S
      let D:=feedback q L n
      let J:=C₀*(epsilon q L n+(eta q L n)^2)+C₀*D*total v
      (v.impulse:ℝ)≤J ∧ (v.coarse:ℝ)≤J := by
  obtain ⟨C₀,hC,green⟩:=BootstrapNeutralIntegralPrice.exists_bound M hM
  refine ⟨C₀,hC,?_⟩
  intro q L te S N n hq h C B Φ G h3 hL hS hs₀ hat hlower hco hxi initial
  let τ:=tau q L n
  let t:=time te τ
  let p:=positionRatio q L n
  let r:=outerRatio q L n
  let A:=τ*Scales.h L^beta q
  let V:=(eta q L n)^2
  let ε:=epsilon q L n
  let d:=feedback q L n
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s)
  let X:=actualImpulse q L te n (tags h) Φ
  let D:=actualDifference q L te n (tags h) Φ
  let Pc:=fun s=>M*BootstrapCoarserMaximumTransfer.price h B n Φ G te s
  let Px:=fun s=>M*impulsePrice h B n Φ G te s
  let a:=rate h te n Φ
  let w:=weight a
  let v:=values B h n Φ G te S
  let F:=total v
  have hτ:0<τ:=tau_pos q L n
  have hε:0≤ε:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hV:0≤V:=sq_nonneg _
  have hr:0≤r:=outer_nonneg q L n
  have hA:0≤A:=mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hp:0≤p:=(positionRatio_pos q L n).le
  have hp1:p≤1:=(positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
  have hF:0≤F:=by dsimp only [F,total,shape];positivity
  have hd:0≤d:=feedback_nonneg q L n
  have hObs:(time te (tau q L n) S-te)/tau q L n=S:=by rw [time,add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hi:IntegrableOn a (Icc 0 S):=by simpa only [hObs] using hat.2.2.1
  obtain ⟨hE,hX,hPc,hPx,ints⟩:=on_prefix hS hat hco hxi
  have caps (s:ℝ) (hs:s∈Ioo (0:ℝ) S):
      let Q:=M*(3*d*F+V)+(M*ε)*(w s*(1+te/τ+s)^4)
      0≤Pc s ∧ 0≤Px s ∧ w s*Pc s≤Q ∧ w s*Px s≤Q:=by
    let J:=ε*(1+t s/τ)^4
    let XX:=‖X s‖
    let DD:=‖D s‖
    let FF:=BootstrapImpulsePrice.fineMaximum p (D s)
    have hJ:0≤J:=mul_nonneg hε (pow_nonneg (by
      change 0≤1+(te+τ*s)/τ
      rw [add_div,mul_div_cancel_left₀ _ hτ.ne']
      linarith only [hs₀.1,hs.1]) 4)
    have hX0:0≤XX:=norm_nonneg _
    have hD0:0≤DD:=norm_nonneg _
    have hE0:0≤E s:=NNReal.coe_nonneg _
    have hFF:0≤FF:=(norm_nonneg _).trans (le_max_left _ _)
    have hpc: M*((r+A)*E s+p^3*FF+p^2*XX+J+V)=Pc s:=rfl
    have hpx: M*(A*XX+p^2*(FF+E s)+J+p^2*V)=Px s:=rfl
    have hpr:=separate (o:=r) (A:=A) (p:=p) (D:=DD) (E:=E s) (X:=XX)
      (V:=V) (J:=J) hr hA hp hp1 hD0 hE0 hX0 hV (fine_le p (D s))
    have hinc:p^2*(DD+E s)+(A+p^2)*XX≤d*(DD+E s+2*XX):=by
      dsimp only [d,feedback]
      change _≤(r+A+p^2)*(DD+E s+2*XX)
      nlinarith only [mul_nonneg (add_nonneg hr hA) (add_nonneg hD0 hE0),mul_nonneg hr hX0,
        mul_nonneg (add_nonneg (add_nonneg hr hA) (sq_nonneg p)) hX0]
    have hw:0≤w s:=(Real.exp_pos _).le
    have wb: w s≤1:=by
      have hh:=ReceiverTriangularAbsorption.original_weight_ratio hS hi hlower ⟨le_rfl,hS⟩ (Ioo_subset_Icc_self hs) hs.1.le
      have hw0:weight a 0=1:=by simp only [weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero]
      rw [hw0,div_one,sub_zero] at hh
      exact hh.trans (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg lambda_pos.le hs.1.le]))
    obtain ⟨_,_,_,hdE,hx⟩:=bounds h3 hL hS hat s (Ioo_subset_Icc_self hs)
    change w s*(DD+E s)≤F at hdE
    change w s*XX≤F at hx
    have hu:w s*(DD+E s+2*XX)≤3*F:=by linarith only [hdE,hx]
    have hage:1+t s/τ=1+te/τ+s:=by
      change 1+(te+τ*s)/τ=_
      rw [add_div,mul_div_cancel_left₀ _ hτ.ne'];ring
    have hpP {y:ℝ} (hy:y≤d*(DD+E s+2*XX)+J+V):
        w s*(M*y)≤M*(3*d*F+V)+(M*ε)*(w s*(1+te/τ+s)^4):=by
      dsimp only [J] at hy
      rw [hage] at hy
      have hmajor:=mul_le_mul_of_nonneg_left hy hw
      have hdw:=mul_le_mul_of_nonneg_left hu hd
      have hvw:=mul_le_of_le_one_left hV wb
      have hc:w s*y≤3*d*F+V+ε*(w s*(1+te/τ+s)^4):=by nlinarith only [hmajor,hdw,hvw]
      exact (show w s*(M*y)=M*(w s*y) by ring).trans_le ((mul_le_mul_of_nonneg_left hc hM).trans_eq (by ring))
    rw [←hpc,←hpx]
    refine ⟨by positivity,by positivity,hpP hpr.1,?_⟩
    exact hpP (hpr.2.trans (add_le_add (add_le_add hinc le_rfl) le_rfl))
  have hW:=ReceiverFineFeedbackPayment.entry_components q L B.κ B.Λ te n (tags h) Φ G
  have hXi0:‖X 0‖≤ε:=hW.2.2.2.2.1.trans initial
  have hE0:E 0≤ε:=by simpa only [E,t,time,mul_zero,add_zero] using hW.2.2.2.2.2.trans initial
  have xc:=green (Y:=fun s=>‖X s‖) (P:=Px) hS hs₀ hε hV hd hF hi hlower hPx (fun s hs=>(caps s hs).2.1)
    ⟨norm_nonneg _,hXi0⟩ (fun u hu=>(ints u hu).2) (fun u hu=>(caps u hu).2.2.2)
  have ec:=green (Y:=E) (P:=Pc) hS hs₀ hε hV hd hF hi hlower hPc (fun s hs=>(caps s hs).1)
    ⟨NNReal.coe_nonneg _,hE0⟩ (fun u hu=>(ints u hu).1) (fun u hu=>(caps u hu).2.2.1)
  refine ⟨(norm_le_iff (x:=X) hS hi hX).mpr xc,(norm_le_iff (x:=E) hS hi hE).mpr ?_⟩
  intro s hs
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0≤E s from NNReal.coe_nonneg _)] using ec s hs

end EulerLean.Patch.BootstrapCoupledWeightedCaps
