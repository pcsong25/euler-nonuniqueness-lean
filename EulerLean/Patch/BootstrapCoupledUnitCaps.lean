import EulerLean.Patch.BootstrapUnitIntegralPrice
import EulerLean.Patch.BootstrapAuxiliaryScale
import EulerLean.Patch.BootstrapUnweightedReceiverCaps

/-! The coarser and scaled-impulse estimates on an unweighted closed receiver
clock. The feedback from the shape and real phase into the impulse is quadratic
in the position ratio, including when the preceding clock ratio is larger. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapCoupledUnitCaps
open Set Filter MeasureTheory Euler Vortex Scales BootstrapFinitePair BootstrapRegimeComparison
open BootstrapCoarserEnvelope SourceNormalizationJetsC1 BootstrapCoupledIntegralRows BootstrapCoupledPrice
open ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral HierarchyQuietSelectedLowerCoordinateC1
open CurrentWeightedDifferenceIntegral ReceiverMaterialSupremum
open OriginalUnweightedFineFeedback (auxiliary)
open BootstrapUnweightedReceiverCaps BootstrapAuxiliaryScale BootstrapUnitIntegralPrice
open scoped Topology

theorem from_rows (M:ℝ) (hM:0≤M) :
    ∃C₀≥(1:ℝ),∀{q L te S:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
      {C:BootstrapRegimeGeometry.Constants} {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n},
      3≤q → Real.log 8≤L → 0≤S → te/tau q L n∈Icc (0:ℝ) 1 →
      (∀s∈Icc (0:ℝ) S,At C B h n Φ G te (time te (tau q L n) s)) →
      (∀s∈Ioo (0:ℝ) S,BootstrapCoarserMaximumTransfer.AtTime h B n Φ G te s M) →
      BootstrapFineImpulseInequality.Bound h B n Φ G te S M →
      PresectionEntryDiscrepancy.size q L B.κ B.Λ n (tags h) Φ G te≤epsilon q L n →
      let v:=values B h n Φ G te S
      let Z:=C.hStar+(auxiliary v:ℝ)+v.angle
      let T:=1+S
      let J:=C₀*(epsilon q L n+(eta q L n)^2)*T^5
      (v.coarse:ℝ)≤J+C₀*T*base q L n*(Z+v.impulse) ∧
      (v.impulse:ℝ)≤J+C₀*(positionRatio q L n)^2*T*Z+C₀*T*base q L n*v.impulse := by
  let C₀:=1+16*M
  have hC:1≤C₀:=by dsimp only [C₀];linarith only [hM]
  refine ⟨C₀,hC,?_⟩
  intro q L te S N n hq h C B Φ G h3 hL hS hage hats hco hxi initial
  let τ:=tau q L n
  let t:=time te τ
  let p:=positionRatio q L n
  let r:=outerRatio q L n
  let A:=τ*Scales.h L^beta q
  let V:=(eta q L n)^2
  let ε:=epsilon q L n
  let e:=ε+V
  let b:=base q L n
  let T:=1+S
  let E:=fun s=>coordinateMaximum q L B.κ B.Λ (tags h) n Φ G (t s)
  let X:=actualImpulse q L te n (tags h) Φ
  let D:=actualDifference q L te n (tags h) Φ
  let Pc:=fun s=>M*BootstrapCoarserMaximumTransfer.price h B n Φ G te s
  let Px:=fun s=>M*impulsePrice h B n Φ G te s
  let v:=values B h n Φ G te S
  let Z:=C.hStar+(auxiliary v:ℝ)+v.angle
  let I:ℝ:=v.impulse
  have hτ:0<τ:=tau_pos q L n
  have hε:0≤ε:=(epsilon_pos (L_pos_of_log_eight_le hL) q n).le
  have hV:0≤V:=sq_nonneg _
  have he:0≤e:=add_nonneg hε hV
  have hr:0≤r:=outer_nonneg q L n
  have hA:0≤A:=mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)
  have hp:0≤p:=(positionRatio_pos q L n).le
  have hp1:p≤1:=(positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
  obtain ⟨hb,hd,_⟩:=BootstrapAuxiliaryScale.bounds q L n
  change r+A+p^2≤b at hd
  have hb':A+2*p^2≤2*b:=by linarith only [hd,hr,hA]
  obtain ⟨hu,points⟩:=caps h3 hL hS hats
  have hh:0≤C.hStar:=v.expanding.coe_nonneg.trans hu
  have hZ:0≤Z:=add_nonneg (add_nonneg hh (auxiliary v).coe_nonneg) v.angle.coe_nonneg
  have hI:0≤I:=v.impulse.coe_nonneg
  have hZI:0≤Z+I:=add_nonneg hZ hI
  have hT:0≤T:=by dsimp only [T];linarith only [hS]
  have htotal:= (size hu).1
  have PcB (s:ℝ) (hs:s∈Icc (0:ℝ) S):
      Pc s≤M*((3*b)*(Z+I)+0+16*e*T^4) ∧ Px s≤M*((2*b)*I+p^2*Z+16*e*T^4):=by
    let J:=ε*(1+t s/τ)^4
    let XX:=‖X s‖
    let DD:=‖D s‖
    let FF:=BootstrapImpulsePrice.fineMaximum p (D s)
    have hX0:0≤XX:=norm_nonneg _
    have hD0:0≤DD:=norm_nonneg _
    have hE0:0≤E s:=NNReal.coe_nonneg _
    have hpc: M*((r+A)*E s+p^3*FF+p^2*XX+J+V)=Pc s:=rfl
    have hpx: M*(A*XX+p^2*(FF+E s)+J+p^2*V)=Px s:=rfl
    have hpr:=separate (o:=r) (A:=A) (p:=p) (D:=DD) (E:=E s) (X:=XX)
      (V:=V) (J:=J) hr hA hp hp1 hD0 hE0 hX0 hV (fine_le p (D s))
    obtain ⟨_,_,_,_,hX,_,hDE⟩:=points s hs
    change XX≤I at hX
    have hDE':DD+E s≤Z+I:=hDE.trans htotal
    have hsum:DD+E s+2*XX≤3*(Z+I):=by linarith only [hDE',hX,hZ]
    have hcc:=mul_le_mul hd hsum (by positivity :0≤DD+E s+2*XX) hb
    have hxx:=mul_le_mul_of_nonneg_left hX (add_nonneg hA (sq_nonneg p))
    have ht:1+t s/τ=1+te/τ+s:=by
      change 1+(te+τ*s)/τ=_
      rw [add_div,mul_div_cancel_left₀ _ hτ.ne'];ring
    have hpoly:J+V≤16*e*T^4:=by
      dsimp only [J];rw [ht];exact polynomial hs hage hε hV
    rw [←hpc,←hpx]
    constructor <;> apply mul_le_mul_of_nonneg_left _ hM
    · nlinarith only [hpr.1,hcc,hpoly]
    · nlinarith only [hpr.2,mul_le_mul_of_nonneg_left hDE' (sq_nonneg p),hxx,
        mul_le_mul_of_nonneg_right hb' hI,hpoly]
  obtain ⟨hE,hX,hPc,hPx,ints⟩:=on_prefix hS (hats S ⟨hS,le_rfl⟩) hco hxi
  have hi:IntegrableOn (fun _:ℝ=>(0:ℝ)) (Icc 0 S):=(intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hW:=ReceiverFineFeedbackPayment.entry_components q L B.κ B.Λ te n (tags h) Φ G
  have hXi0:‖X 0‖≤e:=(hW.2.2.2.2.1.trans initial).trans (le_add_of_nonneg_right hV)
  have hE0:E 0≤e:=by simpa only [E,t,time,mul_zero,add_zero] using (hW.2.2.2.2.2.trans initial).trans (le_add_of_nonneg_right hV)
  have c:=from_majorant (f:=E) (P:=Pc) (by positivity) hPc (fun s hs=>(ints s hs).1) (fun s hs=>(PcB s hs).1)
  have x:=from_majorant (f:=fun s=>‖X s‖) (P:=Px) (by positivity) hPx (fun s hs=>(ints s hs).2) (fun s hs=>(PcB s hs).2)
  have c₀:=integrate (c:=3*b) (F:=0) hM hS he (by positivity) hZI le_rfl hE0
  have x₀:=integrate (c:=2*b) (F:=p^2*Z) hM hS he (by positivity) hI (mul_nonneg (sq_nonneg _) hZ) hXi0
  have h₃:3*M≤C₀:=by dsimp only [C₀];linarith only [hM]
  have h₂:2*M≤C₀:=by dsimp only [C₀];linarith only [hM]
  have h₁:M≤C₀:=by dsimp only [C₀];linarith only [hM]
  constructor
  · apply (norm_le_iff hS hi hE).mpr
    intro s hs
    simp only [weight_zero,one_mul,Real.norm_eq_abs]
    change |E s|≤_
    rw [abs_of_nonneg (show 0≤E s from NNReal.coe_nonneg _)]
    change E s≤C₀*e*T^5+C₀*T*b*(Z+I)
    have paid: E s≤C₀*e*T^5+(M*T)*((3*b)*(Z+I)+0):=(c s hs).trans c₀
    nlinarith only [paid,mul_le_mul_of_nonneg_right h₃ (mul_nonneg (mul_nonneg hT hb) hZI)]
  · apply (norm_le_iff hS hi hX).mpr
    intro s hs
    simp only [weight_zero,one_mul]
    change ‖X s‖≤C₀*e*T^5+C₀*p^2*T*Z+C₀*T*b*I
    have paid: ‖X s‖≤C₀*e*T^5+(M*T)*((2*b)*I+p^2*Z):=(x s hs).trans x₀
    nlinarith only [paid,mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hT hb) hI),
      mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg (sq_nonneg p) hT) hZ)]

end EulerLean.Patch.BootstrapCoupledUnitCaps
