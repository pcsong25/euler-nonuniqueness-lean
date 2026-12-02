import EulerLean.Patch.ActualCoarseAlignedCenterPreliminaryPayment
import EulerLean.Patch.HierarchyFineObserverCoefficients
import EulerLean.Patch.HierarchyQuietSelectedScaledPhaseC1
import EulerLean.Patch.HierarchyQuietSelectedLowerCoordinateC1
import EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1

/-! Sharp observing-index coefficients for the actual aligned-center row.
The quiet offset uses its proved original-zero growth, never an assumed
small offset. The fine Hessian sum keeps its observing-n scale. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseFineObserverSharpPayment
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open HierarchyQuietSelectedScaledPhaseC1 HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedLowerCoordinateC1

theorem positionRatio_le_tau {q L : ℝ} (hq : 3 ≤ q) (hL : 0 ≤ L) (n : ℕ) :
    positionRatio q L n ≤ tau q L n := by
  rw [positionRatio_eq_exp hq, tau_eq_exp]
  apply Real.exp_le_exp.mpr
  have hδ := delta_le_one_div_thirty hq
  have hα := alpha_pos hq
  have hcoef : 0 ≤ 1-delta q+alpha q*(n:ℝ)^2 := by
    nlinarith only [hδ,mul_nonneg hα.le (sq_nonneg (n:ℝ))]
  nlinarith only [mul_nonneg hL hcoef]

/-- The genuine quiet original-age packet pays its actual offset by p_n²
on the whole original physical unit interval, without a new threshold. -/
theorem quiet_offset_bound {q L Cevt : ℝ} {N : ℕ}
    (hq : 3 ≤ q) (hL : 0 ≤ L) (hC : 0 ≤ Cevt)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (hQuiet : QuietOffsetGrowthData q L Cevt N μ)
    (n : Fin (N+1)) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖offset q L n μ t‖ ≤ Cevt*(positionRatio q L n)^2 := by
  have hGrowth := (hQuiet n t ht).2.1
  have hp : 0 < positionRatio q L n := positionRatio_pos q L n
  have hτ : 0 < tau q L n := tau_pos q L n
  have hpt : positionRatio q L n*(t/tau q L n) ≤ 1 := by
    have h0 : positionRatio q L n*t ≤ tau q L n :=
      (mul_le_of_le_one_right hp.le ht.2).trans (positionRatio_le_tau hq hL n)
    calc
      _ = (positionRatio q L n*t)/tau q L n := by ring
      _ ≤ 1 := (div_le_iff₀ hτ).mpr (by simpa only [one_mul] using h0)
  calc
    _ ≤ positionRatio q L n*(Cevt*(positionRatio q L n)^2)*(t/tau q L n) := hGrowth
    _ = (Cevt*(positionRatio q L n)^2)*(positionRatio q L n*(t/tau q L n)) := by ring
    _ ≤ Cevt*(positionRatio q L n)^2 := mul_le_of_le_one_right (by positivity) hpt

/-- The weighted actual quiet axes contribution is cubic in p_n.
The different offset-difference/impulse contribution is not included. -/
theorem quiet_axis_payment {q L Cevt Q : ℝ} {N n k : ℕ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hC : 0 ≤ Cevt)
    (hkn : k ≤ n) (hnN : n ≤ N) (hQ : 0 ≤ Q)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ)
    (hQuiet : QuietOffsetGrowthData q L Cevt N μ)
    (Φ : ℝ → ℝ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (d q L n/R L k)*(64*‖(actualParameters q L μ n Φ t).2.2‖*Q) ≤
      64*Cevt*(positionRatio q L n)^3*Q := by
  have hL0 := (L_pos_of_log_eight_le hL).le
  have hχ : ‖(actualParameters q L μ n Φ t).2.2‖ ≤ Cevt*(positionRatio q L n)^2 :=
    quiet_offset_bound hq hL0 hC μ hQuiet ⟨n,Nat.lt_succ_of_le hnN⟩ t ht
  have hRatio : d q L n/R L k ≤ positionRatio q L n :=
    div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n)
      (StoppedHierarchySeparation.radius_antitone hL0 hkn)
  have h0 := mul_le_mul hRatio hχ (norm_nonneg _) (positionRatio_pos q L n).le
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ 64*Q by positivity)
  nlinarith only [h1]

/-- Actual coarse-donor Hessian mass at the fine observer. The receiving
length stays d_n, so the original clock gives p_n⁴, not A_n*p_n². -/
theorem fine_hessian_weight {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    {k n : ℕ} (hkn : k ≤ n) :
    (tau q L n/R L k)*(d q L n)^2*
      (∑ j : Fin n, Gamma q L j/(max (R L n) (R L j)/2)^3) ≤
      16*(positionRatio q L n)^4 := by
  have hL0 := (L_pos_of_log_eight_le hL).le
  have hMass : (∑ j : Fin n, Gamma q L j/(max (R L n) (R L j)/2)^3) ≤
      16*(h L^beta q*R L n^(nu q-3)) := by
    have hOuter := ExteriorHierarchySums.outer_hessian_sum_le hq hL0
      (ExteriorHierarchySums.decay_of_log_eight hq hL).2.2 n
    calc
      _ = 8*(∑ j : Fin n, Gamma q L j/(R L j)^3) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [max_eq_right (StoppedHierarchySeparation.radius_antitone hL0 j.isLt.le)]
        field_simp
        ring
      _ ≤ 8*(∑ j ∈ Finset.range (n+1), Gamma q L j/(R L j)^3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [show (∑ j : Fin n, Gamma q L j/(R L j)^3) =
          ∑ j ∈ Finset.range n, Gamma q L j/(R L j)^3 from
            (Fin.sum_univ_eq_sum_range (fun j => Gamma q L j/(R L j)^3) n)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
          (fun j _ _ => div_nonneg (Gamma_pos q L j).le (pow_pos (R_pos L j) _).le)
      _ ≤ 8*(2*h L^beta q*R L n^(nu q-3)) :=
        mul_le_mul_of_nonneg_left hOuter (by norm_num)
      _ = _ := by ring
  have h0 := mul_le_mul_of_nonneg_left hMass
    (mul_nonneg (div_pos (tau_pos q L n) (R_pos L k)).le (sq_nonneg (d q L n)))
  have h1 := mul_le_mul_of_nonneg_left
    (HierarchyFineObserverCoefficients.weights hq hL hkn).1 (by norm_num : (0:ℝ) ≤ 16)
  exact h0.trans (by convert h1 using 1; ring)

/-- Both fine-configuration losses in the center row have a cubic
coefficient. This does not include the separate offset difference. -/
theorem fine_configuration_terms {q L T Cevt Cc : ℝ} {N n k : ℕ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hC : 0 ≤ Cevt)
    (hkn : k ≤ n) (hnN : n ≤ N)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (hQuiet : QuietOffsetGrowthData q L Cevt N (μ 0))
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (htOne : t ∈ Icc (0:ℝ) 1) :
    let p := positionRatio q L n
    let Q := HierarchyNthSourceGradientClock.shapeDifference q L n
      (fun i => μ 0 n i t) (fun i => μ 1 n i t)
    let ell := fun j : Fin n => max (R L n) (R L j)/2
    (tau q L n/R L k)*(∑ j : Fin n,
      4*((2*Gamma q L j/(ell j)^3)*(d q L n)^2*2*Q))+
      (d q L n/R L k)*(64*‖(actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2‖*Q) ≤
      (1024+256*Cevt)*Cc*p^3*
        ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
          actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖ := by
  dsimp only
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n
    (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let F := ‖actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
    actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
  have hQ0 : 0 ≤ Q := by
    dsimp only [Q]
    rw [(hFine t ht).2.2.2.1]
    exact Finset.sum_nonneg (fun i _ => norm_nonneg _)
  have hQ : Q ≤ 4*Cc*F := (hFine t ht).2.2.2.2.2.2
  have hp : positionRatio q L n ∈ Icc (0:ℝ) 1 :=
    ⟨(positionRatio_pos q L n).le,(positionRatio_le_one_eighth hq hL n).trans (by norm_num)⟩
  have hp43 : (positionRatio q L n)^4 ≤ (positionRatio q L n)^3 := by
    calc
      _ = (positionRatio q L n)^3*positionRatio q L n := by ring
      _ ≤ (positionRatio q L n)^3 := mul_le_of_le_one_right (pow_nonneg hp.1 _) hp.2
  have hH := mul_le_mul_of_nonneg_right (fine_hessian_weight hq hL hkn)
    (show 0 ≤ 16*Q by positivity)
  have hH' : (tau q L n/R L k)*(∑ j : Fin n,
      4*((2*Gamma q L j/(max (R L n) (R L j)/2)^3)*(d q L n)^2*2*Q)) ≤
      256*(positionRatio q L n)^3*Q := by
    have hEq : (tau q L n/R L k)*(∑ j : Fin n,
        4*((2*Gamma q L j/(max (R L n) (R L j)/2)^3)*(d q L n)^2*2*Q)) =
        ((tau q L n/R L k)*(d q L n)^2*
          (∑ j : Fin n, Gamma q L j/(max (R L n) (R L j)/2)^3))*(16*Q) := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hEq]
    exact hH.trans (by nlinarith only [mul_le_mul_of_nonneg_right hp43 (show 0 ≤ 256*Q by positivity)])
  have hAxis := quiet_axis_payment hq hL hC hkn hnN hQ0 (μ 0) hQuiet (Φ (Fin.last n) 0) t htOne
  have hPay := add_le_add hH' hAxis
  have hLast := mul_le_mul_of_nonneg_left hQ
    (mul_nonneg (by positivity : (0:ℝ) ≤ 256+64*Cevt) (pow_nonneg hp.1 3))
  dsimp only [Q,F] at hPay hLast ⊢
  nlinarith only [hPay,hLast]

end EulerLean.Patch.ActualCoarseFineObserverSharpPayment

namespace EulerLean.Patch.ActualCoarseAlignedCenterSharpPayment
open Set
private theorem gaussian_mass {q L:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (n:ℕ):
    (∑k:Fin n,Scales.Gamma q L k/(Scales.R L k)^2)≤2*Scales.h L^Scales.beta q:=by
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL).le
  have hr:0<Scales.nu q-2:=sub_pos.mpr (Scales.two_lt_nu hq)
  have hDecay:Real.log 2≤L*(Scales.nu q-2):=by
    rw [Scales.nu_sub_two hq]
    nlinarith only [hScale]
  have hs:=Scales.ExteriorHierarchySums.radius_power_sum_le hL0 hr hDecay 0 n
  have hR0:Scales.R L 0^(Scales.nu q-2)=1:=by simp [Scales.R]
  simp only [Nat.zero_add,hR0,mul_one] at hs
  calc
    _=Scales.h L^Scales.beta q*(∑k∈Finset.range n,Scales.R L k^(Scales.nu q-2)):=by
      rw [←Fin.sum_univ_eq_sum_range,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _=>Scales.ExteriorHierarchySums.Gamma_div_radius_pow q L k 2)
    _≤Scales.h L^Scales.beta q*2:=mul_le_mul_of_nonneg_left hs
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    _=2*Scales.h L^Scales.beta q:=mul_comm _ _

private theorem shape_row_bound {g d ell a b Cy E Y S:ℝ}
    (hg:0≤g)(hell:0<ell)(ha:0≤a)(haEll:a≤ell/4)
    (_hb:0≤b)(_hCy:0≤Cy)(_hE:0≤E)(_hY:0≤Y)(_hS:0≤S)(hShi:S≤16)
    (W D:Fin 4→ℝ)(hW:∀l,0≤W l ∧ W l≤ell*(b+Cy/4)*E)
    (hD:∀l,0≤D l ∧ D l≤E):
    4*((2*g/ell^3)*d^2*2*Y)+
      (∑l:Fin 4,g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l))*d^2*S/4≤
      (g*d^2/ell^3)*((1536*b+8448+384*Cy)*E+16*Y):=by
  have hCoeff:8448*a^2/ell^5≤528/ell^3:=by
    have hsq:a^2≤(ell/4)^2:=by gcongr
    have hh:=mul_le_mul_of_nonneg_right hsq (show 0≤8448/ell^5 by positivity)
    calc
      _=a^2*(8448/ell^5):=by ring
      _≤(ell/4)^2*(8448/ell^5):=hh
      _=528/ell^3:=by field_simp;ring
  have hRow (l:Fin 4):g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l)≤
      (g/ell^3)*(96*b+528+24*Cy)*E:=by
    have hw:=mul_le_mul_of_nonneg_left (hW l).2 (show 0≤96/ell^4 by positivity)
    have hd:=mul_le_mul hCoeff (hD l).2 (hD l).1 (show 0≤528/ell^3 by positivity)
    have hh:=mul_le_mul_of_nonneg_left (add_le_add hw hd) hg
    exact hh.trans_eq (by field_simp;ring)
  have hRow0 (l:Fin 4):0≤g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l):=by
    exact mul_nonneg hg (add_nonneg (mul_nonneg (by positivity) (hW l).1)
      (mul_nonneg (by positivity) (hD l).1))
  have hSum0:0≤∑l:Fin 4,g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l):=
    Finset.sum_nonneg (fun l _=>hRow0 l)
  have hSum:(∑l:Fin 4,g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l))≤
      4*(g/ell^3)*(96*b+528+24*Cy)*E:=by
    exact (Finset.sum_le_sum (fun l _=>hRow l)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat];ring)
  have hs:=div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hShi (mul_nonneg hSum0 (sq_nonneg d))) (by norm_num:(0:ℝ)≤4)
  have hbnd:=mul_le_mul_of_nonneg_right hSum (show 0≤d^2*4 by positivity)
  calc
    _≤4*((2*g/ell^3)*d^2*2*Y)+
        (∑l:Fin 4,g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l))*d^2*16/4:=add_le_add le_rfl hs
    _=4*((2*g/ell^3)*d^2*2*Y)+
        (∑l:Fin 4,g*((96/ell^4)*W l+(8448*a^2/ell^5)*D l))*(d^2*4):=by ring
    _≤4*((2*g/ell^3)*d^2*2*Y)+(4*(g/ell^3)*(96*b+528+24*Cy)*E)*(d^2*4):=
      add_le_add le_rfl hbnd
    _=(g*d^2/ell^3)*((1536*b+8448+384*Cy)*E+16*Y):=by ring

private theorem weighted_sum_bound {ι:Type*}[Fintype ι] {τ R d r Z Mass:ℝ}
    (hτ:0≤τ)(hR:0<R)(hr:0≤r)(hZ:0≤Z)
    (J:Finset ι)(g ell row:ι→ℝ)
    (hg:∀j,0≤g j)(_hell:∀j,0<ell j)
    (hRow:∀j∈J,row j≤g j*d^2/(ell j)^3*Z)
    (hRatio:∀j∈J,d^2/(R*ell j)≤r)
    (hMass:(∑j∈J,g j/(ell j)^2)≤Mass):
    (τ/R)*(∑j∈J,row j)≤τ*Mass*r*Z:=by
  have hEach (j:ι)(hj:j∈J):(τ/R)*row j≤τ*(g j/(ell j)^2)*r*Z:=by
    calc
      _≤(τ/R)*(g j*d^2/(ell j)^3*Z):=mul_le_mul_of_nonneg_left (hRow j hj) (div_nonneg hτ hR.le)
      _=τ*(g j/(ell j)^2)*(d^2/(R*ell j))*Z:=by field_simp
      _≤τ*(g j/(ell j)^2)*r*Z:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hRatio j hj) (mul_nonneg hτ (div_nonneg (hg j) (sq_nonneg _)))) hZ
  calc
    _=∑j∈J,(τ/R)*row j:=Finset.mul_sum _ _ _
    _≤∑j∈J,τ*(g j/(ell j)^2)*r*Z:=Finset.sum_le_sum hEach
    _=τ*(∑j∈J,g j/(ell j)^2)*r*Z:=by simp only [Finset.sum_mul,Finset.mul_sum]
    _≤τ*Mass*r*Z:=by gcongr

private theorem shape_sum_payment {q L Cy E Q:ℝ}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy)(hE:0≤E)(hQ:0≤Q)
    {n:ℕ}(k:Fin n)(hη:∀j:Fin n,Scales.eta q L j≤1)
    (Cc Ydiff S:ℕ→ℝ)(Dy D:Fin n→Fin 4→ℝ)
    (hCc:∀j:Fin n,0≤Cc j ∧ Cc j≤E)(hSelf:Cc n=0)
    (hDy:∀j l,0≤Dy j l ∧ Dy j l≤Cy*E)(hD:∀j l,0≤D j l ∧ D j l≤E)
    (hYk:0≤Ydiff k ∧ Ydiff k≤Cy*E)(hYn:0≤Ydiff n ∧ Ydiff n≤Q)
    (hSk:0≤S k ∧ S k≤16)(hSn:0≤S n ∧ S n≤16):
    let ell:=fun (j:Fin n) m=>max (Scales.R L m) (Scales.R L j)/2
    let Hdelta:=fun (j:Fin n) m l=>Scales.Gamma q L j*((96/(ell j m)^4)*
      (Scales.R L m*Cc m+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j m)^5)*D j l)
    let Bshape:=fun (j:Fin n) m=>4*((2*Scales.Gamma q L j/(ell j m)^3)*
      (Scales.d q L m)^2*2*Ydiff m)+(∑l:Fin 4,Hdelta j m l)*(Scales.d q L m)^2*S m/4
    let A:=Scales.tau q L n*Scales.h L^Scales.beta q
    (Scales.tau q L n/Scales.R L k)*
      ((∑j∈Finset.univ.erase k,Bshape j k)+(∑j:Fin n,Bshape j n))≤
        (6528+196*Cy)*A*E+256*(Scales.positionRatio q L n)^4*Q:=by
  classical
  dsimp only
  let ell:=fun (j:Fin n) m=>max (Scales.R L m) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) m l=>Scales.Gamma q L j*((96/(ell j m)^4)*
      (Scales.R L m*Cc m+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j m)^5)*D j l)
  let B:=fun (j:Fin n) m=>4*((2*Scales.Gamma q L j/(ell j m)^3)*
      (Scales.d q L m)^2*2*Ydiff m)+(∑l:Fin 4,Hd j m l)*(Scales.d q L m)^2*S m/4
  let τ:=Scales.tau q L n
  let A:=τ*Scales.h L^Scales.beta q
  let p:=Scales.positionRatio q L n
  have hR (m:ℕ):0<Scales.R L m:=Scales.R_pos L m
  have hd0 (m:ℕ):0<Scales.d q L m:=Scales.d_pos q L m
  have hg0 (j:Fin n):0<Scales.Gamma q L j:=Scales.Gamma_pos q L j
  have ht0:0<τ:=Scales.tau_pos q L n
  have hell (j:Fin n)(m:ℕ):0<ell j m:=div_pos ((hR m).trans_le (le_max_left _ _)) (by norm_num)
  have hRm (j:Fin n)(m:ℕ):Scales.R L m≤2*ell j m:=by dsimp only [ell];linarith only [le_max_left (Scales.R L m) (Scales.R L j)]
  have hRj (j:Fin n)(m:ℕ):Scales.R L j≤2*ell j m:=by dsimp only [ell];linarith only [le_max_right (Scales.R L m) (Scales.R L j)]
  have hdR (m:ℕ):Scales.d q L m≤Scales.R L m/8:=by
    have hh:=(div_le_iff₀ (hR m)).mp (Scales.positionRatio_le_one_eighth hq hL m)
    linarith only [hh]
  have hdEll (j:Fin n)(m:ℕ):Scales.d q L j≤ell j m/4:=by linarith only [hdR j,hRj j m]
  have haEll (j:Fin n)(m:ℕ):Scales.a q L j≤ell j m/4:=
    (show Scales.a q L j≤Scales.d q L j from by
      simpa only [Scales.a,mul_one] using mul_le_mul_of_nonneg_left (hη j) (Scales.d_pos q L j).le).trans (hdEll j m)
  have hW (j:Fin n)(m:ℕ)(hm:m=k∨m=n)(l:Fin 4):
      0≤Scales.R L m*Cc m+Scales.R L j*Cc j+Scales.d q L j*Dy j l:=by
    have hc:0≤Cc m:=by
      rcases hm with rfl|rfl
      · exact (hCc k).1
      · rw [hSelf]
    exact add_nonneg (add_nonneg (mul_nonneg (hR m).le hc)
      (mul_nonneg (hR j).le (hCc j).1)) (mul_nonneg (hd0 j).le (hDy j l).1)
  have hWk (j:Fin n)(l:Fin 4):
      Scales.R L k*Cc k+Scales.R L j*Cc j+Scales.d q L j*Dy j l≤ell j k*(4+Cy/4)*E:=by
    have h1:=mul_le_mul (hRm j k) (hCc k).2 (hCc k).1 (by linarith only [hell j k])
    have h2:=mul_le_mul (hRj j k) (hCc j).2 (hCc j).1 (by linarith only [hell j k])
    have h3:=mul_le_mul (hdEll j k) (hDy j l).2 (hDy j l).1 (by linarith only [hell j k])
    exact (add_le_add (add_le_add h1 h2) h3).trans_eq (by ring)
  have hWn (j:Fin n)(l:Fin 4):
      Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l≤ell j n*(2+Cy/4)*E:=by
    rw [hSelf,mul_zero,zero_add]
    have h2:=mul_le_mul (hRj j n) (hCc j).2 (hCc j).1 (by linarith only [hell j n])
    have h3:=mul_le_mul (hdEll j n) (hDy j l).2 (hDy j l).1 (by linarith only [hell j n])
    exact (add_le_add h2 h3).trans_eq (by ring)
  have hBk (j:Fin n):B j k≤Scales.Gamma q L j*(Scales.d q L k)^2/(ell j k)^3*((14592+400*Cy)*E):=by
    have hh:=shape_row_bound (d:=Scales.d q L k) (Scales.Gamma_pos q L j).le (hell j k)
      (Scales.a_pos q L j).le (haEll j k) (by norm_num:(0:ℝ)≤4) hCy hE hYk.1 hSk.1 hSk.2
      (fun l=>Scales.R L k*Cc k+Scales.R L j*Cc j+Scales.d q L j*Dy j l) (D j)
      (fun l=>⟨hW j k (Or.inl rfl) l,hWk j l⟩) (hD j)
    have hy:=mul_le_mul_of_nonneg_left hYk.2 (by norm_num:(0:ℝ)≤16)
    exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hy]) (div_nonneg (mul_nonneg (hg0 j).le (sq_nonneg _)) (pow_pos (hell j k) 3).le))
  have hBn (j:Fin n):B j n≤Scales.Gamma q L j*(Scales.d q L n)^2/(ell j n)^3*((11520+384*Cy)*E+16*Q):=by
    have hh:=shape_row_bound (d:=Scales.d q L n) (Scales.Gamma_pos q L j).le (hell j n)
      (Scales.a_pos q L j).le (haEll j n) (by norm_num:(0:ℝ)≤2) hCy hE hYn.1 hSn.1 hSn.2
      (fun l=>Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l) (D j)
      (fun l=>⟨hW j n (Or.inr rfl) l,hWn j l⟩) (hD j)
    exact hh.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hYn.2]) (div_nonneg (mul_nonneg (hg0 j).le (sq_nonneg _)) (pow_pos (hell j n) 3).le))
  have hMass (m:ℕ)(J:Finset (Fin n)):(∑j∈J,Scales.Gamma q L j/(ell j m)^2)≤8*Scales.h L^Scales.beta q:=by
    have ht:∑j∈J,Scales.Gamma q L j/(ell j m)^2≤4*∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2:=by
      calc
        _≤∑j∈J,4*(Scales.Gamma q L j/(Scales.R L j)^2):=by
          apply Finset.sum_le_sum
          intro j hj
          have he:Scales.R L j/2≤ell j m:=by linarith only [hRj j m]
          calc
            _≤Scales.Gamma q L j/(Scales.R L j/2)^2:=by
              apply div_le_div_of_nonneg_left (hg0 j).le (pow_pos (div_pos (hR j) (by norm_num)) 2)
              exact pow_le_pow_left₀ (by linarith only [hR j]) he 2
            _=4*(Scales.Gamma q L j/(Scales.R L j)^2):=by field_simp;ring
        _≤∑j:Fin n,4*(Scales.Gamma q L j/(Scales.R L j)^2):=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>mul_nonneg (by norm_num) (div_nonneg (hg0 j).le (sq_nonneg _)))
        _=4*∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2:=(Finset.mul_sum _ _ _).symm
    exact ht.trans ((mul_le_mul_of_nonneg_left (gaussian_mass hq hL hScale n) (by norm_num:(0:ℝ)≤4)).trans_eq (by ring))
  have hRatioK (j:Fin n):(Scales.d q L k)^2/(Scales.R L k*ell j k)≤1/32:=by
    apply (div_le_iff₀ (mul_pos (hR k) (hell j k))).mpr
    have hs:=(show (Scales.d q L k)^2≤(Scales.R L k/8)^2 from pow_le_pow_left₀ (hd0 k).le (hdR k) 2)
    have hh:=mul_le_mul_of_nonneg_left (hRm j k) (hR k).le
    nlinarith only [hs,hh]
  have hRatioN (j:Fin n):(Scales.d q L n)^2/(Scales.R L k*ell j n)≤2*p^2:=by
    apply (div_le_iff₀ (mul_pos (hR k) (hell j n))).mpr
    have hanti:=StoppedHierarchySeparation.radius_antitone (Scales.L_pos_of_log_eight_le hL).le
    have h1:=hanti k.isLt.le
    have h2:=hanti j.isLt.le
    have hh:=(mul_le_mul h1 (show Scales.R L n≤2*ell j n from h2.trans (hRj j n)) (hR n).le (hR k).le)
    have hp:0≤p^2:=sq_nonneg _
    have hm:=mul_le_mul_of_nonneg_left hh hp
    have hid:p^2*(Scales.R L n*Scales.R L n)=(Scales.d q L n)^2:=by
      dsimp only [p,Scales.positionRatio]
      field_simp [(hR n).ne']
    rw [hid] at hm
    nlinarith only [hm]
  have hK:=weighted_sum_bound (Scales.tau_pos q L n).le (hR k) (by norm_num:(0:ℝ)≤1/32)
    (show 0≤(14592+400*Cy)*E by positivity) (Finset.univ.erase k)
    (fun j:Fin n=>Scales.Gamma q L j) (fun j=>ell j k) (fun j=>B j k)
    (fun j=>(Scales.Gamma_pos q L j).le) (fun j=>hell j k)
    (fun j _=>hBk j) (fun j _=>hRatioK j) (hMass k (Finset.univ.erase k))
  let fineRow := fun j:Fin n=>16*(Scales.Gamma q L j*(Scales.d q L n)^2/(ell j n)^3)*Q
  have hN:=weighted_sum_bound (Scales.tau_pos q L n).le (hR k) (show 0≤2*p^2 by positivity)
    (show 0≤(11520+384*Cy)*E by positivity) Finset.univ
    (fun j:Fin n=>Scales.Gamma q L j) (fun j=>ell j n) (fun j=>B j n-fineRow j)
    (fun j=>(Scales.Gamma_pos q L j).le) (fun j=>hell j n)
    (fun j _=>by have hh:=hBn j;dsimp only [fineRow];nlinarith only [hh])
    (fun j _=>hRatioN j) (hMass n Finset.univ)
  have hFine: (τ/Scales.R L k)*(∑j:Fin n,fineRow j)≤256*p^4*Q:=by
    have hh:=mul_le_mul_of_nonneg_right
      (ActualCoarseFineObserverSharpPayment.fine_hessian_weight hq hL k.isLt.le)
      (show 0≤16*Q by positivity)
    have hid:(τ/Scales.R L k)*(∑j:Fin n,fineRow j)=
        ((Scales.tau q L n/Scales.R L k)*(Scales.d q L n)^2*
          (∑j:Fin n,Scales.Gamma q L j/(max (Scales.R L n) (Scales.R L j)/2)^3))*(16*Q):=by
      simp only [fineRow,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [τ,ell]
      ring
    rw [hid]
    exact hh.trans_eq (by dsimp only [p];ring)
  have hNtotal:(τ/Scales.R L k)*(∑j:Fin n,B j n)≤
      τ*(8*Scales.h L^Scales.beta q)*(2*p^2)*((11520+384*Cy)*E)+256*p^4*Q:=by
    have hh:=add_le_add hN hFine
    rw [Finset.sum_sub_distrib] at hh
    nlinarith only [hh]
  have hp:p≤1/8:=Scales.positionRatio_le_one_eighth hq hL n
  have hp0:0≤p:=(Scales.positionRatio_pos q L n).le
  have hps:p^2≤1/64:=by nlinarith only [mul_self_le_mul_self hp0 hp]
  have hA:0≤A:=mul_nonneg ht0.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hnp:=mul_le_mul_of_nonneg_right hps (show 0≤16*A*(11520+384*Cy)*E by positivity)
  have hAdd:=add_le_add hK hNtotal
  rw [←mul_add] at hAdd
  exact hAdd.trans (by dsimp only [A,τ] at hnp ⊢;nlinarith only [hnp])


open Set MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal

/-- PRIVATE SAME-G application. The complete aligned packet (including BOTH
actual derivative rows) is retained. Its actual moment/position outputs pay
both squared receiving shapes; the observed fine shape error stays literal. -/
private theorem actual_shape_sum_at {cGap q L T κ Λ R M C σObs τStar Cp Cy Cphase Ccompare:ℝ}
    {n:ℕ} (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy)(hη:∀j:Fin n,Scales.eta q L j≤1)
    (N:Fin 2→ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hAligned:HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ R M C σObs τStar Cp
      N ConfigurationField.strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (k:Fin n)(t:ℝ)(ht:t∈Ioo (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBoxK:∀h,(actualParameters q L (μ h) k (Φ k.castSucc h) t).1∈smallSaddleBox)
    (hOffK:∀h,‖(actualParameters q L (μ h) k (Φ k.castSucc h) t).2.2‖≤1/16)
    (hAxesK:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))=
      inverseTuple (actualParameters q L (μ h) k (Φ k.castSucc h) t))
    (hBoxN:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOffN:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxesN:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ R M C σObs τStar Cp
      N ConfigurationField.strength μ n G ∧
    (let b:=fun h m i=>center (μ h m i t)
     let Y:=fun h m=>HierarchyAlignedPositions.normalizedPosition q L b h m
     let Cc:=fun m=>‖HierarchyAlignedPositions.alignedCenterDifference L b n m‖
     let Dy:=fun (j:Fin n) l=>‖Y 0 j l-Y 1 j l‖
     let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
       (coefficients (weight (κ/4) 1)
         (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
          G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
     let ell:=fun (j:Fin n) m=>max (Scales.R L m) (Scales.R L j)/2
     let Hdelta:=fun (j:Fin n) m l=>Scales.Gamma q L j*((96/(ell j m)^4)*
       (Scales.R L m*Cc m+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
       (8448*(Scales.a q L j)^2/(ell j m)^5)*D j l)
     let Bshape:=fun (j:Fin n) m=>4*((2*Scales.Gamma q L j/(ell j m)^3)*
       (Scales.d q L m)^2*2*‖Y 1 m-Y 0 m‖)+(∑l:Fin 4,Hdelta j m l)*
         (Scales.d q L m)^2*(∑i:Fin 4,‖Y 0 m i‖^2)/4
     let A:=Scales.tau q L n*Scales.h L^Scales.beta q
     let E:=coordinateMaximum q L κ Λ μ n Φ G t
     let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
     (∀h,∀m:ℕ,m=k∨m=n→Vortex.centroid
       (center (density (Scales.d q L m) 1 (μ h m 0 t)))
       (center (density (Scales.d q L m) 1 (μ h m 1 t)))
       (center (density (Scales.d q L m) 1 (μ h m 2 t)))
       (center (density (Scales.d q L m) 1 (μ h m 3 t)))=
         (Scales.d q L m)⁻¹ • HierarchyAlignedPositions.center b h m) ∧
     Q=(∑i:Fin 4,‖Y 0 n i-Y 1 n i‖) ∧
     (Scales.tau q L n/Scales.R L k)*
       ((∑j∈Finset.univ.erase k,Bshape j k)+(∑j:Fin n,Bshape j n))≤
         (6528+196*Cy)*A*E+256*(Scales.positionRatio q L n)^4*Q):=by
  classical
  have hAt:=hAligned rfl k t ht hClock
    (fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t)
    (fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t)
    hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  let b:=fun h m i=>center (μ h m i t)
  let c:=fun h m=>HierarchyAlignedPositions.center b h m
  let Y:=fun h m=>HierarchyAlignedPositions.normalizedPosition q L b h m
  -- BOTH actual weighted first rows and true dilation identities precede means.
  have hMom (h:Fin 2)(m:ℕ)(hm:m=k∨m=n)(i:Fin 4):
      Integrable (fun x:Plane=>μ h m i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L m) 1 (μ h m i t) x • x) volume ∧
      center (density (Scales.d q L m) 1 (μ h m i t))=(Scales.d q L m)⁻¹ • b h m i:=
    ⟨(hAt.1 h m hm i).1,(hAt.1 h m hm i).2.1,(hAt.1 h m hm i).2.2.1⟩
  have hMean (h:Fin 2)(m:ℕ)(hm:m=k∨m=n):Vortex.centroid
      (center (density (Scales.d q L m) 1 (μ h m 0 t)))
      (center (density (Scales.d q L m) 1 (μ h m 1 t)))
      (center (density (Scales.d q L m) 1 (μ h m 2 t)))
      (center (density (Scales.d q L m) 1 (μ h m 3 t)))=(Scales.d q L m)⁻¹ • c h m:=by
    rw [(hMom h m hm 0).2.2,(hMom h m hm 1).2.2,(hMom h m hm 2).2.2,(hMom h m hm 3).2.2]
    simp only [c,HierarchyAlignedPositions.center,SourceRigidResidual.mean,Vortex.centroid,←smul_add,smul_div_assoc]
  have hPhysicalMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun i=>μ h n i t)=c h n:=by
    simp only [HierarchyNthSourceGradientClock.mean,c,HierarchyAlignedPositions.center,
      SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,b]
    exact inv_mul_eq_div _ _
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  have hQ:Q=∑i:Fin 4,‖Y 0 n i-Y 1 n i‖:=by
    simp only [Q,HierarchyNthSourceGradientClock.shapeDifference,hPhysicalMean]
    change (∑i:Fin 4,‖(b 0 n i-c 0 n)-(b 1 n i-c 1 n)‖)/Scales.d q L n=∑i:Fin 4,‖Y 0 n i-Y 1 n i‖
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L n).le),←Finset.mul_sum]
    exact (inv_mul_eq_div _ _).symm
  have hQ0:0≤Q:=by rw [hQ];exact Finset.sum_nonneg (fun i _=>norm_nonneg _)
  have hYfine:‖Y 1 n-Y 0 n‖≤Q:=by
    rw [norm_sub_rev,hQ]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg (Y 0 n i-Y 1 n i)))).mpr
    intro i
    exact Finset.single_le_sum (fun i _=>norm_nonneg (Y 0 n i-Y 1 n i)) (Finset.mem_univ i)
  have hS (m:ℕ)(hm:m=k∨m=n):0≤(∑i:Fin 4,‖Y 0 m i‖^2) ∧ (∑i:Fin 4,‖Y 0 m i‖^2)≤16:=by
    refine ⟨Finset.sum_nonneg (fun i _=>sq_nonneg _),?_⟩
    calc
      _≤∑i:Fin 4,(4:ℝ):=Finset.sum_le_sum (fun i _=>by
        have hh:= (hAt.1 0 m hm i).2.2.2
        nlinarith only [sq_nonneg (‖Y 0 m i‖-2),mul_self_le_mul_self (norm_nonneg (Y 0 m i)) hh])
      _=16:=by norm_num
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hRow:=(hActual t ⟨ht.1.le,ht.2.le⟩ hClock).1
  have hE:0≤E:=hRow.2.2.2.2.2.2.2.2.1
  have hCc (j:Fin n):0≤‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖ ∧
      ‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖≤E:=
    ⟨norm_nonneg _,(hRow.2.2.2.2.2.1 j).1⟩
  have hDy (j:Fin n)(i:Fin 4):0≤‖Y 0 j i-Y 1 j i‖ ∧ ‖Y 0 j i-Y 1 j i‖≤Cy*E:=
    ⟨norm_nonneg _,(hRow.2.2.1 j i).trans
      (mul_le_mul_of_nonneg_left (hRow.2.2.2.2.2.1 j).2 hCy)⟩
  have hYk:‖Y 1 k-Y 0 k‖≤Cy*E:=by
    rw [norm_sub_rev]
    exact (hRow.2.1 k).trans (mul_le_mul_of_nonneg_left (hRow.2.2.2.2.2.1 k).2 hCy)
  have hPay:=shape_sum_payment hq hL hScale hCy hE hQ0 k hη
    (fun m=>‖HierarchyAlignedPositions.alignedCenterDifference L b n m‖)
    (fun m=>‖Y 1 m-Y 0 m‖) (fun m=>∑i:Fin 4,‖Y 0 m i‖^2)
    (fun (j:Fin n) i=>‖Y 0 j i-Y 1 j i‖)
    (fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2))))
    hCc (by rw [HierarchyAlignedPositions.aligned_self,norm_zero]) hDy
    (fun j i=>hRow.2.2.2.2.1 j i) ⟨norm_nonneg _,hYk⟩ ⟨norm_nonneg _,hYfine⟩
    (hS k (Or.inl rfl)) (hS n (Or.inr rfl))
  exact ⟨hAligned,hMean,hQ,hPay⟩

open HierarchyMatchedLowerPhasePatchC1
private theorem coarse_l384_payment
    {q L T κ Λ τStar Cy Cphase Ccompare R M C:ℝ} {n:ℕ}
    (hCy:0≤Cy) (hM:0≤M) (hC:0≤C)
    (N:Fin 2→ℕ) (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (j:Fin n) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (hClock:∀k:Fin n,t/Scales.tau q L k≤τStar):
    let d:=Scales.d q L j
    let τ:=Scales.tau q L j
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L j
    let a:=Scales.a q L j
    let ell:=d/4
    let b:=fun h k i=>center (μ h k i t)
    let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
    let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
      (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
    let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
      (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
    let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
    let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
    let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
    let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
    (τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i) ∧
    (τn/d)*(∑i:Fin 4,L384 i)+Cabs*(τn/τ)*η^2*‖p 1-p 0‖≤
      (4*C*M+3244032+2359296*Cy+Cabs)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
  dsimp only
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=d/4
  let b:=fun h k i=>center (μ h k i t)
  let Y:=fun h i=>HierarchyAlignedPositions.normalizedPosition q L b h j i
  let Vp:=fun h i u=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun k l=>μ h k l u)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i)
    (fun u=>center (μ 0 j i u)) (fun u=>center (μ 1 j i u)) t
  let D:=fun l=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let B:=fun i=>C*η^2*((d/τ)*M*D i+d*η^2*A i)
  let position:=fun i l=>‖(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)‖
  let L384:=fun i=>B i+∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
    ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let p:=fun h=>actualParameters q L (μ h) j (Φ j.castSucc h) t
  let Cabs:=4*HierarchyCentroidAverage.hessianConstant (1/2)+256/(1/2:ℝ)^3
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hτn:0<τn:=Scales.tau_pos q L n
  have hRow:=(hActual t ht hClock).1
  have hP:‖p 1-p 0‖≤E:=(hRow.2.2.2.2.2.1 j).2
  have hD (l:Fin 4):D l≤E:=(hRow.2.2.2.2.1 j l).2
  have hDy (l:Fin 4):‖Y 0 l-Y 1 l‖≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left hP hCy)
  have hPos (i l:Fin 4):position i l≤2*d*Cy*E:=by
    have he:(b 0 j i-b 0 j l)-(b 1 j i-b 1 j l)=
        d • ((Y 0 i-Y 1 i)-(Y 0 l-Y 1 l)):=by
      rw [sub_sub_sub_comm,HierarchyAlignedPositions.pair_difference q L b n j j i l,
        add_sub_add_left_eq_sub,←smul_sub]
    dsimp only [position]
    rw [he,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hDy i) (hDy l))) hd.le).trans_eq (by ring)
  have hCoeff1:Scales.Gamma q L j*(4224*a^2/ell^3)=270336*(d/τ)*η^2:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  have hCoeff2:Scales.Gamma q L j*(384*a^2/ell^4)=98304*η^2/τ:=by
    dsimp only [a,ell,τ,Scales.a,Scales.tau,d]
    field_simp [(Scales.d_pos q L j).ne',(Scales.Gamma_pos q L j).ne']
    ring
  let pairCap:=(270336+196608*Cy)*(d/τ)*η^2*E
  have hPair (i l:Fin 4):|Scales.Gamma q L j*ε l| *
      ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l)≤pairCap:=by
    rw [abs_mul,abs_of_pos (Scales.Gamma_pos q L j),hε l,mul_one,mul_add,
      ←mul_assoc,←mul_assoc,hCoeff1,hCoeff2]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (hD l) (by positivity))
      (mul_le_mul_of_nonneg_left (hPos i l) (by positivity))).trans_eq (by dsimp only [pairCap];ring)
  have hPairSum (i:Fin 4):
      (∑l∈Finset.univ.erase i,|Scales.Gamma q L j*ε l| *
        ((4224*a^2/ell^3)*D l+(384*a^2/ell^4)*position i l))≤3*pairCap:=by
    calc
      _≤∑_l∈Finset.univ.erase i,pairCap:=Finset.sum_le_sum fun l _=>hPair i l
      _=3*pairCap:=by simp
  have hBase (i:Fin 4):B i≤C*η^2*((d/τ)*M*E+d*η^2*A i):=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hD i) (by positivity)) le_rfl) (by positivity)
  have hSum:(∑i:Fin 4,L384 i)≤
      4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
    calc
      _≤∑i:Fin 4,(C*η^2*((d/τ)*M*E+d*η^2*A i)+3*pairCap):=
        Finset.sum_le_sum fun i _=>add_le_add (hBase i) (hPairSum i)
      _=4*(C*η^2*((d/τ)*M*E))+C*d*η^4*(∑i:Fin 4,A i)+12*pairCap:=by
        simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,←Finset.mul_sum]
        ring
  have hMain:(τn/d)*(∑i:Fin 4,L384 i)≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*E+C*τn*η^4*(∑i:Fin 4,A i):=by
    apply (mul_le_mul_of_nonneg_left hSum (div_pos hτn hd).le).trans_eq
    dsimp only [pairCap]
    field_simp [hd.ne',hτ.ne']
    ring
  refine ⟨hMain,?_⟩
  have hAbs:0≤Cabs:=by
    dsimp only [Cabs,HierarchyCentroidAverage.hessianConstant]
    positivity
  exact (add_le_add hMain (mul_le_mul_of_nonneg_left hP (by positivity))).trans_eq (by ring)

open HierarchyQuietSelectedCoarseComparisonC1
open HierarchyMatchedLowerAlignedCenterC1
open ConfigurationField

private theorem half_pair_difference_le (Y1 Y0:Fin 4→Plane)(i l:Fin 4):
    ‖(Y1 i-Y1 l)/2-(Y0 i-Y0 l)/2‖≤‖Y1-Y0‖:=by
  rw [←sub_div,norm_div]
  norm_num only [Complex.norm_ofNat]
  have he:(Y1 i-Y1 l)-(Y0 i-Y0 l)=(Y1 i-Y0 i)-(Y1 l-Y0 l):=sub_sub_sub_comm _ _ _ _
  rw [he]
  have hh:=(norm_sub_le (Y1 i-Y0 i) (Y1 l-Y0 l)).trans
    (add_le_add (norm_le_pi_norm (Y1-Y0) i) (norm_le_pi_norm (Y1-Y0) l))
  linarith only [hh]

private theorem actual_bpoint_payment {q L T κ Λ τStar Cy Cphase Ccompare:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (k:Fin n)(t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar):
    let b:=fun h j i=>center (μ h j i t)
    let Y:=fun h (j:Fin n)=>HierarchyAlignedPositions.normalizedPosition q L b h j
    let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
    let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
    let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑i:Fin 4,‖Y 0 j i-Y 1 j i‖)+
      (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)
    let E:=coordinateMaximum q L κ Λ μ n Φ G t
    Scales.tau q L n*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*(192*Cc k+135168*e j))≤
      (384+270336*(5+4*Cy))*(Scales.tau q L n*Scales.h L^Scales.beta q)*E:=by
  dsimp only
  classical
  let b:=fun h j i=>center (μ h j i t)
  let Y:=fun h (j:Fin n)=>HierarchyAlignedPositions.normalizedPosition q L b h j
  let Cc:=fun j:Fin n=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let D:=fun (j:Fin n) i=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j i 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j i 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let e:=fun j:Fin n=>Cc j+Scales.positionRatio q L j*(∑i:Fin 4,‖Y 0 j i-Y 1 j i‖)+
    (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i)
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let EW:ℝ:=((Finset.univ:Finset (Fin n)).sup (fun j=>Real.toNNReal (e j)):NNReal)
  have hr:=(hActual t ht hClock).1
  have hMax:EW≤(5+4*Cy)*E:=hr.2.2.2.2.2.2.2.1.trans hr.2.2.2.2.2.2.1
  have hE:0≤E:=hr.2.2.2.2.2.2.2.2.1
  have he (j:Fin n):e j≤(5+4*Cy)*E:=
    ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
      (Finset.le_sup (f:=fun j:Fin n=>Real.toNNReal (e j)) (Finset.mem_univ j)))).trans hMax
  have hCc:Cc k≤E:=(hr.2.2.2.2.2.1 k).1
  have hterm (j:Fin n):Scales.Gamma q L j/(Scales.R L j)^2*(192*Cc k+135168*e j)≤
      (Scales.Gamma q L j/(Scales.R L j)^2)*((192+135168*(5+4*Cy))*E):=
    mul_le_mul_of_nonneg_left ((add_le_add
      (mul_le_mul_of_nonneg_left hCc (by norm_num:(0:ℝ)≤192))
      (mul_le_mul_of_nonneg_left (he j) (by norm_num:(0:ℝ)≤135168))).trans_eq (by ring))
      (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
  have hs:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>hterm j)
  have hm:=mul_le_mul_of_nonneg_right (gaussian_mass hq hL hScale n)
    (show 0≤(192+135168*(5+4*Cy))*E by positivity)
  rw [←Finset.sum_mul] at hs
  have hh:=mul_le_mul_of_nonneg_left (hs.trans hm) (Scales.tau_pos q L n).le
  exact hh.trans_eq (by ring)


/-- PRIVATE actual aligned-center coordinate payment, retaining BOTH coarse and
weighted-fine bounds. All PDE packets below
are retained closed-parent OUTPUTS, not ordinary selected-factory premises. -/
private theorem actual_aligned_mean_weighted_at
    {cGap q L T κ Λ M C τStar Cp Cy Cfine Cphase Ccompare:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy)(hM:0≤M)(hC:0≤C)(hCp:0≤Cp)(hη:∀j:Fin n,Scales.eta q L j≤1)
    (N:Fin 2→ℕ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hAligned:AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4) M C (1/2) τStar Cp N strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPaid:PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine N μ n Φ G)
    (k:Fin n)(t:ℝ)(ht:t∈Ioo (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBoxK:∀h,(actualParameters q L (μ h) k (Φ k.castSucc h) t).1∈smallSaddleBox)
    (hOffK:∀h,‖(actualParameters q L (μ h) k (Φ k.castSucc h) t).2.2‖≤1/16)
    (hAxesK:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ h k i t)))=
      inverseTuple (actualParameters q L (μ h) k (Φ k.castSucc h) t))
    (hBoxN:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOffN:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxesN:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    let pn:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let R:=((1/2:ℝ)/4)
    let b:=fun h m i t=>center (μ h m i t)
    let c:=fun h m t=>SourceRigidResidual.mean (fun i=>b h m i t)
    let d:=Scales.d q L k
    let τ:=Scales.tau q L k
    let τn:=Scales.tau q L n
    let η:=Scales.eta q L k
    let Rk:=Scales.R L k
    let Vn:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i)
      (fun i=>μ h j i t)
    let impulse:=fun h j=>∫x:Plane,omega h j x • x
    let cost:=fun h j=>‖GeneralPairs.d₁ (b h j · t)‖*
      (‖GeneralPairs.m₁ (b h j · t)-c h j t‖+‖GeneralPairs.d₁ (b h j · t)‖)+
      ‖GeneralPairs.d₂ (b h j · t)‖*(‖GeneralPairs.m₂ (b h j · t)-c h j t‖+‖GeneralPairs.d₂ (b h j · t)‖)+
      ∑i:Fin 4,variance (μ h j i t)
    let tailBudget:=fun h=>8*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
      32*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
    let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i s) n k
    let En:=coordinateMaximum q L κ Λ μ n Φ G t
    let An:=τn*Scales.h L^Scales.beta q
    let pkRatio:=d/Rk
    let pnRatio:=Scales.positionRatio q L n
    let DeltaN:=‖pn 1-pn 0‖
    let Qfine:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let tail16:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
    let Lk:=(542720+2048*Cy)*An+(6144*Cy+3244032*η^2)*(τn/τ)
    let Hk:=(4*Lk+1024*(1+Cy)*An)*En+256*Cfine*pnRatio^3*DeltaN+
      5632*(Scales.eta q L n)^2*Vn+4*(tail16 0+tail16 1)
    let Pk:=(τn/τ)*pkRatio*((17/16)*Cp+η^2*(C*M+811008+589824*Cy))
    AlignedCenterData cGap q L T κ Λ R M C (1/2) τStar Cp N strength μ n G ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*DeltaN+4*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*pnRatio^4)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*pnRatio^4)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1:=by
  classical
  dsimp only
  let pk:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
  let pn:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let R:=((1/2:ℝ)/4)
  let b:=fun h m i t=>center (μ h m i t)
  let c:=fun h m t=>SourceRigidResidual.mean (fun i=>b h m i t)
  let v:=fun h m t=>deriv (c h m) t
  let u:=fun h j t=>HierarchyVelocitySplitting.configuration q L strength (fun m i=>μ h m i t) j
  let A:=fun h m j t=>SourceRigidResidual.mean (fun i=>u h j t (b h m i t))
  let Eobs:=fun h m j t=>A h m j t-u h j t (c h m t)
  let remote:=fun h m t=>HierarchyExteriorFiniteGradient.field q L (N h) m strength (fun j l=>μ h j l t)
  let w:=fun h m t=>v h m t-SourceRigidResidual.mean (fun i=>remote h m t (b h m i t))
  let Y:=fun h m t=>HierarchyAlignedPositions.normalizedPosition q L (fun h m i=>b h m i t) h m
  let Cc:=fun j t=>‖HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i t) n j‖
  let Dy:=fun j i t=>‖Y 0 j t i-Y 1 j t i‖
  let D:=fun (j:Fin n) l t=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
      (coefficients (weight (κ/4) 1)
        (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
         G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let τn:=Scales.tau q L n
  let η:=Scales.eta q L k
  let a:=Scales.a q L k
  let Rk:=Scales.R L k
  let ell:=(1/2:ℝ)*d/2
  let W:=fun h i s=>HierarchyVelocitySplitting.nonself q L (N h) k i strength (fun j l=>μ h j l s)
  let Aki:=fun i=>TranslatedGradientDifference.norm (d*R) (W 0 i) (W 1 i) (b 0 k i) (b 1 k i) t
  let Lobs:=fun i=>C*η^2*((d/τ)*M*D k i t+d*η^2*Aki i)
  let Lcomp:=fun i l=>|Scales.Gamma q L k*strength l| *((4224*a^2/ell^3)*D k l t+
      (384*a^2/ell^4)*‖(b 0 k i t-b 0 k l t)-(b 1 k i t-b 1 k l t)‖)
  let BredK:=Cp*((τn/τ)*(d/Rk))*(‖(pk 1).2.2-(pk 0).2.2‖+‖(pk 0).2.2‖*
      ‖SourceQuadraticOffsetDifference.shapeCoordinates (pk 1)-
        SourceQuadraticOffsetDifference.shapeCoordinates (pk 0)‖)+
      (τn/Rk)*(((∑i:Fin 4,Lobs i)+∑i:Fin 4,∑l∈Finset.univ.erase i,Lcomp i l)/4)
  let α:=fun h=>CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))
  let Vn:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  let BredN:=(Scales.d q L n/Rk)*(8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
      (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖))+
      Cgap*(Scales.eta q L n)^2*(Scales.d q L n/Rk)*Vn
  let e:=fun j:Fin n=>Cc j t+Scales.positionRatio q L j*(∑i:Fin 4,Dy j i t)+
      (Scales.a q L j/Scales.R L j)^2*(∑i:Fin 4,D j i t)
  let Bpoint:=τn*∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*(192*Cc k t+135168*e j)
  let elljm:=fun (j:Fin n) m=>max (Scales.R L m) (Scales.R L j)/2
  let Hdelta:=fun (j:Fin n) m l=>Scales.Gamma q L j*((96/(elljm j m)^4)*
      (Scales.R L m*Cc m t+Scales.R L j*Cc j t+Scales.d q L j*Dy j l t)+
      (8448*(Scales.a q L j)^2/(elljm j m)^5)*D j l t)
  let Bshape:=fun (j:Fin n) m=>4*((2*Scales.Gamma q L j/(elljm j m)^3)*(Scales.d q L m)^2*2*
      ‖Y 1 m t-Y 0 m t‖)+(∑l:Fin 4,Hdelta j m l)*(Scales.d q L m)^2*
        (∑i:Fin 4,‖Y 0 m t i‖^2)/4
  let BshapeSum:=(τn/Rk)*((∑j∈Finset.univ.erase k,Bshape j k)+(∑j:Fin n,Bshape j n))
  let Bfine:=160*τn*Scales.h L^Scales.beta q*Cc k t+
      8*τn*Scales.h L^Scales.beta q*‖Y 1 k t-Y 0 k t‖+
      10*Scales.positionRatio q L n^3*(∑i:Fin 4,Dy n i t)+480*(Scales.eta q L n)^2*Vn
  let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*ConfigurationField.strength i)
      (fun i=>μ h j i t)
  let impulse:=fun h j=>∫x:Plane,omega h j x • x
  let cost:=fun h j=>‖GeneralPairs.d₁ (b h j · t)‖*
      (‖GeneralPairs.m₁ (b h j · t)-c h j t‖+‖GeneralPairs.d₁ (b h j · t)‖)+
      ‖GeneralPairs.d₂ (b h j · t)‖*(‖GeneralPairs.m₂ (b h j · t)-c h j t‖+‖GeneralPairs.d₂ (b h j · t)‖)+
      ∑i:Fin 4,variance (μ h j i t)
  let tailBudget:=fun h=>8*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
      32*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
  let upper:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let P:=fun h=>(∑j∈Finset.univ.erase k,(u h j t (c h k t)-u h j t (c h n t)))-u h k t (c h n t)
  let S:=fun h=>(∑j∈Finset.univ.erase k,(Eobs h k j t-Eobs h n j t))-Eobs h n k t
  let tail:=fun h=>SourceRigidResidual.mean (fun i=>upper h (b h k i t))-
      SourceRigidResidual.mean (fun i=>upper h (b h n i t))
  let Z:=fun h=>w h k t-w h n t+P h+S h+A h k n t+tail h
  let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i s) n k
  let En:=coordinateMaximum q L κ Λ μ n Φ G t
  let An:=τn*Scales.h L^Scales.beta q
  let pkRatio:=d/Rk
  let pnRatio:=Scales.positionRatio q L n
  let DeltaN:=‖pn 1-pn 0‖
  let Qfine:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let tail16:=fun h=>16*(τn/(Scales.R L n)^3)*(∑j∈Finset.Ico (n+1) (N h+1),‖impulse h j‖)+
      96*(τn/(Scales.R L n)^4)*(∑j∈Finset.Ico (n+1) (N h+1),Scales.Gamma q L j*cost h j)
  let Lk:=(542720+2048*Cy)*An+(6144*Cy+3244032*η^2)*(τn/τ)
  let Hk:=(4*Lk+1024*(1+Cy)*An)*En+256*Cfine*pnRatio^3*DeltaN+
      5632*(Scales.eta q L n)^2*Vn+4*(tail16 0+tail16 1)
  let Pk:=(τn/τ)*pkRatio*((17/16)*Cp+η^2*(C*M+811008+589824*Cy))
  have htC:t∈Icc (0:ℝ) T:=⟨ht.1.le,ht.2.le⟩
  have hAt:=hAligned rfl k t ht hClock pk pn hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  have hShape:=actual_shape_sum_at hq hL hScale hCy hη N μ Φ G hAligned hActual k t ht hClock
    hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  have hQ:Qfine=∑i:Fin 4,Dy n i t:=hShape.2.2.1
  have hShapePaid:BshapeSum≤(6528+196*Cy)*An*En+256*pnRatio^4*Qfine:=hShape.2.2.2
  have hRow:=(hActual t htC hClock).1
  have hEn:0≤En:=hRow.2.2.2.2.2.2.2.2.1
  have hDeltaK:‖pk 1-pk 0‖≤En:=(hRow.2.2.2.2.2.1 k).2
  have hCc: Cc k t≤En:=(hRow.2.2.2.2.2.1 k).1
  have hYk:‖Y 1 k t-Y 0 k t‖≤Cy*En:=by
    rw [norm_sub_rev]
    exact (hRow.2.1 k).trans (mul_le_mul_of_nonneg_left hDeltaK hCy)
  have hd:0<d:=Scales.d_pos q L k
  have hτn:0<τn:=Scales.tau_pos q L n
  have hHb:0<Scales.h L^Scales.beta q:=Real.rpow_pos_of_pos (Scales.h_pos L) _
  have hAn:0≤An:=mul_nonneg (Scales.tau_pos q L n).le
    (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hpk:0≤pkRatio:=div_nonneg (Scales.d_pos q L k).le (Scales.R_pos L k).le
  have hNu:0≤τn/τ:=div_nonneg (Scales.tau_pos q L n).le (Scales.tau_pos q L k).le
  have hpn:0≤pnRatio:=(Scales.positionRatio_pos q L n).le
  have hHk:τn*(∑i:Fin 4,Aki i)≤Hk:=(hPaid k t htC hClock).2
  have hBpoint:Bpoint≤(384+270336*(5+4*Cy))*An*En:=
    actual_bpoint_payment hq hL hScale hCy μ Φ G hActual k t htC hClock
  have hBfine:Bfine≤(160+8*Cy)*An*En+10*pnRatio^3*Qfine+480*(Scales.eta q L n)^2*Vn:=by
    dsimp only [Bfine]
    rw [←hQ]
    have h1:=mul_le_mul_of_nonneg_left hCc (show 0≤160*τn*Scales.h L^Scales.beta q by positivity)
    have h2:=mul_le_mul_of_nonneg_left hYk (show 0≤8*τn*Scales.h L^Scales.beta q by positivity)
    exact (add_le_add (add_le_add (add_le_add h1 h2) le_rfl) le_rfl).trans_eq (by dsimp only [An];ring)
  -- Actual inherited-product projections pay the raw coarse offset factor.
  have hChiK:‖(pk 1).2.2-(pk 0).2.2‖≤En:=
    ((norm_snd_le (pk 1-pk 0).2).trans (norm_snd_le (pk 1-pk 0))).trans hDeltaK
  have hShapeK:‖SourceQuadraticOffsetDifference.shapeCoordinates (pk 1)-
      SourceQuadraticOffsetDifference.shapeCoordinates (pk 0)‖≤En:=by
    apply (show ‖SourceQuadraticOffsetDifference.shapeCoordinates (pk 1)-
      SourceQuadraticOffsetDifference.shapeCoordinates (pk 0)‖≤‖pk 1-pk 0‖ from ?_).trans hDeltaK
    exact norm_prod_le_iff.mpr ⟨norm_fst_le (pk 1-pk 0),
      (norm_fst_le (pk 1-pk 0).2).trans (norm_snd_le (pk 1-pk 0))⟩
  have hOffsetK:‖(pk 1).2.2-(pk 0).2.2‖+‖(pk 0).2.2‖*
      ‖SourceQuadraticOffsetDifference.shapeCoordinates (pk 1)-
        SourceQuadraticOffsetDifference.shapeCoordinates (pk 0)‖≤(17/16)*En:=by
    have hh:=mul_le_mul (hOffK 0) hShapeK (norm_nonneg _) (by norm_num:(0:ℝ)≤1/16)
    exact (add_le_add hChiK hh).trans_eq (by ring)
  have h384raw:=(coarse_l384_payment (R:=R) hCy hM hC N strength
    (fun i=>by fin_cases i <;> norm_num [strength]) μ Φ G hActual k t htC hClock).1
  have hell:ell=d/4:=by dsimp only [ell];ring
  have h384:(τn/d)*(∑i:Fin 4,(Lobs i+∑l∈Finset.univ.erase i,Lcomp i l))≤
      (4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*En+C*τn*η^4*(∑i:Fin 4,Aki i):=by
    dsimp only [Lobs,Lcomp]
    rw [hell]
    exact h384raw
  have hRemID:(τn/Rk)*(((∑i:Fin 4,Lobs i)+∑i:Fin 4,∑l∈Finset.univ.erase i,Lcomp i l)/4)=
      (pkRatio/4)*((τn/d)*(∑i:Fin 4,(Lobs i+∑l∈Finset.univ.erase i,Lcomp i l))):=by
    rw [Finset.sum_add_distrib]
    dsimp only [pkRatio]
    field_simp [hd.ne']
  have hGradPay:=mul_le_mul_of_nonneg_left hHk
    (show 0≤(C/4)*pkRatio*η^4 by positivity)
  have hRem:(τn/Rk)*(((∑i:Fin 4,Lobs i)+∑i:Fin 4,∑l∈Finset.univ.erase i,Lcomp i l)/4)≤
      (τn/τ)*pkRatio*η^2*(C*M+811008+589824*Cy)*En+(C/4)*pkRatio*η^4*Hk:=by
    rw [hRemID]
    calc
      _≤(pkRatio/4)*((4*C*M+3244032+2359296*Cy)*(τn/τ)*η^2*En+
          C*τn*η^4*(∑i:Fin 4,Aki i)):=mul_le_mul_of_nonneg_left h384 (by positivity)
      _=(τn/τ)*pkRatio*η^2*(C*M+811008+589824*Cy)*En+
          (C/4)*pkRatio*η^4*(τn*(∑i:Fin 4,Aki i)):=by ring
      _≤_:=add_le_add le_rfl hGradPay
  have hBredK:BredK≤Pk*En+(C/4)*pkRatio*η^4*Hk:=by
    have hOff:=mul_le_mul_of_nonneg_left hOffsetK
      (show 0≤Cp*((τn/τ)*(d/Rk)) by positivity)
    exact (add_le_add hOff hRem).trans_eq (by dsimp only [Pk,pkRatio];ring)
  -- Genuine aligned-packet first rows precede the fine normalized axis uses.
  have hMomN (h:Fin 2)(i:Fin 4):center (density (Scales.d q L n) 1 (μ h n i t))=
      (Scales.d q L n)⁻¹ • b h n i t:=(hAt.1 h n (Or.inr rfl) i).2.2.1
  have hAxisZ (h:Fin 2):(α h).1.1=(Y h n t 0-Y h n t 1)/2:=by
    change (center (density (Scales.d q L n) 1 (μ h n 0 t))-
      center (density (Scales.d q L n) 1 (μ h n 1 t)))/2=_
    rw [hMomN h 0,hMomN h 1]
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,smul_sub,sub_sub_sub_cancel_right]
  have hAxisW (h:Fin 2):(α h).1.2=(Y h n t 2-Y h n t 3)/2:=by
    change (center (density (Scales.d q L n) 1 (μ h n 2 t))-
      center (density (Scales.d q L n) 1 (μ h n 3 t)))/2=_
    rw [hMomN h 2,hMomN h 3]
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,smul_sub,sub_sub_sub_cancel_right]
  have hYfine:‖Y 1 n t-Y 0 n t‖≤Qfine:=by
    rw [norm_sub_rev,hQ]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg _))).mpr
      (fun i=>Finset.single_le_sum (fun i _=>norm_nonneg _) (Finset.mem_univ i))
  have hZ:‖(α 1).1.1-(α 0).1.1‖≤Qfine:=by
    rw [hAxisZ 1,hAxisZ 0]
    exact (half_pair_difference_le (Y 1 n t) (Y 0 n t) 0 1).trans hYfine
  have hW:‖(α 1).1.2-(α 0).1.2‖≤Qfine:=by
    rw [hAxisW 1,hAxisW 0]
    exact (half_pair_difference_le (Y 1 n t) (Y 0 n t) 2 3).trans hYfine
  have hChiN (h:Fin 2):(α h).2=(pn h).2.2:=by
    change (CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))).2=_
    rw [hAxesN h]
    rfl
  have hChiNdiff:‖(α 1).2-(α 0).2‖≤DeltaN:=by
    rw [hChiN 1,hChiN 0]
    exact (norm_snd_le (pn 1-pn 0).2).trans (norm_snd_le (pn 1-pn 0))
  have hBredN:BredN≤(Scales.d q L n/Rk)*(8*DeltaN+4*Qfine+Cgap*(Scales.eta q L n)^2*Vn):=by
    have hχ:‖(α 0).2‖≤1/16:=by rw [hChiN];exact hOffN 0
    have hh:=mul_le_mul hχ (add_le_add hZ hW) (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (by norm_num:(0:ℝ)≤1/16)
    have hin:=add_le_add (mul_le_mul_of_nonneg_left hChiNdiff (by norm_num:(0:ℝ)≤8))
      (mul_le_mul_of_nonneg_left hh (by norm_num:(0:ℝ)≤32))
    have hin':8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
        (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖)≤8*DeltaN+4*Qfine:=by
      nlinarith only [hin]
    have hout:=mul_le_mul_of_nonneg_left hin'
      (div_nonneg (Scales.d_pos q L n).le (Scales.R_pos L k).le)
    have hhout:=add_le_add hout
      (le_refl (Cgap*(Scales.eta q L n)^2*(Scales.d q L n/Rk)*Vn))
    exact hhout.trans_eq (by ring)
  -- SECOND row uses the ORIGINAL raw BredN, never the coarsened inequality.
  have hBredNweighted:BredN≤(Scales.d q L n/Rk)*
      (8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+
        Cgap*(Scales.eta q L n)^2*Vn):=by
    have hsum:‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖≤2*Qfine:=
      (add_le_add hZ hW).trans_eq (by ring)
    have hweight:=mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (by norm_num:(0:ℝ)≤32) (norm_nonneg (α 0).2))
    have hin:8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
        (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖)≤
        8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine:=by
      rw [hChiN 0] at hweight
      rw [hChiN 1,hChiN 0]
      exact (add_le_add (le_refl (8*‖(pn 1).2.2-(pn 0).2.2‖)) hweight).trans_eq (by ring)
    have hout:=mul_le_mul_of_nonneg_left hin
      (div_nonneg (Scales.d_pos q L n).le (Scales.R_pos L k).le)
    exact (add_le_add hout
      (le_refl (Cgap*(Scales.eta q L n)^2*(Scales.d q L n/Rk)*Vn))).trans_eq (by ring)
  have hRaw:‖(τn/Rk) • (Z 0-Z 1)‖≤BredK+BredN+Bpoint+BshapeSum+Bfine+tailBudget 0+tailBudget 1:=
    hAt.2.2.2.2
  have hCore:=add_le_add (add_le_add (add_le_add (add_le_add hBredK hBredN) hBpoint) hShapePaid) hBfine
  have hAdd:=add_le_add (add_le_add hCore (le_refl (tailBudget 0))) (le_refl (tailBudget 1))
  have hCoreWeighted:=add_le_add (add_le_add (add_le_add (add_le_add hBredK hBredNweighted)
    hBpoint) hShapePaid) hBfine
  have hAddWeighted:=add_le_add (add_le_add hCoreWeighted (le_refl (tailBudget 0))) (le_refl (tailBudget 1))
  refine ⟨hAligned,?_,?_⟩
  · rw [hAt.2.2.2.1.deriv]
    exact (hRaw.trans hAdd).trans_eq (by ring)
  · rw [hAt.2.2.2.1.deriv]
    exact (hRaw.trans hAddWeighted).trans_eq (by ring)


open Scales SourceNormalizationJetsC1 HierarchyQuietSelectedScaledPhaseC1
open ActualCoarseAlignedCenterPreliminaryPayment
theorem scalar_payment {M C Cy Cp Cf Cv Cc Cevt Cgap x y z r p a e E F Xi D w Q V B8 B16 : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hCp : 0 ≤ Cp)
    (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv) (hCc : 0 ≤ Cc) (hGap : 0 ≤ Cgap)
    (hx : 0 ≤ x) (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) p)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hXi : 0 ≤ Xi)
    (hD : D ≤ p*Xi) (hw : w ∈ Icc (0:ℝ) (Cevt*p^2))
    (hQ : Q ≤ 4*Cc*F) (hV : V ≤ 16*Cv) (hB16 : 0 ≤ B16) :
    let H := (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E+
      256*Cf*p^3*F+5632*e^2*V+4*B16
    let P := x*r*((17/16)*Cp+z^2*(C*M+811008+589824*Cy))
    (P+(7072+204*Cy+270336*(5+4*Cy))*y)*E+(C/4)*r*z^4*H+
      a*(8*D+64*w*Q+Cgap*e^2*V)+(10*p^3+256*p^4)*Q+480*e^2*V+B8 ≤
    feedback M C Cy Cp*(x+y)*E+(64*C*Cf+(1064+256*Cevt)*Cc)*p^3*F+8*p^2*Xi+(22528*C+16*Cgap+7680)*Cv*e^2+C*B16+B8 := by
  dsimp only
  have hy0 := hy.1
  have hz0 := hz.1
  have hr0 := hr.1
  have hp0 := hp.1
  have ha0 := ha.1
  have hw0 := hw.1
  let S := 2171904+9216*Cy
  let J := 24576*Cy+12976128
  let A := (17/16)*Cp+C*M+811008+589824*Cy
  let R := 7072+204*Cy+270336*(5+4*Cy)
  let Z := 256*Cf*p^3*F+90112*Cv*e^2+4*B16
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hz4 : z^4 ≤ 1 := pow_le_one₀ hz.1 hz.2
  have hp2 : p^2 ≤ 1 := pow_le_one₀ hp.1 hp.2
  have ha1 : a ≤ 1 := ha.2.trans hp.2
  have hP : x*r*((17/16)*Cp+z^2*(C*M+811008+589824*Cy)) ≤ x*A := by
    have hInside := mul_le_of_le_one_left (show 0 ≤ C*M+811008+589824*Cy by positivity) hz2
    have hFirst := mul_le_mul_of_nonneg_left (add_le_add_left hInside ((17/16)*Cp))
      (mul_nonneg hx hr.1)
    have hSecond := mul_le_mul_of_nonneg_left hr.2 (mul_nonneg hx hA)
    dsimp only [A] at *
    nlinarith only [hFirst,hSecond]
  have hBase : (x*r*((17/16)*Cp+z^2*(C*M+811008+589824*Cy))+R*y)*E ≤
      (A+R)*(x+y)*E := by
    have h0 := mul_le_mul_of_nonneg_right hP hE
    nlinarith only [h0,mul_nonneg (mul_nonneg hA hy.1) hE,mul_nonneg (mul_nonneg hR hx) hE]
  have hH : (4*((542720+2048*Cy)*y+(6144*Cy+3244032*z^2)*x)+1024*(1+Cy)*y)*E+
      256*Cf*p^3*F+5632*e^2*V+4*B16 ≤ (S*y+J*x)*E+Z := by
    have h0 := mul_le_mul_of_nonneg_left hz2 (show 0 ≤ 12976128*x*E by positivity)
    have h1 := mul_le_mul_of_nonneg_left hV (show 0 ≤ 5632*e^2 by positivity)
    dsimp only [S,J,Z]
    nlinarith only [h0,h1]
  have hCoeff : 0 ≤ (C/4)*r*z^4 := by positivity
  have hCoeff1 : (C/4)*r*z^4 ≤ C/4 := by
    have h0 : r*z^4 ≤ 1 := mul_le_one₀ hr.2 (pow_nonneg hz.1 _) hz4
    nlinarith only [mul_le_mul_of_nonneg_left h0 (show 0 ≤ C/4 by positivity)]
  have hHpos : 0 ≤ (S*y+J*x)*E+Z := by dsimp only [Z]; positivity
  have hHpay := mul_le_mul_of_nonneg_left hH hCoeff
  have hMajor := mul_le_mul_of_nonneg_right hCoeff1 hHpos
  have hCross : (S*y+J*x)*E+Z ≤ (S+J)*(x+y)*E+Z := by
    nlinarith only [mul_nonneg (mul_nonneg hS hx) hE,mul_nonneg (mul_nonneg hJ hy.1) hE]
  have hGrad := hHpay.trans (hMajor.trans (mul_le_mul_of_nonneg_left hCross
    (show 0 ≤ C/4 by positivity)))
  have hDpay : a*(8*D) ≤ 8*p^2*Xi := by
    have h0 := mul_le_mul_of_nonneg_left hD (show 0 ≤ 8*a by positivity)
    have h1 := mul_le_mul_of_nonneg_left ha.2 (show 0 ≤ 8*p*Xi by positivity)
    nlinarith only [h0,h1]
  have hWpay : a*(64*w*Q) ≤ 256*Cevt*Cc*p^3*F := by
    have h0 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ a*64*w by positivity)
    have h1 : a*w ≤ Cevt*p^3 := by
      have hh := mul_le_mul ha.2 hw.2 hw.1 hp0
      nlinarith only [hh]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 256*Cc*F by positivity)
    nlinarith only [h0,h2]
  have hVpay : a*(Cgap*e^2*V) ≤ 16*Cgap*Cv*e^2 := by
    have h0 := mul_le_mul_of_nonneg_left hV (show 0 ≤ a*Cgap*e^2 by positivity)
    have h1 := mul_le_mul_of_nonneg_left ha1 (show 0 ≤ 16*Cgap*Cv*e^2 by positivity)
    nlinarith only [h0,h1]
  have hFine : (10*p^3+256*p^4)*Q ≤ 1064*Cc*p^3*F := by
    have h0 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 10*p^3+256*p^4 by positivity)
    have hp43 : p^4 ≤ p^3 := by
      calc
        _ = p^3*p := by ring
        _ ≤ p^3 := mul_le_of_le_one_right (pow_nonneg hp0 _) hp.2
    have h1 := mul_le_mul_of_nonneg_left hp43 (show 0 ≤ 1024*Cc*F by positivity)
    nlinarith only [h0,h1]
  have hVar := mul_le_mul_of_nonneg_left hV (show 0 ≤ 480*e^2 by positivity)
  have hSum := add_le_add (add_le_add (add_le_add (add_le_add hBase hGrad)
    (add_le_add (add_le_add hDpay hWpay) hVpay)) hFine) hVar
  dsimp only [feedback,A,R,S,J,Z] at hSum ⊢
  nlinarith only [hSum]


private theorem tail_compare {q L t : ℝ} (N : Fin 2 → ℕ) (n : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (hV : ∀ h j, j ≤ N h → ∀ i, 0 ≤ variance (μ h j i t)) :
    0 ≤ tail q L t N n μ 16 96 ∧ tail q L t N n μ 8 32 ≤ tail q L t N n μ 16 96 := by
  have hi (h : Fin 2) : 0 ≤ ∑ j ∈ Finset.Ico (n+1) (N h+1),
      ‖HierarchyQuietSelectedNeutralUpperC1.impulse q L (μ h) j t‖ := by positivity
  have hc (h : Fin 2) : 0 ≤ ∑ j ∈ Finset.Ico (n+1) (N h+1),
      Gamma q L j*HierarchyQuietSelectedNeutralUpperC1.groupedCost (μ h) j t := by
    apply Finset.sum_nonneg
    intro j hj
    have hVar : 0 ≤ ∑ i : Fin 4, variance (μ h j i t) :=
      Finset.sum_nonneg (fun i _ => hV h j (by have := (Finset.mem_Ico.mp hj).2; omega) i)
    apply mul_nonneg (Gamma_pos q L j).le
    unfold HierarchyQuietSelectedNeutralUpperC1.groupedCost
    positivity
  have h3 : 0 ≤ tau q L n/(R L n)^3 := div_nonneg (tau_pos q L n).le (pow_pos (R_pos L n) _).le
  have h4 : 0 ≤ tau q L n/(R L n)^4 := div_nonneg (tau_pos q L n).le (pow_pos (R_pos L n) _).le
  constructor
  · unfold tail
    exact Finset.sum_nonneg (fun h _ => by have := hi h; have := hc h; positivity)
  · unfold tail
    apply Finset.sum_le_sum
    intro h _
    nlinarith only [mul_nonneg h3 (hi h),mul_nonneg h4 (hc h)]

/-- The sharp actual center price retains its distinct scaled impulse. -/
def price (q L M C Cy Cp Cf Cv Cc Cevt Cgap : ℝ) (n j : ℕ) (E F Xi Tail : ℝ) : ℝ :=
  feedback M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q)*E+
    (64*C*Cf+(1064+256*Cevt)*Cc)*(positionRatio q L n)^3*F+
    8*(positionRatio q L n)^2*Xi+(22528*C+16*Cgap+7680)*Cv*(eta q L n)^2+(C+1)*Tail
theorem at_time
    {cGap q L T κ Λ M C τStar Cp Cy Cfine Cphase Ccompare Cc Cv Cevt Tail : ℝ} {n : ℕ}
    (hcGap : 0 < cGap) (hT : T ≤ 1) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hCy : 0 ≤ Cy) (hM : 0 ≤ M) (hC : 0 ≤ C) (hCp : 0 ≤ Cp)
    (hCevt : 0 ≤ Cevt) (hCfine : 0 ≤ Cfine) (hCc : 0 ≤ Cc) (hCv : 0 ≤ Cv)
    (hη : ∀ j : Fin n, eta q L j ≤ 1)
    (N : Fin 2 → ℕ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hAligned : HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4)
      M C (1/2) τStar Cp N ConfigurationField.strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hPaid : HierarchyQuietSelectedCoarseComparisonC1.PaidFullGradientCoordinateData q L T κ Λ τStar Cy Cfine N μ n Φ G)
    (hnN : n ≤ N 0)
    (hQuiet : QuietOffsetGrowthData q L Cevt (N 0) (μ 0))
    (hFine : HierarchyQuietSelectedCoarseSlopeC1.FineConfigurationData Cc q L T n μ Φ)
    (k : Fin n) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) T) (hClock : ∀ j : Fin n, t/tau q L j ≤ τStar)
    (hBoxK : ∀ h, (actualParameters q L (μ h) k (Φ k.castSucc h) t).1 ∈ smallSaddleBox)
    (hOffK : ∀ h, ‖(actualParameters q L (μ h) k (Φ k.castSucc h) t).2.2‖ ≤ 1/16)
    (hAxesK : ∀ h, CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (d q L k) 1 (μ h k i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) k (Φ k.castSucc h) t))
    (hBoxN : ∀ h, (actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox)
    (hOffN : ∀ h, ‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16)
    (hAxesN : ∀ h, CenteredChart.axesCLM (fun i => center (CanonicalSpatialRescaling.density (d q L n) 1 (μ h n i t)))=
      FullChartSmooth.inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2)
    (hPos : ∀ h j, j ≤ N h → ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ h j i t x)
    (hTail : tail q L t N n μ 16 96 ≤ Tail)
    :
    let r := fun z => HierarchyAlignedPositions.alignedCenterDifference L (fun h m i => center (μ h m i z)) n k
    let pn := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
    let xi := (positionRatio q L n)⁻¹ • ((pn 1).2.2-(pn 0).2.2)
    let Cgap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    let P := price q L M C Cy Cp Cfine Cv Cc Cevt Cgap n k (coordinateMaximum q L κ Λ μ n Φ G t)
      ‖pn 1-pn 0‖ ‖xi‖ Tail
    HierarchyMatchedLowerAlignedCenterC1.AlignedCenterData cGap q L T κ Λ ((1/2:ℝ)/4)
      M C (1/2) τStar Cp N ConfigurationField.strength μ n G ∧
    HasDerivAt (fun z => r (tau q L n*z))
      (deriv (fun z => r (tau q L n*z)) (t/tau q L n)) (t/tau q L n) ∧
    ‖deriv (fun z => r (tau q L n*z)) (t/tau q L n)‖ ≤ P ∧
    HasDerivAt r (deriv r t) t ∧ tau q L n*‖deriv r t‖ ≤ P := by
  dsimp only
  have hRaw := actual_aligned_mean_weighted_at
    hq hL hScale hCy hM hC hCp hη N μ Φ G hAligned hActual hPaid k t ht hClock
    hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  let p := positionRatio q L n
  let pn := fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let xi := p⁻¹ • ((pn 1).2.2-(pn 0).2.2)
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let V := HierarchyNthSourceGradientClock.varianceFactor q L n (fun i => μ 0 n i t) (fun i => μ 1 n i t)
  let Cgap := HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
  have hL0 : 0 ≤ L := (L_pos_of_log_eight_le hL).le
  have hp0 : 0 < p := positionRatio_pos q L n
  have hp1 : p ≤ 1 := (positionRatio_le_one_eighth hq hL n).trans (by norm_num)
  have hτ1 : tau q L n ≤ 1 := by
    have hδ := (delta_pos hq).le
    have hα := (Scales.alpha_pos hq).le
    rw [tau_eq_exp]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL0)
      (add_nonneg hδ (mul_nonneg hα (sq_nonneg _)))
  have hh1 : h L^beta q ≤ 1 := Real.rpow_le_one (h_pos L).le
    (by rw [Scales.h,Real.exp_le_one_iff]; exact neg_nonpos.mpr hL0) (beta_pos hq).le
  have hA1 : tau q L n*h L^beta q ≤ 1 := mul_le_one₀ hτ1 (Real.rpow_nonneg (h_pos L).le _) hh1
  have hR : R L n ≤ R L k := by
    unfold R
    apply Real.exp_le_exp.mpr
    have hk : (k:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr k.isLt.le
    nlinarith only [mul_nonneg hL0 (sub_nonneg.mpr (pow_le_pow_left₀ (Nat.cast_nonneg k.val) hk 2))]
  have hRatio : d q L n/R L k ≤ p :=
    div_le_div_of_nonneg_left (d_pos q L n).le (R_pos L n) hR
  have hD : ‖(pn 1).2.2-(pn 0).2.2‖ ≤ p*‖xi‖ := by
    have hEq : p • xi = (pn 1).2.2-(pn 0).2.2 := by
      dsimp only [xi]; rw [smul_smul,mul_inv_cancel₀ hp0.ne',one_smul]
    rw [← hEq,norm_smul,Real.norm_eq_abs,abs_of_pos hp0]
  have hQ : Q ≤ 4*Cc*‖pn 1-pn 0‖ := (hFine t (Ioo_subset_Icc_self ht)).2.2.2.2.2.2
  have hV : V ≤ 16*Cv := by
    unfold V HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L n))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hPosVar (h : Fin 2) (j : ℕ) (hj : j ≤ N h) (i : Fin 4) : 0 ≤ variance (μ h j i t) := by
    apply integral_nonneg_of_ae
    filter_upwards [hPos h j hj i] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  obtain ⟨hB0,hB8⟩ := tail_compare N n μ hPosVar
  have hNum := scalar_payment (M:=M) (C:=C) (Cy:=Cy) (Cp:=Cp) (Cf:=Cfine) (Cv:=Cv) (Cc:=Cc)
    (Cevt:=Cevt) (Cgap:=Cgap) (x:=tau q L n/tau q L k) (y:=tau q L n*h L^beta q)
    (z:=eta q L k) (r:=d q L k/R L k) (p:=p) (a:=d q L n/R L k) (e:=eta q L n)
    (E:=E) (F:=‖pn 1-pn 0‖) (Xi:=‖xi‖) (D:=‖(pn 1).2.2-(pn 0).2.2‖) (w:=‖(pn 0).2.2‖)
    (Q:=Q) (V:=V) (B8:=tail q L t N n μ 8 32) (B16:=tail q L t N n μ 16 96)
    hM hC hCy hCp hCfine hCv hCc (by unfold Cgap HierarchyCentroidAverage.hessianConstant; positivity)
    (div_pos (tau_pos q L n) (tau_pos q L k)).le
    ⟨mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _),hA1⟩ ⟨(eta_pos q L k).le,hη k⟩
    ⟨(positionRatio_pos q L k).le,(positionRatio_le_one_eighth hq hL k).trans (by norm_num)⟩ ⟨hp0.le,hp1⟩
    ⟨(div_pos (d_pos q L n) (R_pos L k)).le,hRatio⟩ (by unfold E coordinateMaximum; positivity) (norm_nonneg _) (norm_nonneg _)
    hD ⟨norm_nonneg _,ActualCoarseFineObserverSharpPayment.quiet_offset_bound hq hL0 hCevt (μ 0) hQuiet ⟨n,Nat.lt_succ_of_le hnN⟩ t ⟨ht.1.le,ht.2.le.trans hT⟩⟩ hQ hV hB0
  have hTailPay : C*tail q L t N n μ 16 96+tail q L t N n μ 8 32 ≤ (C+1)*Tail := by
    have h0 := mul_le_mul_of_nonneg_left hTail hC
    linarith only [h0,hB8.trans hTail]
  have hPaidNum := hNum.trans (show _ ≤ price q L M C Cy Cp Cfine Cv Cc Cevt Cgap n k E ‖pn 1-pn 0‖ ‖xi‖ Tail by
    unfold price
    simp only [p]
    linarith only [hTailPay])
  have hBudget := hPaidNum
  simp only [tail,Fin.sum_univ_two,HierarchyQuietSelectedNeutralUpperC1.impulse,
    HierarchyQuietSelectedNeutralUpperC1.groupedCost,price,E,p,pn,Q,V,Cgap,xi,add_assoc] at hBudget
  have hRNorm := hRaw.2.2
  simp only [add_assoc] at hRNorm
  have hAt := hAligned rfl k t ht hClock
    (fun h => actualParameters q L (μ h) k (Φ k.castSucc h) t)
    (fun h => actualParameters q L (μ h) n (Φ (Fin.last n) h) t)
    hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  have hBound : ‖deriv (fun z =>
      HierarchyAlignedPositions.alignedCenterDifference L
        (fun h m i => center (μ h m i (tau q L n*z))) n k) (t/tau q L n)‖ ≤
      price q L M C Cy Cp Cfine Cv Cc Cevt Cgap n k E ‖pn 1-pn 0‖ ‖xi‖ Tail := by
    simpa only [price,add_assoc] using hRNorm.trans hBudget
  refine ⟨hRaw.1,?_,hBound,?_,?_⟩
  · rw [hAt.2.2.2.1.deriv]
    exact hAt.2.2.2.1
  · rw [hAt.2.2.1.deriv]
    exact hAt.2.2.1
  · have hid : tau q L n*‖deriv
        (fun z => HierarchyAlignedPositions.alignedCenterDifference L
          (fun h m i => center (μ h m i z)) n k) t‖ =
        ‖deriv (fun z => HierarchyAlignedPositions.alignedCenterDifference L
          (fun h m i => center (μ h m i (tau q L n*z))) n k) (t/tau q L n)‖ := by
      rw [hAt.2.2.1.deriv,hAt.2.2.2.1.deriv,norm_smul,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (R_pos L k).le),
        Real.norm_of_nonneg (div_pos (tau_pos q L n) (R_pos L k)).le]
      ring
    exact hid.le.trans hBound

end EulerLean.Patch.ActualCoarseAlignedCenterSharpPayment
