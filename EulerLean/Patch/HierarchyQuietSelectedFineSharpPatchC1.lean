import EulerLean.Patch.HierarchyNormalizedOffsetErrorSharpPairAt
import EulerLean.Patch.HierarchyNthSourceGradientClock
import EulerLean.Patch.HierarchyNormalizedPatchRemainderC1
import EulerLean.Patch.HierarchyNormalizedSourceHessianAt
import EulerLean.Patch.SourceNormalizedCentroidErrorC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Vortex.SourceQuietChartClosure
import EulerLean.Patch.HierarchyCentroidAverage
import EulerLean.Patch.HierarchyUpperMeanAffineC1
import EulerLean.Vortex.SourceOffsetProjection
import EulerLean.Patch.HierarchyQuietSelectedCoarseSlopeC1
import EulerLean.Patch.HierarchyQuietSelectedCoarseComparisonC1
import Mathlib.Analysis.Calculus.Deriv.Slope
import EulerLean.Scales.Margins
import EulerLean.Patch.HierarchyExteriorFiniteGradient

/-! PRIVATE literal observing-shape finite sum payment, with BOTH receivers.
Only scalar radius/position bounds are used; no field/phase/factory is chosen. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedActualAlignedMeanWeightedPaymentHelper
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
        (6528+196*Cy)*A*E+256*A*(Scales.positionRatio q L n)^2*Q:=by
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
  have hN:=weighted_sum_bound (Scales.tau_pos q L n).le (hR k) (show 0≤2*p^2 by positivity)
    (show 0≤(11520+384*Cy)*E+16*Q by positivity) Finset.univ
    (fun j:Fin n=>Scales.Gamma q L j) (fun j=>ell j n) (fun j=>B j n)
    (fun j=>(Scales.Gamma_pos q L j).le) (fun j=>hell j n)
    (fun j _=>hBn j) (fun j _=>hRatioN j) (hMass n Finset.univ)
  have hp:p≤1/8:=Scales.positionRatio_le_one_eighth hq hL n
  have hp0:0≤p:=(Scales.positionRatio_pos q L n).le
  have hps:p^2≤1/64:=by nlinarith only [mul_self_le_mul_self hp0 hp]
  have hA:0≤A:=mul_nonneg ht0.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hnp:=mul_le_mul_of_nonneg_right hps (show 0≤16*A*(11520+384*Cy)*E by positivity)
  have hAdd:=add_le_add hK hN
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
         (6528+196*Cy)*A*E+256*A*(Scales.positionRatio q L n)^2*Q):=by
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
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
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
  have hShapePaid:BshapeSum≤(6528+196*Cy)*An*En+256*An*pnRatio^2*Qfine:=hShape.2.2.2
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

end EulerLean.Patch.SelectedActualAlignedMeanWeightedPaymentHelper

namespace EulerLean.Patch.SelectedActualAlignedMeanWeightedPaymentHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyMatchedLowerAlignedCenterC1 ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem native_rebase {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r:ℝ→F) {τ t tin s:ℝ} {v:F} (hτ:τ≠0)
    (hTime:time tin τ s=t)
    (hNative:HasDerivAt (fun z=>r (τ*z)) v (t/τ)):
    HasDerivAt (fun z=>r (time tin τ z)) v s:=by
  have hAge:s+tin/τ=t/τ:=by
    dsimp only [time] at hTime
    apply (eq_div_iff hτ).mpr
    calc
      (s+tin/τ)*τ=τ*s+tin:=by rw [add_mul,div_mul_cancel₀ _ hτ];ring
      _=t:=by linarith only [hTime]
  have hAt:HasDerivAt (fun z=>r (τ*z)) v (s+tin/τ):=by
    rw [hAge]
    exact hNative
  have hComp:=hAt.scomp s ((hasDerivAt_id s).add_const (tin/τ))
  convert hComp using 1
  · funext z
    dsimp only [Function.comp_def,time,id_eq]
    congr 1
    field_simp
    ring
  · simp only [one_smul]

private theorem native_rebase_slope {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r:ℝ→F) {τ t tin s B:ℝ} {v:F} (hτ:τ≠0)
    (hTime:time tin τ s=t)
    (hNative:HasDerivAt (fun z=>r (τ*z)) v (t/τ)) (hB:‖v‖≤B):
    HasDerivAt (fun z=>r (time tin τ z)) v s ∧
    ‖deriv (fun z=>r (time tin τ z)) s‖≤B ∧
    ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (‖r (time tin τ (s+h))‖-‖r (time tin τ s)‖)/h<B+ε:=by
  have hJet:=native_rebase r hτ hTime hNative
  refine ⟨hJet,by rw [hJet.deriv];exact hB,?_⟩
  intro ε hε
  let path:=fun z=>r (time tin τ z)
  have hShift:HasDerivAt (fun h=>path (s+h)) v 0:=by
    have hAt:HasDerivAt path v (s+id (0:ℝ)):=by
      simpa only [id_eq,add_zero] using hJet
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add s)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le (s:=Ioi (0:ℝ))
    (hB.trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  change (‖path (s+h)‖-‖path s‖)/h<B+ε
  rw [div_eq_mul_inv,mul_comm]
  simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos] using hh

private theorem actual_aligned_mean_observed_slope_at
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
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (tinObs sObs:ℝ)
    (hObs:SourceNormalizationJetsC1.time tinObs (Scales.tau q L n) sObs=t):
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
    (AlignedCenterData cGap q L T κ Λ R M C (1/2) τStar Cp N strength μ n G ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*DeltaN+4*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1) ∧
    HasDerivAt (fun z=>r (SourceNormalizationJetsC1.time tinObs τn z))
      (deriv (fun s=>r (τn*s)) (t/τn)) sObs ∧
    ‖deriv (fun z=>r (SourceNormalizationJetsC1.time tinObs τn z)) sObs‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (‖r (SourceNormalizationJetsC1.time tinObs τn (sObs+h))‖-
        ‖r (SourceNormalizationJetsC1.time tinObs τn sObs)‖)/h<
      ((Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1)+ε:=by
  let pn:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let pk:=fun h=>actualParameters q L (μ h) k (Φ k.castSucc h) t
  let τn:=Scales.tau q L n
  let b:=fun h m i t=>center (μ h m i t)
  let r:=fun s=>HierarchyAlignedPositions.alignedCenterDifference L (fun h m i=>b h m i s) n k
  have hOld:=actual_aligned_mean_weighted_at hq hL hScale hCy hM hC hCp hη N μ Φ G
    hAligned hActual hPaid k t ht hClock hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  have hRaw:=hAligned rfl k t ht hClock pk pn hBoxK hOffK hAxesK hBoxN hOffN hAxesN
  have hNative:=hRaw.2.2.2.1.differentiableAt.hasDerivAt
  have hTransfer:=native_rebase_slope r (Scales.tau_pos q L n).ne' hObs hNative hOld.2.2
  exact ⟨hOld,hTransfer⟩

end EulerLean.Patch.SelectedActualAlignedMeanWeightedPaymentHelper

namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyMatchedLowerAlignedCenterC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchyQuietSelectedLowerGraphMaximumC1 HierarchyQuietSelectedPrefixLowerFieldC1
open HierarchyQuietSelectedCommonLowerJetsC1
open QuietHierarchyEulerParameterFamily ClusterCorrectedTransport
open scoped ENNReal Topology

private def ObservedAlignedMeanData (cGap q L T κ Λ M C τStar Cp Cy Cfine:ℝ)
    (N:Fin 2→ℕ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀k:Fin n,∀t∈Ioo (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    ∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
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
    (AlignedCenterData cGap q L T κ Λ R M C (1/2) τStar Cp N strength μ n G ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*DeltaN+4*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1) ∧
    HasDerivAt (fun z=>r (SourceNormalizationJetsC1.time tinObs τn z))
      (deriv (fun s=>r (τn*s)) (t/τn)) sObs ∧
    ‖deriv (fun z=>r (SourceNormalizationJetsC1.time tinObs τn z)) sObs‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (‖r (SourceNormalizationJetsC1.time tinObs τn (sObs+h))‖-
        ‖r (SourceNormalizationJetsC1.time tinObs τn sObs)‖)/h<
      ((Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1)+ε

private def SelectedAlignedMeanCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G

private theorem strengthen_aligned
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hap:0<ap) (hCy:1≤Cy) (hCgraph:1≤Cgraph) (hCp:0<Cp)
    (hEta:∀j:ℕ,Scales.eta q L j≤1)
    (hOld:SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedAlignedMeanCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hRaw:=hG.1.1.1
  have hRadius:((1/2:ℝ)/4)=1/8:=by norm_num
  have hAligned:AlignedCenterData (ap/2) q L T (1/4) Λ ((1/2:ℝ)/4) (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph
      (1/2) τStar Cp (fun _=>N) strength μ n G:=by
    rw [hRadius]
    exact hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hGradient:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hM:0≤(7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))):=by positivity
  have hNew:ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
      (fun _=>N) μ n Φ G:=by
    intro k t ht hClock tinObs sObs hObs
    have hParam (h:Fin 2) (j:Fin ((n:ℕ)+1)):=hΦ.2.2.1 t ⟨ht.1.le,ht.2.le⟩ h j
    exact SelectedActualAlignedMeanWeightedPaymentHelper.actual_aligned_mean_observed_slope_at
      hq hL hScale (zero_le_one.trans hCy) hM (zero_le_one.trans hCgraph) hCp.le
      (fun j=>hEta j) (fun _=>N) μ Φ G hAligned hG.2.1 hGradient k t ht hClock
      (fun h=>(hParam h k.castSucc).2.1) (fun h=>(hParam h k.castSucc).2.2.1)
      (fun h=>(hParam h k.castSucc).2.2.2)
      (fun h=>(hParam h (Fin.last n)).2.1) (fun h=>(hParam h (Fin.last n)).2.2.1)
      (fun h=>(hParam h (Fin.last n)).2.2.2) tinObs sObs hObs
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! ALIGNED_MEAN_FACTORY_START -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1
private theorem exists_aligned_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  apply (HierarchyQuietSelectedCoarseSlopeC1.exists_paid_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hCoarse:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPaid:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hηOne:ηGraph≤1:=by
    have hh:ηGraph<((1/2:ℝ)/4)/16:=h9.1.2
    linarith only [hh]
  have hEta (j:ℕ):Scales.eta q L j≤1:=
    ((hLData.2.2.2.2.2.2.2.2.1) j).le.trans hηOne
  have hNew:=strengthen_aligned hq hNumeric.1 hNumeric.2.1 hap h3.1 h12.1 h6.1 hEta hPaid
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hCoarse,hPaid,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! PRIVATE exact fine scaled-offset jet, source23/53–54.
The SAME selected real lifts and true vector jets are consumed; no phase,
field, cutoff, graph at n or differential inequality is chosen or assumed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineScaledOffsetJetHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyNormalizedRemoteSplit SourceOffsetProjection
open scoped ENNReal Topology

private def FineScaledOffsetData (q L t tinObs sObs:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  (∀h,HierarchySourceFullParameterJetC1.OffsetQueryData q L 0 u n N (Ω h) (μ h)) ∧
  (∀h,HasDerivAt (χ h) (projected (Y h) (Hl h)+projected (Y h) (Hu h)+Loff (e h)) sObs) ∧
  HasDerivAt ξ rhs sObs ∧ deriv ξ sObs=rhs

private theorem fine_scaled_offset_at {q L T t tinObs sObs:ℝ} {n N:ℕ}
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t):
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n)):=by
  refine ⟨hJets,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let r:=fun h=>projected (Y h) (Hl h)+projected (Y h) (Hu h)+Loff (e h)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  have hAt:=hJets (Fin.last n) t ht
  have hObserved:=(hAt.2 tinObs sObs hObs).1
  have hChi (h:Fin 2):HasDerivAt (χ h) (r h) sObs:=by
    let proj:Parameters→L[ℝ]Plane:=
      (ContinuousLinearMap.snd ℝ ℝ Plane).comp
        (ContinuousLinearMap.snd ℝ SourceShapeProjection.Shape (ℝ×Plane))
    have hh:=proj.hasFDerivAt.comp_hasDerivAt sObs (hObserved h).1
    apply hh.congr_deriv
    change (τ/τ) • r h=r h
    rw [div_self (Scales.tau_pos q L n).ne',one_smul]
  have hSplit:r 1-r 0=Dl+Du+Loff (e 1-e 0):=by
    rw [map_sub]
    dsimp only [r,Dl,Du]
    abel
  have hXi:HasDerivAt ξ rhs sObs:=by
    have hh:=((hChi 1).sub (hChi 0)).const_smul p⁻¹
    simpa only [hSplit,Pi.smul_apply,Pi.sub_apply,ξ,rhs] using! hh
  exact ⟨hAt.1,hChi,hXi,hXi.deriv⟩

end EulerLean.Patch.SelectedFineScaledOffsetJetHelper

/-! PRIVATE payment of the actual fine-offset term, keeping its original age.
No fine error, variance, impulse tail or stopped condition is absorbed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineWeightedMeanPaymentHelper
open Set MeasureTheory Euler Vortex CorrectedEnergyStatic CanonicalSpatialRescaling
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedScaledPhaseC1
open SourceNormalizationJetsC1
open scoped ENNReal

private theorem scalar_payment {d Rn Rk p B T Q Z:ℝ} {chi0 chi1 xi:Plane}
    (hRk:0<Rk) (hp:0<p) (hd:d=p*Rn) (hRn:0<Rn)
    (hQ:0≤Q) (hDelta:chi1-chi0=p • xi) (hQuiet:‖chi0‖≤p*B*T):
    (d/Rk)*(8*‖chi1-chi0‖+64*‖chi0‖*Q+Z)≤
      (Rn/Rk)*p^2*(8*‖xi‖+64*B*T*Q)+(d/Rk)*Z:=by
  have hNorm:‖chi1-chi0‖=p*‖xi‖:=by
    rw [hDelta,norm_smul,Real.norm_of_nonneg hp.le]
  have hWeight:=mul_le_mul_of_nonneg_right hQuiet hQ
  have hInside:8*‖chi1-chi0‖+64*‖chi0‖*Q+Z≤
      8*(p*‖xi‖)+64*(p*B*T*Q)+Z:=by
    rw [hNorm]
    nlinarith only [hWeight]
  have hd0:0≤d:=by rw [hd];exact (mul_pos hp hRn).le
  exact (mul_le_mul_of_nonneg_left hInside (div_nonneg hd0 hRk.le)).trans_eq (by rw [hd];ring)

private theorem weighted_query_at {q L tin S Cscaled Cevt Cgap Rk:ℝ} {n:ℕ}
    (hRk:0<Rk)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ)
    (hScaled:ScaledQueryData q L tin S Cscaled Cevt n μ Φ)
    (s:ℝ) (hs:s∈Icc (-(tin/Scales.tau q L n)) S)
    (hFirst:∀h i,
      Integrable (fun x:Plane=>μ h n i (time tin (Scales.tau q L n) s) x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ h n i (time tin (Scales.tau q L n) s)) x • x) volume):
    let t:=time tin (Scales.tau q L n) s
    let p:=Scales.positionRatio q L n
    let B:=Cevt*p^2
    let T:=tin/Scales.tau q L n+s
    let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
    let xi:=p⁻¹ • (chi 1-chi 0)
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ h n i t) x • x) volume) ∧
    ScaledQueryData q L tin S Cscaled Cevt n μ Φ ∧
    chi 1-chi 0=p • xi ∧ ‖chi 0‖≤p*B*T ∧ 0≤T ∧ 0≤B ∧
    B≤Cevt*(Scales.tau q L n*Scales.h L^Scales.beta q) ∧ p^2*B*T≤1 ∧
    (Scales.d q L n/Rk)*(8*‖chi 1-chi 0‖+64*‖chi 0‖*Q+Cgap*(Scales.eta q L n)^2*V)≤
      (Scales.R L n/Rk)*p^2*(8*‖xi‖+64*B*T*Q)+
        (Scales.d q L n/Rk)*Cgap*(Scales.eta q L n)^2*V:=by
  let t:=time tin (Scales.tau q L n) s
  let p:=Scales.positionRatio q L n
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
  let xi:=p⁻¹ • (chi 1-chi 0)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  have hAt:=hScaled s hs
  have hQ:0≤Q:=div_nonneg (Finset.sum_nonneg (fun _ _=>norm_nonneg _)) (Scales.d_pos q L n).le
  have hd:Scales.d q L n=p*Scales.R L n:=by
    dsimp only [p,Scales.positionRatio]
    rw [div_mul_cancel₀ _ (Scales.R_pos L n).ne']
  refine ⟨hFirst,hScaled,hAt.1,hAt.2.1,hAt.2.2.1,hAt.2.2.2.1,hAt.2.2.2.2.1,hAt.2.2.2.2.2.1,?_⟩
  have hh:=scalar_payment hRk (Scales.positionRatio_pos q L n) hd (Scales.R_pos L n) hQ hAt.1 hAt.2.1
    (Z:=Cgap*(Scales.eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t))
  exact hh.trans_eq (by dsimp only [chi,xi,p,t,Q,actualParameters];ring)

end EulerLean.Patch.SelectedFineWeightedMeanPaymentHelper

/-! FINE_SELECTED_EXTENSION_START: same selected Phi/G and original physical age. -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyMatchedLowerAlignedCenterC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchyQuietSelectedLowerGraphMaximumC1 HierarchyQuietSelectedPrefixLowerFieldC1
open HierarchyQuietSelectedCommonLowerJetsC1 HierarchyQuietSelectedScaledPhaseC1
open QuietHierarchyEulerParameterFamily ClusterCorrectedTransport
open scoped ENNReal Topology

private def FineWeightedMeanData (q L T Cscaled Cevt Cgap:ℝ) (n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Φ:Fin 2→ℝ→ℝ):Prop:=
  ∀k:Fin n,∀tPhys∈Icc (0:ℝ) T,
    let tin:ℝ:=0
    let S:=T/Scales.tau q L n
    let s:=tPhys/Scales.tau q L n
    let Rk:=Scales.R L k
    let t:=time tin (Scales.tau q L n) s
    let p:=Scales.positionRatio q L n
    let B:=Cevt*p^2
    let T:=tin/Scales.tau q L n+s
    let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
    let xi:=p⁻¹ • (chi 1-chi 0)
    let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ h n i t) x • x) volume) ∧
    ScaledQueryData q L tin S Cscaled Cevt n μ Φ ∧
    chi 1-chi 0=p • xi ∧ ‖chi 0‖≤p*B*T ∧ 0≤T ∧ 0≤B ∧
    B≤Cevt*(Scales.tau q L n*Scales.h L^Scales.beta q) ∧ p^2*B*T≤1 ∧
    (Scales.d q L n/Rk)*(8*‖chi 1-chi 0‖+64*‖chi 0‖*Q+Cgap*(Scales.eta q L n)^2*V)≤
      (Scales.R L n/Rk)*p^2*(8*‖xi‖+64*B*T*Q)+
        (Scales.d q L n/Rk)*Cgap*(Scales.eta q L n)^2*V

private def SelectedAlignedFineCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        ∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))

private theorem strengthen_fine
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hOld:SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedAlignedFineCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  have hJets:ActualParameterJetsData q L T n N Ω μ Φ:=hG.2.2.2.2.2.2.2.2.1
  have hFine:FineWeightedMeanData q L T Cscaled Cevt
      (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)):=by
    intro k tPhys ht
    let τ:=Scales.tau q L n
    have hτ:0<τ:=Scales.tau_pos q L n
    have hTime:time 0 τ (tPhys/τ)=tPhys:=by
      rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
    have hs:tPhys/τ∈Icc (-(0/τ)) (T/τ):=by
      simpa only [zero_div,neg_zero] using
        (show tPhys/τ∈Icc (0:ℝ) (T/τ) from
          ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).2 ht.2⟩)
    have hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/τ) Cscaled Cevt n μ (Φ (Fin.last n)):=
      (hΦ.1 (Fin.last n)).2.2.1
    have hFirst:∀h i,
        Integrable (fun x:Plane=>μ h n i (time 0 τ (tPhys/τ)) x • x) volume ∧
        Integrable (fun x:Plane=>density (Scales.d q L n) 1 (μ h n i (time 0 τ (tPhys/τ))) x • x) volume:=by
      rw [hTime]
      exact fun h i=>⟨((hΦ.2.2.1 tPhys ht h (Fin.last n)).1 i).1,
        ((hΦ.2.2.1 tPhys ht h (Fin.last n)).1 i).2.1⟩
    exact SelectedFineWeightedMeanPaymentHelper.weighted_query_at (Scales.R_pos L k) μ
      (Φ (Fin.last n)) hScaled (tPhys/τ) hs hFirst
  have hJetFine:∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
      SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n)):=by
    intro t ht tinObs sObs hObs
    exact (SelectedFineScaledOffsetJetHelper.fine_scaled_offset_at Ω μ Φ hJets ht hObs).2
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hFine,hJetFine⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! FINE_SELECTED_FACTORY_START -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1
private theorem exists_aligned_fine_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  apply (exists_aligned_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hCoarse:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPaid:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAligned:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_fine hAligned
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hCoarse,hPaid,hAligned,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! PRIVATE SAME-G normalized fine lower field: literal second derivatives
and proportional offset remainders. No scalar payment or factory is selected. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineLowerOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerCenteredFieldC1 SourceOffsetProjection
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

private theorem second_sum {ι:Type*}[Fintype ι](f:ι→Plane→Plane)(x:Plane)
    (hf:∀i,ContDiffAt ℝ 2 (f i) x):
    fderiv ℝ (fderiv ℝ (fun y=>∑i,f i y)) x=∑i,fderiv ℝ (fderiv ℝ (f i)) x:=by
  have hNear:∀ᶠy in 𝓝 x,∀i,ContDiffAt ℝ 2 (f i) y:=
    eventually_all.mpr (fun i=>(hf i).eventually (by norm_num))
  have hGrad:fderiv ℝ (fun y=>∑i,f i y)=ᶠ[𝓝 x] (fun y=>∑i,fderiv ℝ (f i) y):=by
    filter_upwards [hNear] with y hy
    exact fderiv_fun_sum (fun i _=>(hy i).differentiableAt (by norm_num))
  have hD:HasFDerivAt (fun y=>∑i,fderiv ℝ (f i) y)
      (∑i,fderiv ℝ (fderiv ℝ (f i)) x) x:=by
    apply HasFDerivAt.fun_sum
    intro i _
    exact (((hf i).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  exact (hD.congr_of_eventuallyEq hGrad).fderiv

private theorem second_sub {f0 f1:Plane→Plane}{x:Plane}
    (h0:ContDiffAt ℝ 2 f0 x)(h1:ContDiffAt ℝ 2 f1 x):
    fderiv ℝ (fderiv ℝ (f1-f0)) x=fderiv ℝ (fderiv ℝ f1) x-fderiv ℝ (fderiv ℝ f0) x:=by
  have hg:fderiv ℝ (f1-f0)=ᶠ[𝓝 x] (fun y=>fderiv ℝ f1 y-fderiv ℝ f0 y):=by
    filter_upwards [h0.eventually (by norm_num),h1.eventually (by norm_num)] with y hy0 hy1
    exact fderiv_fun_sub (hy1.differentiableAt (by norm_num)) (hy0.differentiableAt (by norm_num))
  have hD:=(((h1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).sub
    (((h0.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt)
  exact (hD.congr_of_eventuallyEq hg).fderiv

private theorem normalized_jets {d τ:ℝ}(hd:d≠0)(U:Plane→Plane)(c z:Plane)
    (hU:ContDiffAt ℝ 2 U (c+d • z)):
    let F:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
    ContDiffAt ℝ 2 F z ∧
    HasFDerivAt F (τ • fderiv ℝ U (c+d • z)) z ∧
    HasFDerivAt (fderiv ℝ F)
      (τ • ((fderiv ℝ (fderiv ℝ U) (c+d • z)).comp (d • ContinuousLinearMap.id ℝ Plane))) z:=by
  dsimp only
  let F:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
  have hAff (w:Plane):HasFDerivAt (fun z:Plane=>c+d • z) (d • ContinuousLinearMap.id ℝ Plane) w:=
    ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
  have hFirst (w:Plane)(hw:DifferentiableAt ℝ U (c+d • w)):
      HasFDerivAt F (τ • fderiv ℝ U (c+d • w)) w:=by
    have hh:=(((hw.hasFDerivAt.comp w (hAff w)).sub_const (U c)).const_smul (τ/d))
    convert! hh using 1
    ext v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_smul,div_mul_cancel₀ _ hd]
  have hNear:∀ᶠw in 𝓝 (c+d • z),ContDiffAt ℝ 2 U w:=hU.eventually (by norm_num)
  have hGrad:fderiv ℝ F=ᶠ[𝓝 z] (fun w=>τ • fderiv ℝ U (c+d • w)):=by
    filter_upwards [(hAff z).continuousAt.tendsto.eventually hNear] with w hw
    exact (hFirst w (hw.differentiableAt (by norm_num))).fderiv
  have hDU:=((hU.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hSecond:=(hDU.comp z (hAff z)).const_smul τ
  have hAffC2:ContDiffAt ℝ 2 (fun w:Plane=>c+d • w) z:=
    contDiffAt_const.add (contDiffAt_id.const_smul d)
  have hConst:ContDiffAt ℝ 2 (fun _:Plane=>U c) z:=contDiffAt_const
  have hFC2:ContDiffAt ℝ 2 F z:=((hU.comp z hAffC2).sub hConst).const_smul (τ/d)
  exact ⟨hFC2,hFirst z (hU.differentiableAt (by norm_num)),hSecond.congr_of_eventuallyEq hGrad⟩

private theorem scaled_second_norm {τ d H:ℝ}(hτ:0≤τ)(hd:0≤d)
    (A:Plane→L[ℝ](Plane→L[ℝ]Plane))(hA:‖A‖≤H):
    ‖τ • (A.comp (d • ContinuousLinearMap.id ℝ Plane))‖≤τ*d*H:=by
  rw [norm_smul,Real.norm_of_nonneg hτ]
  have hh:=mul_le_mul_of_nonneg_left (A.opNorm_comp_le (d • ContinuousLinearMap.id ℝ Plane)) hτ
  rw [norm_smul,Real.norm_of_nonneg hd,ContinuousLinearMap.norm_id,mul_one] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hd) hτ)).trans_eq (by ring)

/-- OUTPUT only: actual first rows, genuine spatial jets, literal second-derivative
sums, and actual centered-gradient bounds at one original physical time. -/
def NormalizedLowerSecondData (q L κ Λ:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>fderiv ℝ (F h) 0
  (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
    Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
    center (density d 1 (μ h n i t))=d⁻¹ • b h n i) ∧
  (∀h z,z∈Metric.closedBall (0:Plane) 2→
    ContDiffAt ℝ 2 (F h) z ∧ HasFDerivAt (F h) (τ • fderiv ℝ (U h) (c h+d • z)) z ∧
    HasFDerivAt (fderiv ℝ (F h)) (fderiv ℝ (fderiv ℝ (F h)) z) z ∧
    ‖fderiv ℝ (fderiv ℝ (F h)) z‖≤A2) ∧
  (∀z∈Metric.closedBall (0:Plane) 2,ContDiffAt ℝ 2 (F 1-F 0) z ∧
    ‖fderiv ℝ (fderiv ℝ (F 1)) z-fderiv ℝ (fderiv ℝ (F 0)) z‖≤D2 ∧
    ‖fderiv ℝ (fderiv ℝ (F 1-F 0)) z‖≤D2) ∧
  0≤A2 ∧ 0≤D2 ∧ (∀h,F h 0=0 ∧ ‖J h‖≤32*(τ*Scales.h L^Scales.beta q)) ∧
  ‖J 1-J 0‖≤B ∧ (n=0→A2=0 ∧ D2=0 ∧ B=0 ∧ ∀h,F h=0)


/-- PRIVATE closed-parent application: physical signed fields are identified
before any spatial derivative, and the SAME first rows precede the mean. -/
private theorem normalized_lower_second_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t:=by
  classical
  refine ⟨hMean,hCentered,hActual,?_⟩
  dsimp only [NormalizedLowerSecondData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>fderiv ℝ (F h) 0
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have h0:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hCenteredAt:=hCentered t ht hClock
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      center (density d 1 (μ h n i t))=d⁻¹ • b h n i:=hCenteredAt.1 h i
  let V:=fun h (j:Fin n) l=>canonicalVelocity (fun w=>(Scales.Gamma q L j*strength l)*μ h j l t w)
  have hTag (h:Fin 2)(j:Fin n)(l:Fin 4)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):
      ContDiffAt ℝ 2 (V h j l) x ∧
      ‖fderiv ℝ (fderiv ℝ (V h j l)) x‖≤2*Scales.Gamma q L j/(ell j)^3:=
    (hMean j n le_rfl (Ne.symm (Nat.ne_of_lt j.isLt)) t ht (hClock j)).1 l h x hx
  have hUEq (h:Fin 2):U h=(fun x=>∑j:Fin n,∑l:Fin 4,V h j l x):=by
    funext x
    simp only [U,HierarchyNormalizedRemoteSplit.lower,HierarchyVelocitySplitting.configuration]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    exact (congrFun (CanonicalHierarchyComponent.canonical_mul (Scales.Gamma q L j*strength l) (μ h j l t)) x).symm
  have hUC2 (h:Fin 2)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):ContDiffAt ℝ 2 (U h) x:=by
    rw [hUEq h]
    exact ContDiffAt.sum (fun j (_:j∈Finset.univ)=>ContDiffAt.sum (fun l (_:l∈Finset.univ)=>(hTag h j l x hx).1))
  have hUSec (h:Fin 2)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):
      fderiv ℝ (fderiv ℝ (U h)) x=∑j:Fin n,∑l:Fin 4,fderiv ℝ (fderiv ℝ (V h j l)) x:=by
    rw [hUEq h,second_sum (fun (j:Fin n) y=>∑l:Fin 4,V h j l y) x
      (fun j=>ContDiffAt.sum (fun l (_:l∈Finset.univ)=>(hTag h j l x hx).1))]
    exact Finset.sum_congr rfl (fun j _=>second_sum (V h j) x (fun l=>(hTag h j l x hx).1))
  have hUAbs (h:Fin 2)(x:Plane)(hx:x∈Metric.closedBall (c h) (2*d)):
      ‖fderiv ℝ (fderiv ℝ (U h)) x‖≤∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3:=by
    rw [hUSec h x hx]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _=>(hTag h j l x hx).2))))
  have hPoint (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      c h+d • z∈Metric.closedBall (c h) (2*d):=by
    have hh:‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left hh hd.le).trans_eq (mul_comm _ _)
  have hOffset (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      d • z∈Metric.closedBall (0:Plane) (2*d):=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero,add_sub_cancel_left] using hPoint 0 z hz
  have hUDiff (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fderiv ℝ (U 1)) (c 1+d • z)-fderiv ℝ (fderiv ℝ (U 0)) (c 0+d • z)‖≤
      ∑j:Fin n,∑l:Fin 4,Hd j l:=by
    rw [hUSec 1 _ (hPoint 1 z hz),hUSec 0 _ (hPoint 0 z hz),←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [←Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [norm_sub_rev]
    exact (hMean j n le_rfl (Ne.symm (Nat.ne_of_lt j.isLt)) t ht (hClock j)).2 l (d • z) (hOffset z hz)
  have hJets (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ContDiffAt ℝ 2 (F h) z ∧ HasFDerivAt (F h) (τ • fderiv ℝ (U h) (c h+d • z)) z ∧
      HasFDerivAt (fderiv ℝ (F h))
        (τ • ((fderiv ℝ (fderiv ℝ (U h)) (c h+d • z)).comp (d • ContinuousLinearMap.id ℝ Plane))) z:=
    normalized_jets hd.ne' (U h) (c h) z (hUC2 h _ (hPoint h z hz))
  have hA (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fderiv ℝ (F h)) z‖≤A2:=by
    rw [(hJets h z hz).2.2.fderiv]
    exact scaled_second_norm hτ.le hd.le _ (hUAbs h _ (hPoint h z hz))
  have hD (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (fderiv ℝ (F 1)) z-fderiv ℝ (fderiv ℝ (F 0)) z‖≤D2:=by
    have he:fderiv ℝ (fderiv ℝ (F 1)) z-fderiv ℝ (fderiv ℝ (F 0)) z=
        τ • ((fderiv ℝ (fderiv ℝ (U 1)) (c 1+d • z)-
          fderiv ℝ (fderiv ℝ (U 0)) (c 0+d • z)).comp (d • ContinuousLinearMap.id ℝ Plane)):=by
      rw [(hJets 1 z hz).2.2.fderiv,(hJets 0 z hz).2.2.fderiv]
      ext v
      simp only [smul_apply,ContinuousLinearMap.comp_apply,sub_apply,smul_sub]
    rw [he]
    exact scaled_second_norm hτ.le hd.le _ (hUDiff z hz)
  have hJBound (h:Fin 2):‖J h‖≤32*(τ*Scales.h L^Scales.beta q):=by
    simpa only [mul_assoc] using (hCenteredAt.2.2.1 h 0 h0).2
  have hJDiff:‖J 1-J 0‖≤B:=by
    have hh:=(hCenteredAt.2.2.2.1 0 h0).2
    change ‖fderiv ℝ (fun x=>F 0 x-F 1 x) 0‖≤B at hh
    rw [fderiv_fun_sub ((hJets 0 0 h0).1.differentiableAt (by norm_num))
      ((hJets 1 0 h0).1.differentiableAt (by norm_num)),norm_sub_rev] at hh
    exact hh
  refine ⟨hMom,?_,?_,(norm_nonneg _).trans (hA 0 0 h0),(norm_nonneg _).trans (hD 0 h0),
    (fun h=>⟨hCenteredAt.2.1 h,hJBound h⟩),hJDiff,?_⟩
  · intro h z hz
    exact ⟨(hJets h z hz).1,(hJets h z hz).2.1,
      ((((hJets h z hz).1.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt),hA h z hz⟩
  · intro z hz
    refine ⟨((hJets 1 z hz).1.sub (hJets 0 z hz).1),hD z hz,?_⟩
    rw [second_sub (hJets 0 z hz).1 (hJets 1 z hz).1]
    exact hD z hz
  · intro hn
    subst n
    refine ⟨by simp,by simp,by simp,?_⟩
    intro h
    funext z
    simp only [HierarchyNormalizedRemoteSplit.lower,Finset.range_zero,Finset.sum_empty,sub_self,smul_zero,Pi.zero_apply]

private theorem Loff_real_half (Y:Configuration):
    Loff Y=(1/2:ℝ) • (Y 0+Y 1-Y 2-Y 3):=by
  rw [Loff_apply,Complex.real_smul]
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

/-- The actual /2 functional commutes with every REAL linear plane map. -/
private theorem Loff_postcompose (J:Plane→L[ℝ]Plane)(Y:Configuration):
    Loff (fun i=>J (Y i))=J (Loff Y):=by
  simp only [Loff_real_half,map_smul,map_sub,map_add]


/-- PRIVATE pointwise Taylor comparison; final actual query discharges EVERY
hypothesis using the genuine normalized producer above. -/
private theorem offset_remainder_comparison
    (F:Fin 2→Plane→Plane)(M B A2 D2:ℝ)
    (hC2:∀h z,z∈Metric.closedBall (0:Plane) 2→ContDiffAt ℝ 2 (F h) z)
    (hZero:∀h,F h 0=0)
    (hAbs:∀z∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (fderiv ℝ (F 1)) z‖≤A2)
    (hDiff:∀z∈Metric.closedBall (0:Plane) 2,‖fderiv ℝ (fderiv ℝ (F 1-F 0)) z‖≤D2)
    (hJ:‖fderiv ℝ (F 1) 0‖≤M)(hJD:‖fderiv ℝ (F 1) 0-fderiv ℝ (F 0) 0‖≤B)
    (Y:Fin 2→Configuration)(hY:∀h i,Y h i∈Metric.closedBall (0:Plane) 2):
    let J:=fun h=>fderiv ℝ (F h) 0
    let Q:=fun h=>F h-(fun z=>J h z)
    let chi:=fun h=>Loff (Y h)
    (∀h,projected (Y h) (F h)=J h (chi h)+projected (Y h) (Q h)) ∧
    ‖projected (Y 1) (Q 1)-projected (Y 0) (Q 0)‖≤4*A2*‖Y 1-Y 0‖+8*D2 ∧
    ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
      M*‖chi 1-chi 0‖+B*‖chi 0‖+4*A2*‖Y 1-Y 0‖+8*D2:=by
  dsimp only
  let J:=fun h=>fderiv ℝ (F h) 0
  let Q:=fun h=>F h-(fun z=>J h z)
  let chi:=fun h=>Loff (Y h)
  let G:=F 1-F 0
  have hz:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hA0:0≤A2:=(norm_nonneg _).trans (hAbs 0 hz)
  have hD0:0≤D2:=(norm_nonneg _).trans (hDiff 0 hz)
  have hQjet (h:Fin 2)(z:Plane)(hzz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt (Q h) (fderiv ℝ (F h) z-J h) z:=
    ((hC2 h z hzz).differentiableAt (by norm_num)).hasFDerivAt.sub (J h).hasFDerivAt
  have hDQ (z:Plane)(hzz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ (F 1) z-J 1‖≤A2*‖z‖:=by
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>((hC2 1 w hw).fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num))
      hAbs hz hzz
    simpa only [J,sub_zero] using hh
  have hShape (i:Fin 4):‖Q 1 (Y 1 i)-Q 1 (Y 0 i)‖≤2*A2*‖Y 1-Y 0‖:=by
    have hh:=(convex_closedBall (0:Plane) 2).norm_image_sub_le_of_norm_fderiv_le
      (fun z hzz=>(hQjet 1 z hzz).differentiableAt)
      (fun z hzz=>by
        rw [(hQjet 1 z hzz).fderiv]
        have hn:‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hzz
        exact (hDQ z hzz).trans ((mul_le_mul_of_nonneg_left hn hA0).trans_eq (mul_comm _ _)))
      (hY 0 i) (hY 1 i)
    exact hh.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y 1-Y 0) i)
      (mul_nonneg (by norm_num) hA0))
  have hGC2 (z:Plane)(hzz:z∈Metric.closedBall (0:Plane) 2):ContDiffAt ℝ 2 G z:=
    (hC2 1 z hzz).sub (hC2 0 z hzz)
  have hGFirst:fderiv ℝ G 0=J 1-J 0:=
    fderiv_fun_sub ((hC2 1 0 hz).differentiableAt (by norm_num)) ((hC2 0 0 hz).differentiableAt (by norm_num))
  have hGZero:G 0=0:=by simp only [G,Pi.sub_apply,hZero,sub_self]
  have hField (i:Fin 4):‖Q 1 (Y 0 i)-Q 0 (Y 0 i)‖≤D2*‖Y 0 i‖^2:=by
    have hh:=NeutralClusterVelocityTaylor.convex_remainder_bound (convex_closedBall (0:Plane) 2)
      hGC2 hDiff hz (hY 0 i)
    rw [hGFirst,hGZero,sub_zero,sub_zero] at hh
    have he:Q 1 (Y 0 i)-Q 0 (Y 0 i)=G (Y 0 i)-(J 1-J 0) (Y 0 i):=by
      dsimp only [Q,G,Pi.sub_apply,sub_apply]
      exact sub_sub_sub_comm _ _ _ _
    rw [he]
    exact hh
  have hEach (i:Fin 4):‖Q 1 (Y 1 i)-Q 0 (Y 0 i)‖≤2*A2*‖Y 1-Y 0‖+4*D2:=by
    have hn:‖Y 0 i‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hY 0 i
    have hs:‖Y 0 i‖^2≤4:=by nlinarith only [mul_self_le_mul_self (norm_nonneg _) hn]
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hShape i) (hField i))).trans
      (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hs hD0).trans_eq (mul_comm _ _)))
  have hPi:‖fun i=>Q 1 (Y 1 i)-Q 0 (Y 0 i)‖≤2*A2*‖Y 1-Y 0‖+4*D2:=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hEach
  have hRem:‖projected (Y 1) (Q 1)-projected (Y 0) (Q 0)‖≤4*A2*‖Y 1-Y 0‖+8*D2:=by
    change ‖Loff (fun i=>Q 1 (Y 1 i))-Loff (fun i=>Q 0 (Y 0 i))‖≤_
    rw [←map_sub]
    exact ((Loff.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm_Loff_le_two (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hPi (by norm_num:(0:ℝ)≤2)))).trans_eq (by ring)
  have hSplit (h:Fin 2):projected (Y h) (F h)=J h (chi h)+projected (Y h) (Q h):=by
    have hf:F h=(fun z=>J h z)+Q h:=by
      funext z
      dsimp only [Q,Pi.add_apply,Pi.sub_apply]
      rw [←add_sub_assoc,add_sub_cancel_left]
    rw [hf,projected_add]
    exact congrArg (fun x=>x+projected (Y h) (Q h)) (Loff_postcompose (J h) (Y h))
  have hAff:‖J 1 (chi 1)-J 0 (chi 0)‖≤M*‖chi 1-chi 0‖+B*‖chi 0‖:=by
    have he:J 1 (chi 1)-J 0 (chi 0)=J 1 (chi 1-chi 0)+(J 1-J 0) (chi 0):=by
      rw [map_sub,sub_apply,sub_add_sub_cancel]
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add ((J 1).le_opNorm _) ((J 1-J 0).le_opNorm _))).trans
      (add_le_add (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hJD (norm_nonneg _)))
  refine ⟨hSplit,hRem,?_⟩
  rw [hSplit 1,hSplit 0,add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hAff hRem)).trans_eq (by ring)

/-- OUTPUT only: actual reconstructed fine configuration, affine identity,
and proportional offset remainder, with the fine shape error kept literal. -/
def NormalizedLowerOffsetData (q L κ Λ:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>fderiv ℝ (F h) 0
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let rem:=fun h=>F h-(fun z=>J h z)
  (∀h,m h=d⁻¹ • c h) ∧ (∀h,Y h=inverseConfiguration (p h)) ∧
  (∀h,Loff (Y h)=chi h) ∧ Q=(∑i:Fin 4,‖Y 0 i-Y 1 i‖) ∧ ‖Y 1-Y 0‖≤Q ∧
  (∀h,projected (Y h) (F h)=J h (chi h)+projected (Y h) (rem h)) ∧
  ‖projected (Y 1) (rem 1)-projected (Y 0) (rem 0)‖≤4*A2*Q+8*D2 ∧
  ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
    32*(τ*Scales.h L^Scales.beta q)*‖chi 1-chi 0‖+B*‖chi 0‖+4*A2*Q+8*D2

/-- PRIVATE actual query: BOTH genuine first rows are used before mean scaling,
configuration reconstruction, or offset projection. No graph is introduced at n. -/
private theorem normalized_lower_offset_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t:=by
  classical
  have hSecond:=(normalized_lower_second_at μ Φ G hMean hCentered hActual t ht hClock).2.2.2
  refine ⟨hMean,hCentered,hActual,hSecond,?_⟩
  dsimp only [NormalizedLowerOffsetData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>fderiv ℝ (F h) 0
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let rem:=fun h=>F h-(fun z=>J h z)
  -- The physical and normalized weighted first integrals precede every mean.
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i:=hSecond.1 h i
  have hMeanScale (h:Fin 2):m h=d⁻¹ • c h:=by
    dsimp only [m,c,HierarchyAlignedPositions.center,SourceRigidResidual.mean]
    rw [(hMom h 0).2.2,(hMom h 1).2.2,(hMom h 2).2.2,(hMom h 3).2.2]
    simp only [Vortex.centroid,←smul_add,smul_div_assoc]
  have hY (h:Fin 2):Y h=inverseConfiguration (p h):=by
    have hRec:=OffsetErrors.configuration_reconstruction (y h)
    rw [hAxes h] at hRec
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hRec
    funext i
    change d⁻¹ • (b h n i-c h)=inverseConfiguration (p h) i
    rw [smul_sub,←(hMom h i).2.2,←hMeanScale h,←congrFun hRec i,add_sub_cancel_left]
  have hPoints (h:Fin 2)(i:Fin 4):Y h i∈Metric.closedBall (0:Plane) 2:=by
    have hA:|(p h).1.1-1|≤1/16:=abs_le.mpr
      ⟨by linarith [(hBox h).1.1],by linarith [(hBox h).1.2]⟩
    have hU:|(p h).1.2.1|≤1/16:=abs_le.mpr
      ⟨by linarith [(hBox h).2.1.1],(hBox h).2.1.2⟩
    have hV:|(p h).1.2.2|≤1/16:=abs_le.mpr
      ⟨by linarith [(hBox h).2.2.1],(hBox h).2.2.2⟩
    rw [hY h]
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV (hOff h)).2.1 i
  have hChi (h:Fin 2):Loff (Y h)=chi h:=by
    rw [hY h]
    change (CenteredChart.axesCLM (pointsCLM (inverseTuple (p h)))).2=(p h).2.2
    rw [CenteredChart.axes_points]
    rfl
  have hPhysicalMean (h:Fin 2):HierarchyNthSourceGradientClock.mean (fun i=>μ h n i t)=c h:=by
    simp only [HierarchyNthSourceGradientClock.mean,c,HierarchyAlignedPositions.center,
      SourceRigidResidual.mean,Vortex.centroid,Fin.sum_univ_four,
      Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat,b]
    exact inv_mul_eq_div _ _
  have hQ:Q=∑i:Fin 4,‖Y 0 i-Y 1 i‖:=by
    simp only [Q,HierarchyNthSourceGradientClock.shapeDifference,hPhysicalMean]
    change (∑i:Fin 4,‖(b 0 n i-c 0)-(b 1 n i-c 1)‖)/d=∑i:Fin 4,‖Y 0 i-Y 1 i‖
    simp only [Y,HierarchyAlignedPositions.normalizedPosition,←smul_sub,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Scales.d_pos q L n).le),←Finset.mul_sum]
    exact (inv_mul_eq_div _ _).symm
  have hYfine:‖Y 1-Y 0‖≤Q:=by
    rw [norm_sub_rev,hQ]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _=>norm_nonneg (Y 0 i-Y 1 i)))).mpr
    intro i
    exact Finset.single_le_sum (fun i _=>norm_nonneg (Y 0 i-Y 1 i)) (Finset.mem_univ i)
  have hC2 (h:Fin 2)(z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):ContDiffAt ℝ 2 (F h) z:=
    (hSecond.2.1 h z hz).1
  have hZero (h:Fin 2):F h 0=0:=(hSecond.2.2.2.2.2.1 h).1
  have hAbs (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):‖fderiv ℝ (fderiv ℝ (F 1)) z‖≤A2:=
    (hSecond.2.1 1 z hz).2.2.2
  have hDiff (z:Plane)(hz:z∈Metric.closedBall (0:Plane) 2):‖fderiv ℝ (fderiv ℝ (F 1-F 0)) z‖≤D2:=
    (hSecond.2.2.1 z hz).2.2
  have hJ:‖J 1‖≤32*(τ*Scales.h L^Scales.beta q):=(hSecond.2.2.2.2.2.1 1).2
  have hJD:‖J 1-J 0‖≤B:=hSecond.2.2.2.2.2.2.1
  have hCompare:=offset_remainder_comparison F (32*(τ*Scales.h L^Scales.beta q)) B A2 D2
    hC2 hZero hAbs hDiff hJ hJD Y hPoints
  change (∀h,projected (Y h) (F h)=J h (Loff (Y h))+projected (Y h) (rem h)) ∧
    ‖projected (Y 1) (rem 1)-projected (Y 0) (rem 0)‖≤4*A2*‖Y 1-Y 0‖+8*D2 ∧
    ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
      32*(τ*Scales.h L^Scales.beta q)*‖Loff (Y 1)-Loff (Y 0)‖+
        B*‖Loff (Y 0)‖+4*A2*‖Y 1-Y 0‖+8*D2 at hCompare
  have hA0:0≤A2:=hSecond.2.2.2.1
  have hPay:4*A2*‖Y 1-Y 0‖≤4*A2*Q:=
    mul_le_mul_of_nonneg_left hYfine (mul_nonneg (by norm_num) hA0)
  refine ⟨hMeanScale,hY,hChi,hQ,hYfine,?_,?_,?_⟩
  · intro h
    change projected (Y h) (F h)=J h (chi h)+projected (Y h) (rem h)
    rw [←hChi h]
    exact hCompare.1 h
  · exact hCompare.2.1.trans (add_le_add hPay le_rfl)
  · rw [hChi 1,hChi 0] at hCompare
    exact hCompare.2.2.trans (add_le_add (add_le_add le_rfl hPay) le_rfl)

end EulerLean.Patch.SelectedFineLowerOffsetAffineHelper

namespace EulerLean.Patch.SelectedFineLowerOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerCenteredFieldC1 SourceOffsetProjection
open scoped ENNReal Topology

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

private theorem fine_hessian_mass {q L:ℝ}(hq:3≤q)(hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L)(n:ℕ):
    let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
    (∑j:Fin n,Scales.Gamma q L j/(ell j)^3)≤16*Scales.h L^Scales.beta q/Scales.R L n:=by
  classical
  dsimp only
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  have hR (j:ℕ):0<Scales.R L j:=Scales.R_pos L j
  have hell (j:Fin n):0<ell j:=div_pos ((hR n).trans_le (le_max_left _ _)) (by norm_num)
  have hRn (j:Fin n):Scales.R L n/2≤ell j:=div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
  have hRj (j:Fin n):Scales.R L j/2≤ell j:=div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  have hMass2:(∑j:Fin n,Scales.Gamma q L j/(ell j)^2)≤8*Scales.h L^Scales.beta q:=by
    calc
      _≤∑j:Fin n,4*(Scales.Gamma q L j/(Scales.R L j)^2):=by
        apply Finset.sum_le_sum
        intro j _
        calc
          _≤Scales.Gamma q L j/(Scales.R L j/2)^2:=
            div_le_div_of_nonneg_left (Scales.Gamma_pos q L j).le
              (pow_pos (div_pos (hR j) (by norm_num)) 2)
              (pow_le_pow_left₀ (div_nonneg (hR j).le (by norm_num)) (hRj j) 2)
          _=4*(Scales.Gamma q L j/(Scales.R L j)^2):=by field_simp;ring
      _=4*∑j:Fin n,Scales.Gamma q L j/(Scales.R L j)^2:=(Finset.mul_sum _ _ _).symm
      _≤4*(2*Scales.h L^Scales.beta q):=mul_le_mul_of_nonneg_left (gaussian_mass hq hL hScale n) (by norm_num)
      _=8*Scales.h L^Scales.beta q:=by ring
  calc
    _≤∑j:Fin n,(2/Scales.R L n)*(Scales.Gamma q L j/(ell j)^2):=by
      apply Finset.sum_le_sum
      intro j _
      calc
        _=(Scales.Gamma q L j/(ell j)^2)/(ell j):=by field_simp;ring
        _≤(Scales.Gamma q L j/(ell j)^2)/(Scales.R L n/2):=
          div_le_div_of_nonneg_left (div_nonneg (Scales.Gamma_pos q L j).le (sq_nonneg _))
            (div_pos (hR n) (by norm_num)) (hRn j)
        _=(2/Scales.R L n)*(Scales.Gamma q L j/(ell j)^2):=by field_simp
    _=(2/Scales.R L n)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^2):=(Finset.mul_sum _ _ _).symm
    _≤(2/Scales.R L n)*(8*Scales.h L^Scales.beta q):=
      mul_le_mul_of_nonneg_left hMass2 (div_nonneg (by norm_num) (hR n).le)
    _=16*Scales.h L^Scales.beta q/Scales.R L n:=by ring

/-- PRIVATE scalar reduction of the literal SAME-offset Hessians. -/
private theorem literal_hessian_sums_payment {q L Cy E:ℝ}(hq:3≤q)(hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L)(hCy:0≤Cy)(hE:0≤E)(n:ℕ)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (Cc:ℕ→ℝ)(Dy D:Fin n→Fin 4→ℝ)
    (hCc:∀j:Fin n,Cc j≤E)(hSelf:Cc n=0)
    (hDy:∀j l,Dy j l≤Cy*E)(hD:∀j l,0≤D j l ∧ D j l≤E):
    let τ:=Scales.tau q L n
    let d:=Scales.d q L n
    let A:=τ*Scales.h L^Scales.beta q
    let p:=Scales.positionRatio q L n
    let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
    let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
      (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
        (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
    τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)≤128*A*p ∧
    τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)≤(46080+1536*Cy)*A*p*E:=by
  classical
  dsimp only
  let τ:=Scales.tau q L n
  let d:=Scales.d q L n
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  have hτ:0≤τ:=(Scales.tau_pos q L n).le
  have hd:0≤d:=(Scales.d_pos q L n).le
  have hR (j:ℕ):0<Scales.R L j:=Scales.R_pos L j
  have hell (j:Fin n):0<ell j:=div_pos ((hR n).trans_le (le_max_left _ _)) (by norm_num)
  have hRj (j:Fin n):Scales.R L j≤2*ell j:=by
    dsimp only [ell]
    linarith only [le_max_right (Scales.R L n) (Scales.R L j)]
  have hdEll (j:Fin n):Scales.d q L j≤ell j/4:=by
    have hh:=(div_le_iff₀ (hR j)).mp (Scales.positionRatio_le_one_eighth hq hL j)
    linarith only [hh,hRj j]
  have haEll (j:Fin n):Scales.a q L j≤ell j/4:=
    (show Scales.a q L j≤Scales.d q L j from by
      simpa only [Scales.a,mul_one] using mul_le_mul_of_nonneg_left (hη j) (Scales.d_pos q L j).le).trans (hdEll j)
  have hCoeff (j:Fin n):8448*(Scales.a q L j)^2/(ell j)^5≤528/(ell j)^3:=by
    have hs:(Scales.a q L j)^2≤(ell j/4)^2:=pow_le_pow_left₀ (Scales.a_pos q L j).le (haEll j) 2
    have hh:=mul_le_mul_of_nonneg_right hs (show 0≤8448/(ell j)^5 from
      div_nonneg (by norm_num) (pow_pos (hell j) 5).le)
    calc
      _=(Scales.a q L j)^2*(8448/(ell j)^5):=by ring
      _≤(ell j/4)^2*(8448/(ell j)^5):=hh
      _=528/(ell j)^3:=by field_simp;ring
  have hW (j:Fin n)(l:Fin 4):
      Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l≤ell j*(2+Cy/4)*E:=by
    rw [hSelf,mul_zero,zero_add]
    have h1:=mul_le_mul_of_nonneg_left (hCc j) (hR j).le
    have h2:=mul_le_mul_of_nonneg_left (hDy j l) (Scales.d_pos q L j).le
    have h3:=mul_le_mul_of_nonneg_right (hRj j) hE
    have h4:=mul_le_mul_of_nonneg_right (hdEll j) (mul_nonneg hCy hE)
    exact (add_le_add (h1.trans h3) (h2.trans h4)).trans_eq (by ring)
  have hRow (j:Fin n)(l:Fin 4):Hd j l≤(Scales.Gamma q L j/(ell j)^3)*(720+24*Cy)*E:=by
    have hw:=mul_le_mul_of_nonneg_left (hW j l) (show 0≤96/(ell j)^4 by positivity)
    have hv:=mul_le_mul (hCoeff j) (hD j l).2 (hD j l).1 (div_nonneg (by norm_num) (pow_pos (hell j) 3).le)
    exact (mul_le_mul_of_nonneg_left (add_le_add hw hv) (Scales.Gamma_pos q L j).le).trans_eq
      (by field_simp;ring)
  have hSum:(∑j:Fin n,∑l:Fin 4,Hd j l)≤
      (4*(720+24*Cy)*E)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3):=by
    calc
      _≤∑j:Fin n,∑_l:Fin 4,(Scales.Gamma q L j/(ell j)^3)*(720+24*Cy)*E:=
        Finset.sum_le_sum (fun j _=>Finset.sum_le_sum (fun l _=>hRow j l))
      _=(4*(720+24*Cy)*E)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
  have hMass:=fine_hessian_mass hq hL hScale n
  refine ⟨?_,?_⟩
  · calc
      _=8*τ*d*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3):=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum,Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _=>by ring)
      _≤8*τ*d*(16*Scales.h L^Scales.beta q/Scales.R L n):=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _=128*(Scales.tau q L n*Scales.h L^Scales.beta q)*Scales.positionRatio q L n:=by
        dsimp only [τ,d,Scales.positionRatio];ring
  · calc
      _≤τ*d*((4*(720+24*Cy)*E)*(∑j:Fin n,Scales.Gamma q L j/(ell j)^3)):=
        mul_le_mul_of_nonneg_left hSum (mul_nonneg hτ hd)
      _≤τ*d*((4*(720+24*Cy)*E)*(16*Scales.h L^Scales.beta q/Scales.R L n)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMass (by positivity)) (mul_nonneg hτ hd)
      _=(46080+1536*Cy)*(Scales.tau q L n*Scales.h L^Scales.beta q)*Scales.positionRatio q L n*E:=by
        dsimp only [τ,d,Scales.positionRatio];ring

/-- OUTPUT only: the literal Hessian sums are paid by the actual coordinate
maximum, while the actual fine offset and shape differences remain unabsorbed. -/
def NormalizedLowerPaidData (q L κ Λ Cy:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let A:=τ*Scales.h L^Scales.beta q
  let pn:=Scales.positionRatio q L n
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  A2≤128*A*pn ∧ D2≤(46080+1536*Cy)*A*pn*E ∧ B≤135168*A*(5+4*Cy)*E ∧
  ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
    32*A*‖chi 1-chi 0‖+135168*A*(5+4*Cy)*E*‖chi 0‖+
      512*A*pn*Q+(368640+12288*Cy)*A*pn*E

/-- PRIVATE actual payment: all old packets, raw sums, true jets, and the
weighted quiet-offset term are retained before the scalar caps are appended. -/
private theorem normalized_lower_paid_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    NormalizedLowerPaidData q L κ Λ Cy μ n Φ G t:=by
  classical
  have hOld:=normalized_lower_offset_at μ Φ G hMean hCentered hActual t ht hClock hBox hOff hAxes
  refine ⟨hMean,hCentered,hActual,hOld.2.2.2.1,hOld.2.2.2.2,?_⟩
  dsimp only [NormalizedLowerPaidData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let Cc:=fun j=>‖HierarchyAlignedPositions.alignedCenterDifference L b n j‖
  let Dy:=fun j i=>‖HierarchyAlignedPositions.normalizedPosition q L b 0 j i-
    HierarchyAlignedPositions.normalizedPosition q L b 1 j i‖
  let D:=fun (j:Fin n) l=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-
       G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let ell:=fun j:Fin n=>max (Scales.R L n) (Scales.R L j)/2
  let Hd:=fun (j:Fin n) l=>Scales.Gamma q L j*((96/(ell j)^4)*
    (Scales.R L n*Cc n+Scales.R L j*Cc j+Scales.d q L j*Dy j l)+
      (8448*(Scales.a q L j)^2/(ell j)^5)*D j l)
  let A2:=τ*d*(∑j:Fin n,∑_l:Fin 4,2*Scales.Gamma q L j/(ell j)^3)
  let D2:=τ*d*(∑j:Fin n,∑l:Fin 4,Hd j l)
  let B:=τ*(∑j:Fin n,(Scales.Gamma q L j/(Scales.R L j)^2)*
    (512*Cc j+128*Scales.positionRatio q L j*(∑l:Fin 4,Dy j l)+
      67584*(Scales.a q L j/Scales.R L j)^2*(∑l:Fin 4,D j l)))
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let p:=fun h=>actualParameters q L (μ h) n (Φ (Fin.last n) h) t
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let chi:=fun h=>(p h).2.2
  let A:=τ*Scales.h L^Scales.beta q
  let pn:=Scales.positionRatio q L n
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hRow:=(hActual t ht hClock).1
  have hE:0≤E:=hRow.2.2.2.2.2.2.2.2.1
  have hCc (j:Fin n):Cc j≤E:=(hRow.2.2.2.2.2.1 j).1
  have hSelf:Cc n=0:=by dsimp only [Cc];rw [HierarchyAlignedPositions.aligned_self,norm_zero]
  have hDy (j:Fin n)(l:Fin 4):Dy j l≤Cy*E:=
    (hRow.2.2.1 j l).trans (mul_le_mul_of_nonneg_left (hRow.2.2.2.2.2.1 j).2 hCy)
  have hD (j:Fin n)(l:Fin 4):0≤D j l ∧ D j l≤E:=hRow.2.2.2.2.1 j l
  have hCaps:=literal_hessian_sums_payment hq hL hScale hCy hE n hη Cc
    (fun j l=>Dy j l) D hCc hSelf hDy hD
  have hA:A2≤128*A*pn:=hCaps.1
  have hDiff:D2≤(46080+1536*Cy)*A*pn*E:=hCaps.2
  have hB:B≤135168*A*(5+4*Cy)*E:=by
    have hBWeighted:=(hCentered t ht hClock).2.2.2.2.2.2.2.1
    have hGraph:=hRow.2.2.2.2.2.2.1
    have hWeighted:=hRow.2.2.2.2.2.2.2.1
    have hh:=mul_le_mul_of_nonneg_left (hWeighted.trans hGraph)
      (show 0≤135168*τ*Scales.h L^Scales.beta q from mul_nonneg
        (mul_nonneg (by norm_num) (Scales.tau_pos q L n).le)
        (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
    change _≤135168*τ*Scales.h L^Scales.beta q*((5+4*Cy)*E) at hh
    exact hBWeighted.trans (hh.trans_eq (by dsimp only [A];ring))
  have hOffset:=hOld.2.2.2.2
  have hQ0:0≤Q:=by
    change 0≤HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    rw [hOffset.2.2.2.1]
    exact Finset.sum_nonneg (fun i _=>norm_nonneg _)
  have hFull:‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤
      32*A*‖chi 1-chi 0‖+B*‖chi 0‖+4*A2*Q+8*D2:=hOffset.2.2.2.2.2.2.2
  have hBTerm:B*‖chi 0‖≤135168*A*(5+4*Cy)*E*‖chi 0‖:=
    mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hATerm:4*A2*Q≤512*A*pn*Q:=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num:(0:ℝ)≤4)) hQ0).trans_eq (by ring)
  have hDTerm:8*D2≤(368640+12288*Cy)*A*pn*E:=
    (mul_le_mul_of_nonneg_left hDiff (by norm_num:(0:ℝ)≤8)).trans_eq (by ring)
  exact ⟨hA,hDiff,hB,hFull.trans (add_le_add
    (add_le_add (add_le_add le_rfl hBTerm) hATerm) hDTerm)⟩


end EulerLean.Patch.SelectedFineLowerOffsetAffineHelper

namespace EulerLean.Patch.SelectedFineLowerOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerCenteredFieldC1 SourceOffsetProjection
open scoped ENNReal Topology

open ClusterCorrectedTransport SourceNormalizationJetsC1

/-- OUTPUT only: the actual unshifted native lower term in the fine xi jet. -/
private def NativeLowerPaidData (q L κ Λ Cy:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) u (m h)
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let A:=τ*Scales.h L^Scales.beta q
  let pn:=Scales.positionRatio q L n
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  (∀h,m h=d⁻¹ • c h) ∧
  (∀h,Yn h=HierarchyAlignedPositions.normalizedPosition q L b h n) ∧
  (∀h,F h=H h) ∧
  ‖projected (Yn 1) (H 1)-projected (Yn 0) (H 0)‖≤
    32*A*‖chi 1-chi 0‖+135168*A*(5+4*Cy)*E*‖chi 0‖+
      512*A*pn*Q+(368640+12288*Cy)*A*pn*E

private theorem native_lower_paid_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t)):
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    NormalizedLowerPaidData q L κ Λ Cy μ n Φ G t ∧
    NativeLowerPaidData q L κ Λ Cy μ n Φ G t:=by
  have hOld:=normalized_lower_paid_at hq hL hScale hCy μ Φ G hMean hCentered hActual hη t ht hClock hBox hOff hAxes
  refine ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2.1,hOld.2.2.2.2.2,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h=>HierarchyAlignedPositions.center b h n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let Y:=fun h=>HierarchyAlignedPositions.normalizedPosition q L b h n
  let U:=fun h=>HierarchyNormalizedRemoteSplit.lower q L n strength (μ h) t
  let F:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) u (m h)
  have hSecond:=hOld.2.2.2.1
  have hOffset:=hOld.2.2.2.2.1
  have hMom:=hSecond.1
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  have hCenters (h:Fin 2)(i:Fin 4):y h i=center (density d 1 (μ h n i t)):=by
    change center (density d 1 (μ h n i (time 0 τ u)))=_
    rw [hTime]
  have hNativeMean (h:Fin 2):m h=d⁻¹ • c h:=by
    dsimp only [m]
    rw [hCenters h 0,hCenters h 1,hCenters h 2,hCenters h 3]
    exact hOffset.1 h
  have hY (h:Fin 2):Yn h=Y h:=by
    funext i
    dsimp only [Yn]
    rw [hCenters h i,hNativeMean h]
    change center (density d 1 (μ h n i t))-d⁻¹ • c h=d⁻¹ • (b h n i-c h)
    rw [(hMom h i).2.2,smul_sub]
  have hFrozen (h:Fin 2):F h=H h:=by
    funext z
    dsimp only [F,H,HierarchyNormalizedRemoteSplit.centered,U]
    rw [hTime,hNativeMean h,smul_smul,mul_inv_cancel₀ (Scales.d_pos q L n).ne',one_smul]
  refine ⟨hNativeMean,hY,hFrozen,?_⟩
  have hBound:=hOld.2.2.2.2.2.2.2.2
  change ‖projected (Y 1) (F 1)-projected (Y 0) (F 0)‖≤_ at hBound
  rw [←hY 1,←hY 0,hFrozen 1,hFrozen 0] at hBound
  exact hBound

end EulerLean.Patch.SelectedFineLowerOffsetAffineHelper

namespace EulerLean.Patch.SelectedFineLowerOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier ConfigurationField
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerCenteredFieldC1 SourceOffsetProjection
open scoped ENNReal Topology

open ClusterCorrectedTransport SourceNormalizationJetsC1

private theorem lower_scalar_xi_payment {A Cy E p B age Q:ℝ} {chi0 chi1 xi Dl:Plane}
    (hp:0<p)(hA:0≤A)(hCy:0≤Cy)(hE:0≤E)
    (hDelta:chi1-chi0=p • xi)(hQuiet:‖chi0‖≤p*B*age)
    (hLower:‖Dl‖≤32*A*‖chi1-chi0‖+135168*A*(5+4*Cy)*E*‖chi0‖+
      512*A*p*Q+(368640+12288*Cy)*A*p*E):
    ‖p⁻¹ • Dl‖≤32*A*‖xi‖+135168*A*(5+4*Cy)*E*B*age+
      512*A*Q+(368640+12288*Cy)*A*E:=by
  have hNorm:‖chi1-chi0‖=p*‖xi‖:=by rw [hDelta,norm_smul,Real.norm_of_nonneg hp.le]
  have hc:0≤135168*A*(5+4*Cy)*E:=by positivity
  have hInside:‖Dl‖≤32*A*(p*‖xi‖)+135168*A*(5+4*Cy)*E*(p*B*age)+
      512*A*p*Q+(368640+12288*Cy)*A*p*E:=by
    rw [hNorm] at hLower
    exact hLower.trans (add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQuiet hc)) le_rfl) le_rfl)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left hInside (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

private def NativeLowerXiData (q L κ Λ Cy Cevt:ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(n:ℕ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)(t:ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let B:=Cevt*p^2
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2
  let xi:=p⁻¹ • (chi 1-chi 0)
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.lower q L n strength (μ h)) u (m h)
  let Dl:=projected (Yn 1) (H 1)-projected (Yn 0) (H 0)
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let A:=τ*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  chi 1-chi 0=p • xi ∧ ‖chi 0‖≤p*B*u ∧ 0≤u ∧ 0≤B ∧
  B≤Cevt*A ∧ p^2*B*u≤1 ∧
  ‖p⁻¹ • Dl‖≤32*A*‖xi‖+135168*A*(5+4*Cy)*E*B*u+
    512*A*Q+(368640+12288*Cy)*A*E

private theorem native_lower_xi_paid_at
    {q L T κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt:ℝ}{n:ℕ}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)(hCy:0≤Cy)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hMean:MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered:CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual:ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hη:∀j:Fin n,Scales.eta q L j≤1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(hClock:∀j:Fin n,t/Scales.tau q L j≤τStar)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0
      (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n))):
   MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    NormalizedLowerPaidData q L κ Λ Cy μ n Φ G t ∧
    NativeLowerPaidData q L κ Λ Cy μ n Φ G t ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    NativeLowerXiData q L κ Λ Cy Cevt μ n Φ G t:=by
  have hOld:=native_lower_paid_at hq hL hScale hCy μ Φ G hMean hCentered hActual hη t ht hClock hBox hOff hAxes
  refine ⟨hOld.1,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2.1,hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2,hScaled,?_⟩
  let τ:=Scales.tau q L n
  let p:=Scales.positionRatio q L n
  let B:=Cevt*p^2
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2
  let xi:=p⁻¹ • (chi 1-chi 0)
  let A:=τ*Scales.h L^Scales.beta q
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ (t/τ)=t:=by rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hs:t/τ∈Icc (-(0/τ)) (T/τ):=by
    simpa only [zero_div,neg_zero] using
      (show t/τ∈Icc (0:ℝ) (T/τ) from
        ⟨div_nonneg ht.1 hτ.le,(div_le_div_iff_of_pos_right hτ).2 ht.2⟩)
  have hAt:=hScaled (t/τ) hs
  have hTimeRaw:time 0 (Scales.tau q L n) (t/τ)=t:=hTime
  simp only [hTimeRaw,zero_div,zero_add] at hAt
  have hDelta:chi 1-chi 0=p • xi:=hAt.1
  have hQuiet:‖chi 0‖≤p*B*(t/τ):=hAt.2.1
  have hE:0≤E:=(hActual t ht hClock).1.2.2.2.2.2.2.2.2.1
  refine ⟨hDelta,hQuiet,hAt.2.2.1,hAt.2.2.2.1,hAt.2.2.2.2.1,hAt.2.2.2.2.2.1,?_⟩
  exact lower_scalar_xi_payment (Scales.positionRatio_pos q L n)
    (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hCy hE hDelta hQuiet
    hOld.2.2.2.2.2.2.2.2.2

end EulerLean.Patch.SelectedFineLowerOffsetAffineHelper

/-! FINE_LOWER_SELECTED_EXTENSION_START -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex FullChartSmooth ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedCoarseSlopeC1
open HierarchyMatchedLowerAlignedCenterC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchyQuietSelectedLowerGraphMaximumC1 HierarchyQuietSelectedPrefixLowerFieldC1
open HierarchyQuietSelectedCommonLowerJetsC1
open QuietHierarchyEulerParameterFamily ClusterCorrectedTransport
open scoped ENNReal Topology

open HierarchyMatchedLowerMeanBallDerivativesC1 HierarchyMatchedLowerCenteredFieldC1
open SelectedFineLowerOffsetAffineHelper
private def FineLowerXiData (q L T κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt:ℝ)(n:ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Icc (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
   MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    NormalizedLowerSecondData q L κ Λ μ n G t ∧
    NormalizedLowerOffsetData q L κ Λ μ n Φ G t ∧
    NormalizedLowerPaidData q L κ Λ Cy μ n Φ G t ∧
    NativeLowerPaidData q L κ Λ Cy μ n Φ G t ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    NativeLowerXiData q L κ Λ Cy Cevt μ n Φ G t

private def SelectedAlignedFineLowerCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        (∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))) ∧
        FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G

private theorem strengthen_fine_lower
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq:3≤q)(hL:Real.log 8≤L)(hScale:Real.log 2≤3*Scales.alpha q*L)
    (hCy:0≤Cy)(hEta:∀j:ℕ,Scales.eta q L j≤1)
    (hOld:SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedAlignedFineLowerCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hRaw:=hG.1.1.1
  have hMean:MeanBallDerivativeData q L T (1/4) Λ τStar strength μ n G:=hRaw.2.2.2.2.2.2.2.2.2.2.1
  have hCentered:CenteredLowerFieldData q L T (1/4) Λ τStar Cproj strength μ n G:=hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNew:FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G:=by
    intro t ht hClock
    have hParam (h:Fin 2):=hΦ.2.2.1 t ht h (Fin.last n)
    exact native_lower_xi_paid_at hq hL hScale hCy μ Φ G hMean hCentered hG.2.1
      (fun j=>hEta j) t ht hClock (fun h=>(hParam h).2.1)
      (fun h=>(hParam h).2.2.1) (fun h=>(hParam h).2.2.2)
      ((hΦ.1 (Fin.last n)).2.2.1)
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! FINE_LOWER_SELECTED_FACTORY_START -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1
private theorem exists_aligned_fine_lower_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  apply (exists_aligned_fine_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hCoarse:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPaid:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAligned:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFine:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hηOne:ηGraph≤1:=by
    have hh:ηGraph<((1/2:ℝ)/4)/16:=h9.1.2
    linarith only [hh]
  have hEta (j:ℕ):Scales.eta q L j≤1:=
    ((hLData.2.2.2.2.2.2.2.2.1) j).le.trans hηOne
  have hNew:=strengthen_fine_lower hq hNumeric.1 hNumeric.2.1 (zero_le_one.trans h3.1) hEta hFine
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hCoarse,hPaid,hAligned,hFine,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! PRIVATE actual fine upper-offset: original transported fields and OWN
current neutral tails precede a constant-free affine Taylor core. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineUpperOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open ConfigurationField SourceOffsetProjection KernelGradient KernelSecondOperator
open HierarchyQuietSelectedLowerCoordinateC1
open scoped ENNReal Topology

local instance : NormedAddCommGroup (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ]Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane→L[ℝ](Plane→L[ℝ]Plane)) := ContinuousLinearMap.toNormedSpace

def TaylorCore (d τ R M1 M2:ℝ) (U:Plane→Plane) (c:Plane):Prop:=
  let H:=fun z:Plane=>(τ/d) • (U (c+d • z)-U c)
  let K:=fun z:Plane=>τ • fderiv ℝ U c z
  let Q:=H-K
  H 0=0 ∧ Q 0=0 ∧ fderiv ℝ Q 0=0 ∧
  (∀z∈Metric.closedBall (0:Plane) 2,
    HasFDerivAt H (τ • fderiv ℝ U (c+d • z)) z ∧
    HasFDerivAt Q (τ • (fderiv ℝ U (c+d • z)-fderiv ℝ U c)) z ∧
    ‖fderiv ℝ H z‖≤M1 ∧
    ‖fderiv ℝ Q z‖≤(d/R)*M2*‖z‖ ∧
    ‖Q z‖≤(d/R)*M2*‖z‖^2)

/-- OUTPUT only: literal current signed-tail integrability and genuine
finite physical jets on the whole observing mean ball. -/
def UpperRawSpatialData (q L:ℝ)(n N:ℕ)(μ:ℕ→Fin 4→ℝ→Plane→ℝ)(t:ℝ)(cn:Plane):Prop:=
    let ell:=Scales.R L n/2
    let b:=fun j i=>center (μ j i t)
    let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫y:Plane,ω j y • y
    let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let ωtail:=fun y:Plane=>∑j∈J,ω j y
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  ∀x∈Metric.closedBall cn (2*Scales.d q L n),
    ((∀j∈J,Integrable (ω j) volume ∧
      Integrable (fun y:Plane=>ω j y • y) volume ∧
      Integrable (fun y:Plane=>ω j y • kernel (x-y)) volume ∧
      Integrable (fun y:Plane=>ω j y • gradient (x-y)) volume ∧
      Integrable (fun y:Plane=>ω j y • secondOperator (x-y)) volume ∧
      (∫y:Plane,ω j y)=0 ∧ I j=∑i:Fin 4,(Scales.Gamma q L j*strength i) • b j i) ∧
    Integrable ωtail volume ∧
    (∀ᵐy∂(volume:Measure Plane),ωtail y≠0→ell≤‖x-y‖) ∧
    canonicalVelocity ωtail=U ∧
    Integrable (fun y:Plane=>ωtail y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ωtail y • gradient (x-y)) volume ∧
    Integrable (fun y:Plane=>ωtail y • secondOperator (x-y)) volume ∧
    (∫y:Plane,ωtail y • gradient (x-y))=∑j∈J,∫y:Plane,ω j y • gradient (x-y) ∧
    (∫y:Plane,ωtail y • secondOperator (x-y))=∑j∈J,∫y:Plane,ω j y • secondOperator (x-y) ∧
    HasFDerivAt U (∑j∈J,∫y:Plane,ω j y • gradient (x-y)) x ∧
    HasFDerivAt (fderiv ℝ U) (∑j∈J,∫y:Plane,ω j y • secondOperator (x-y)) x ∧
    ‖fderiv ℝ U x‖≤∑j∈J,(2*‖I j‖/ell^3+6*Scales.Gamma q L j*B j/ell^4) ∧
    ‖fderiv ℝ (fderiv ℝ U) x‖≤∑j∈J,(6*‖I j‖/ell^4+24*Scales.Gamma q L j*B j/ell^5))

/-- OUTPUT only: the complete actual original-history Taylor core,
raw signed tails, moments, macro means and true physical jets. -/
def UpperTaylorData (q L δ:ℝ)(n N:ℕ)(μ:ℕ→Fin 4→ℝ→Plane→ℝ)(t:ℝ)(Z:Plane):Prop:=
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let R:=Scales.R L n
    let b:=fun j i=>center (μ j i t)
    let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
    let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
    let m:=Vortex.centroid (center (ν 0)) (center (ν 1)) (center (ν 2)) (center (ν 3))
    let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
    let I:=fun j=>∫y:Plane,ω j y • y
    let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
      ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
      ∑i:Fin 4,variance (μ j i t)
    let J:=Finset.Ico (n+1) (N+1)
    let M1:=16*(τ/R^3)*(∑j∈J,‖I j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
    let M2:=96*(τ/R^3)*(∑j∈J,‖I j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
    let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    UpperRawSpatialData q L n N μ t (c n) ∧
    (∀i,Integrable (fun y:Plane=>μ n i t y • y) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧ center (ν i)=d⁻¹ • b n i ∧
      b n i∈Metric.closedBall (Z+(R:Plane)) (δ*R)) ∧
    c n∈Metric.closedBall (Z+(R:Plane)) (δ*R) ∧ m=d⁻¹ • c n ∧
    (∀x∈Metric.closedBall (c n) (2*d),
      ContDiffAt ℝ 2 U x ∧ HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖≤M1 ∧ (τ*R)*‖fderiv ℝ (fderiv ℝ U) x‖≤M2) ∧
    0≤M1 ∧ 0≤M2 ∧ TaylorCore d τ R M1 M2 U (c n) ∧
    (∀(tin s:ℝ),SourceNormalizationJetsC1.time tin τ s=t→
      HierarchyNormalizedRemoteSplit.centered tin τ d
        (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m=
        fun z:Plane=>(τ/d) • (U (c n+d • z)-U (c n)))

private theorem upper_taylor_core_at {T q L δ:ℝ}
    (hL:Real.log 8≤L)(hδ:0≤δ)(hδmax:δ≤1/64)
    {n N:ℕ}(hnN:n≤N)
    {Ω:ℝ→Plane→ℝ}{X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀j≤N,∀i,Flow.ExactTransportOn T (μ j i) (μ₀ j i) X)
    (h1:∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop:∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)
    (hmass:∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)
    (t:ℝ)(ht:t∈Icc (0:ℝ) T)(Z:Plane)
    (hcarrier:∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j i t y=0)
    (hSize:2*Scales.d q L n≤δ*Scales.R L n):
    UpperTaylorData q L δ n N μ t Z:=by
  dsimp only [UpperTaylorData]
  classical
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let b:=fun j i=>center (μ j i t)
  let c:=fun j=>Vortex.centroid (b j 0) (b j 1) (b j 2) (b j 3)
  let ν:=fun i=>CanonicalSpatialRescaling.density d 1 (μ n i t)
  let m:=Vortex.centroid (center (ν 0)) (center (ν 1)) (center (ν 2)) (center (ν 3))
  let ω:=fun j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (fun i=>μ j i t)
  let I:=fun j=>∫y:Plane,ω j y • y
  let B:=fun j=>‖GeneralPairs.d₁ (b j)‖*(‖GeneralPairs.m₁ (b j)-c j‖+‖GeneralPairs.d₁ (b j)‖)+
    ‖GeneralPairs.d₂ (b j)‖*(‖GeneralPairs.m₂ (b j)-c j‖+‖GeneralPairs.d₂ (b j)‖)+
    ∑i:Fin 4,variance (μ j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=16*(τ/R^3)*(∑j∈J,‖I j‖)+96*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
  let M2:=96*(τ/R^3)*(∑j∈J,‖I j‖)+768*(τ/R^4)*(∑j∈J,Scales.Gamma q L j*B j)
  let U:=HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hR:0<R:=Scales.R_pos L n
  have hNow1 (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (h1 j hj i) t ht).1
  have hNowTop (j:ℕ) (hj:j≤N) (i:Fin 4):MemLp (μ j i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr j hj i) (hTop j hj i) t ht).1
  have hProb (j:ℕ) (hj:j≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr j hj i t ht) (memLp_one_iff_integrable.mp (h1 j hj i)) (hpos j hj i)
  have hMom (i:Fin 4):Integrable (fun y:Plane=>μ n i t y • y) volume ∧
      Integrable (fun y:Plane=>ν i y • y) volume ∧ center (ν i)=d⁻¹ • b n i ∧
      b n i∈Metric.closedBall (Z+(R:Plane)) (δ*R):=by
    have hp:=hProb n hnN i
    have hc:=SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 n hnN i)
      (hNowTop n hnN i) hp.2.1 (hp.2.2.trans (hmass n hnN i))
      (mul_nonneg hδ hR.le) (hcarrier n hnN i)
    have hs:=SpatialDensityMoments.first_moment hd hc.1
    exact ⟨hc.1,hs.1,hs.2,hc.2.2⟩
  have hc:c n∈Metric.closedBall (Z+(R:Plane)) (δ*R):=
    NeutralClusterVelocityTaylor.mean_mem_closedBall (b n) (fun i=>(hMom i).2.2.2)
  have hm:m=d⁻¹ • c n:=by
    dsimp only [m,c]
    rw [(hMom 0).2.2.1,(hMom 1).2.2.1,(hMom 2).2.2.1,(hMom 3).2.2.1]
    simp only [Vortex.centroid,Complex.real_smul,Complex.ofReal_inv]
    ring
  have hBall (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):
      x∈Metric.closedBall (Z+(R:Plane)) (2*δ*R):=by
    have hh:=norm_sub_le_norm_sub_add_norm_sub x (c n) (Z+(R:Plane))
    have hx':‖x-c n‖≤2*d:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have hc':‖c n-(Z+(R:Plane))‖≤δ*R:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hc
    rw [Metric.mem_closedBall,dist_eq_norm]
    nlinarith only [hh,hx',hc',hSize]
  have hAt (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):=
    HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ hδmax (n:=n) le_rfl
      hflow μ μ₀ htr h1 hTop hpos hmass t ht Z x hcarrier (hBall x hx)
  have hSmooth (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):ContDiffAt ℝ 2 U x:=by
    have hSingle (j:ℕ) (hj:j∈J) (i:Fin 4):ContDiffAt ℝ 2 (canonicalVelocity (μ j i t)) x:=by
      have hjN:j≤N:=Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      have hnj:n≠j:=Nat.ne_of_lt ((Finset.mem_Ico.mp hj).1)
      have hp:=hProb j hjN i
      have hg:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax hnj Z x
        (hBall x hx) (hcarrier j hjN i)
      have hs:=SeparatedCanonicalAllDerivatives.all_orders hp.1 hp.2.1
        (hp.2.2.trans (hmass j hjN i))
        (half_pos (lt_of_lt_of_le hR (le_max_left R (Scales.R L j)))) hg 0
      exact hs.2.2.1.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
    exact ContDiffAt.sum (fun j hj=>ContDiffAt.sum (fun i (_:i∈Finset.univ)=>
      (hSingle j hj i).const_smul (Scales.Gamma q L j*strength i)))
  have hZero:(0:Plane)∈Metric.closedBall (0:Plane) 2:=by simp
  have hcBall:c n∈Metric.closedBall (c n) (2*d):=Metric.mem_closedBall_self (by positivity)
  have hM1:0≤M1:=(mul_nonneg hτ.le (norm_nonneg _)).trans (hAt (c n) hcBall).2.2.2.2.1
  have hM2:0≤M2:=(mul_nonneg (mul_pos hτ hR).le (norm_nonneg _)).trans (hAt (c n) hcBall).2.2.2.2.2
  have hPhysical (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):
      ContDiffAt ℝ 2 U x ∧ HasFDerivAt U (fderiv ℝ U x) x ∧
      HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
      τ*‖fderiv ℝ U x‖≤M1 ∧ (τ*R)*‖fderiv ℝ (fderiv ℝ U) x‖≤M2:=by
    have hs:=hSmooth x hx
    exact ⟨hs,(hs.differentiableAt (by norm_num)).hasFDerivAt,
      ((hs.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt,
      (hAt x hx).2.2.2.2.1,(hAt x hx).2.2.2.2.2⟩
  let H:=fun z:Plane=>(τ/d) • (U (c n+d • z)-U (c n))
  let K:=fun z:Plane=>τ • fderiv ℝ U (c n) z
  let Q:=H-K
  have hPoint (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      c n+d • z∈Metric.closedBall (c n) (2*d):=by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le]
    have hz':‖z‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
    nlinarith only [hz',hd]
  have hHJ (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt H (τ • fderiv ℝ U (c n+d • z)) z:=by
    have hAffine:HasFDerivAt (fun z:Plane=>c n+d • z) (d • ContinuousLinearMap.id ℝ Plane) z:=
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.const_smul d).const_add _
    have hh:=(((hPhysical _ (hPoint z hz)).2.1.comp z hAffine).sub_const (U (c n))).const_smul (τ/d)
    convert! hh using 1
    ext v
    simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_smul,div_mul_cancel₀ _ hd.ne']
  have hKJ (z:Plane):HasFDerivAt K (τ • fderiv ℝ U (c n)) z:=
    (fderiv ℝ U (c n)).hasFDerivAt.const_smul τ
  have hQJ (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt Q (τ • (fderiv ℝ U (c n+d • z)-fderiv ℝ U (c n))) z:=by
    simpa only [smul_sub] using (hHJ z hz).sub (hKJ z)
  have hHess (x:Plane) (hx:x∈Metric.closedBall (c n) (2*d)):
      ‖fderiv ℝ (fderiv ℝ U) x‖≤M2/(τ*R):=
    (le_div_iff₀ (mul_pos hτ hR)).mpr (by simpa only [mul_comm] using (hPhysical x hx).2.2.2.2)
  have hDU (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      ‖fderiv ℝ U (c n+d • z)-fderiv ℝ U (c n)‖≤(M2/(τ*R))*(d*‖z‖):=by
    have hh:=(convex_closedBall (c n) (2*d)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx=>(hPhysical x hx).2.2.1.differentiableAt) hHess hcBall (hPoint z hz)
    simpa only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le] using hh
  have hRows (z:Plane) (hz:z∈Metric.closedBall (0:Plane) 2):
      HasFDerivAt H (τ • fderiv ℝ U (c n+d • z)) z ∧
      HasFDerivAt Q (τ • (fderiv ℝ U (c n+d • z)-fderiv ℝ U (c n))) z ∧
      ‖fderiv ℝ H z‖≤M1 ∧ ‖fderiv ℝ Q z‖≤(d/R)*M2*‖z‖ ∧
      ‖Q z‖≤(d/R)*M2*‖z‖^2:=by
    refine ⟨hHJ z hz,hQJ z hz,?_,?_,?_⟩
    · rw [(hHJ z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (hPhysical _ (hPoint z hz)).2.2.2.1
    · rw [(hQJ z hz).fderiv,norm_smul,Real.norm_of_nonneg hτ.le]
      exact (mul_le_mul_of_nonneg_left (hDU z hz) hτ.le).trans_eq (by field_simp)
    · have hh:=NeutralClusterVelocityTaylor.convex_remainder_bound
        (convex_closedBall (c n) (2*d)) hSmooth hHess hcBall (hPoint z hz)
      have he:Q z=(τ/d) • (U (c n+d • z)-U (c n)-fderiv ℝ U (c n) (d • z)):=by
        dsimp only [Q,H,K,Pi.sub_apply]
        simp only [map_smul,smul_sub,smul_smul,div_mul_cancel₀ _ hd.ne']
      rw [he,norm_smul,Real.norm_of_nonneg (div_pos hτ hd).le]
      have hh':‖U (c n+d • z)-U (c n)-fderiv ℝ U (c n) (d • z)‖≤
          (M2/(τ*R))*(d*‖z‖)^2:=by
        simpa only [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hd.le] using hh
      exact (mul_le_mul_of_nonneg_left hh' (div_pos hτ hd).le).trans_eq
        (by field_simp)
  have hTaylor:TaylorCore d τ R M1 M2 U (c n):=by
    dsimp only [TaylorCore]
    refine ⟨?_,?_,?_,hRows⟩
    · simp only [smul_zero,add_zero,sub_self]
    · simp only [Pi.sub_apply,smul_zero,add_zero,sub_self,map_zero]
    · rw [(hQJ 0 hZero).fderiv]
      simp only [smul_zero,add_zero,sub_self]
  refine ⟨(fun x hx=>(hAt x hx).1),hMom,hc,hm,hPhysical,hM1,hM2,hTaylor,?_⟩
  intro tin s hs
  change SourceNormalizationJetsC1.time tin τ s=t at hs
  funext z
  change HierarchyNormalizedRemoteSplit.centered tin τ d
    (HierarchyNormalizedRemoteSplit.upper q L N n strength μ) s m z=H z
  simp only [HierarchyNormalizedRemoteSplit.centered,H,hs,hm,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  rfl


private theorem Loff_real_half (Y:Configuration):
    Loff Y=(1/2:ℝ) • (Y 0+Y 1-Y 2-Y 3):=by
  rw [Loff_apply,Complex.real_smul]
  norm_num only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

/-- The actual /2 functional commutes with every REAL linear plane map. -/
private theorem Loff_postcompose (J:Plane→L[ℝ]Plane)(Y:Configuration):
    Loff (fun i=>J (Y i))=J (Loff Y):=by
  simp only [Loff_real_half,map_smul,map_sub,map_add]

private theorem upper_offset_comparison {d τ R:ℝ} (hd:0<d)(_hτ:0<τ)(hR:0<R)
    (M1 M2:Fin 2→ℝ)(U:Fin 2→Plane→Plane)(c:Fin 2→Plane)
    (hTaylor:∀h,TaylorCore d τ R (M1 h) (M2 h) (U h) (c h))
    (Y:Fin 2→Configuration)(hY:∀h i,Y h i∈Metric.closedBall (0:Plane) 2):
    let p:=d/R
    let H:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
    let J:=fun h=>τ • fderiv ℝ (U h) (c h)
    let K:=fun (h:Fin 2) (z:Plane)=>J h z
    let Q:=fun h=>H h-K h
    let chi:=fun h=>Loff (Y h)
    (∀h,TaylorCore d τ R (M1 h) (M2 h) (U h) (c h)) ∧
    (∀h,‖J h‖≤M1 h ∧ 0≤M1 h ∧ 0≤M2 h ∧
      projected (Y h) (K h)=J h (chi h) ∧
      ‖projected (Y h) (Q h)‖≤8*p*M2 h) ∧
    ‖projected (Y 1) (H 1)-projected (Y 0) (H 0)‖≤
      M1 1*‖chi 1-chi 0‖+(M1 0+M1 1)*‖chi 0‖+8*p*(M2 0+M2 1):=by
  dsimp only
  let p:=d/R
  let H:=fun (h:Fin 2) (z:Plane)=>(τ/d) • (U h (c h+d • z)-U h (c h))
  let J:=fun h=>τ • fderiv ℝ (U h) (c h)
  let K:=fun (h:Fin 2) (z:Plane)=>J h z
  let Q:=fun h=>H h-K h
  let chi:=fun h=>Loff (Y h)
  have hp:0<p:=div_pos hd hR
  have hRows (h:Fin 2):= (hTaylor h).2.2.2
  have hJ (h:Fin 2):‖J h‖≤M1 h:=by
    have h0:=hRows h 0 (by simp: (0:Plane)∈Metric.closedBall (0:Plane) 2)
    have hFD:HasFDerivAt (H h) (J h) 0:=by simpa only [smul_zero,add_zero] using h0.1
    rw [←hFD.fderiv]
    exact h0.2.2.1
  have hM1 (h:Fin 2):0≤M1 h:=(norm_nonneg _).trans (hJ h)
  have hPM2 (h:Fin 2):0≤p*M2 h:=by
    have h1: (1:Plane)∈Metric.closedBall (0:Plane) 2:=by norm_num [Metric.mem_closedBall,dist_zero_right]
    have hRaw:‖Q h (1:Plane)‖≤p*M2 h*‖(1:Plane)‖^2:=(hRows h 1 h1).2.2.2.2
    have hh:‖Q h 1‖≤p*M2 h:=by simpa only [norm_one,one_pow,mul_one] using hRaw
    exact (norm_nonneg _).trans hh
  have hM2 (h:Fin 2):0≤M2 h:=(mul_nonneg_iff_of_pos_left hp).mp (hPM2 h)
  have hProjK (h:Fin 2):projected (Y h) (K h)=J h (chi h):=Loff_postcompose (J h) (Y h)
  have hProjQ (h:Fin 2):‖projected (Y h) (Q h)‖≤8*p*M2 h:=by
    have hEach (i:Fin 4):‖Q h (Y h i)‖≤4*(p*M2 h):=by
      have hn:‖Y h i‖≤2:=by simpa only [Metric.mem_closedBall,dist_zero_right] using hY h i
      have hs:‖Y h i‖^2≤4:=by nlinarith only [mul_self_le_mul_self (norm_nonneg _) hn]
      exact ((hRows h (Y h i) (hY h i)).2.2.2.2.trans
        (mul_le_mul_of_nonneg_left hs (hPM2 h))).trans_eq (by ring)
    have hPi:‖fun i=>Q h (Y h i)‖≤4*(p*M2 h):=
      (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (hPM2 h))).mpr hEach
    exact ((Loff.le_opNorm _).trans ((mul_le_mul_of_nonneg_right norm_Loff_le_two (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hPi (by norm_num:(0:ℝ)≤2)))).trans_eq (by ring)
  have hSplit (h:Fin 2):projected (Y h) (H h)=J h (chi h)+projected (Y h) (Q h):=by
    have hfun:H h=K h+Q h:=by
      funext z
      dsimp only [Q,Pi.add_apply,Pi.sub_apply]
      rw [←add_sub_assoc,add_sub_cancel_left]
    rw [hfun,projected_add,hProjK]
  have hAff:‖J 1 (chi 1)-J 0 (chi 0)‖≤M1 1*‖chi 1-chi 0‖+(M1 0+M1 1)*‖chi 0‖:=by
    have he:J 1 (chi 1)-J 0 (chi 0)=J 1 (chi 1-chi 0)+(J 1-J 0) (chi 0):=by
      rw [map_sub,sub_apply,sub_add_sub_cancel]
    have hDiff:‖J 1-J 0‖≤M1 0+M1 1:=
      ((norm_sub_le _ _).trans (add_le_add (hJ 1) (hJ 0))).trans_eq (add_comm _ _)
    rw [he]
    exact ((norm_add_le _ _).trans (add_le_add ((J 1).le_opNorm _) ((J 1-J 0).le_opNorm _))).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hJ 1) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _)))
  refine ⟨hTaylor,(fun h=>⟨hJ h,hM1 h,hM2 h,hProjK h,hProjQ h⟩),?_⟩
  rw [hSplit 1,hSplit 0,add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add hAff
    ((norm_sub_le _ _).trans (add_le_add (hProjQ 1) (hProjQ 0))))).trans_eq (by ring)


/-- OUTPUT only: actual configurations and the fine upper-offset estimate;
all OWN cutoff/current impulse and neutral cost sums stay literal. -/
def FineUpperOffsetData (q L δ:ℝ)(n:ℕ)(N:Fin 2→ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(t:ℝ)(Z:Fin 2→Plane)(Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ h) t
  let Y:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J h,‖I h j‖)+96*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J h,‖I h j‖)+768*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let H:=fun (h:Fin 2)(z:Plane)=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let chi:=fun h=>(p h).2.2
  (∀h,UpperTaylorData q L δ n (N h) (μ h) t (Z h)) ∧
  (∀h,Y h=(fun i=>d⁻¹ • (b h n i-c h n))) ∧
  (∀h,Y h=inverseConfiguration (p h)) ∧ (∀h,Loff (Y h)=chi h) ∧
  (∀h i,Y h i∈Metric.closedBall (0:Plane) 2) ∧
  (∀h,HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) (t/τ) (m h)=H h) ∧
  ‖projected (Y 1) (H 1)-projected (Y 0) (H 0)‖≤
    M1 1*‖chi 1-chi 0‖+(M1 0+M1 1)*‖chi 0‖+8*(d/R)*(M2 0+M2 1)

/-- PRIVATE original-history application at the actual fine observer n.
No old coarse k:Fin n provider, new constant, phase or graph is selected. -/
private theorem fine_upper_offset_at {q L δ:ℝ}(hL:Real.log 8≤L)
    (hδ:0≤δ)(hδmax:δ≤1/64)(n:ℕ)(N:Fin 2→ℕ)(hnN:∀h,n≤N h)
    (H:Fin 2→ℝ)(Ω:Fin 2→ℝ→Plane→ℝ)(X Y:Fin 2→ℝ→Plane→Plane)
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h j,j≤N h→∀i,Flow.ExactTransportOn (H h) (μ h j i) (μ₀ h j i) (X h))
    (h1:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) 1 volume)
    (hTop:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) ⊤ volume)
    (hpos:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ h j i x)
    (hmass:∀h j,j≤N h→∀i,(∫x:Plane,μ₀ h j i x)=1)
    (t:ℝ)(ht:∀h,t∈Icc (0:ℝ) (H h))(Z:Fin 2→Plane)
    (hcarrier:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ h j i t x=0)
    (hSize:2*Scales.d q L n≤δ*Scales.R L n)(Φ:Fin 2→ℝ→ℝ)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ h) t)):
    FineUpperOffsetData q L δ n N μ t Z Φ:=by
  classical
  have hCore (h:Fin 2):=upper_taylor_core_at hL hδ hδmax (hnN h) (hflow h) (μ h)
    (μ₀ h) (htr h) (h1 h) (hTop h) (hpos h) (hmass h) t (ht h) (Z h) (hcarrier h) hSize
  dsimp only [FineUpperOffsetData]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let y:=fun h i=>center (density d 1 (μ h n i t))
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let p:=fun h=>actualParameters q L (μ h) n (Φ h) t
  let Yc:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J h,‖I h j‖)+96*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J h,‖I h j‖)+768*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let Hf:=fun (h:Fin 2)(z:Plane)=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let chi:=fun h=>(p h).2.2
  -- BOTH actual first integrals precede mean/geometry/offset use.
  have hMom (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun x:Plane=>density d 1 (μ h n i t) x • x) volume ∧
      y h i=d⁻¹ • b h n i:=
    ⟨((hCore h).2.1 i).1,((hCore h).2.1 i).2.1,((hCore h).2.1 i).2.2.1⟩
  have hMean (h:Fin 2):m h=d⁻¹ • c h n:=(hCore h).2.2.2.1
  have hYPhysical (h:Fin 2):Yc h=(fun i=>d⁻¹ • (b h n i-c h n)):=by
    funext i
    rw [smul_sub,←(hMom h i).2.2,←hMean h]
  have hY (h:Fin 2):Yc h=inverseConfiguration (p h):=by
    have hr:=OffsetErrors.configuration_reconstruction (y h)
    rw [hAxes h] at hr
    change (fun i=>m h+inverseConfiguration (p h) i)=y h at hr
    funext i
    change y h i-m h=inverseConfiguration (p h) i
    rw [←congrFun hr i,add_sub_cancel_left]
  have hPoints (h:Fin 2)(i:Fin 4):Yc h i∈Metric.closedBall (0:Plane) 2:=by
    have hA:|(p h).1.1-1|≤1/16:=abs_le.mpr ⟨by linarith [(hBox h).1.1],by linarith [(hBox h).1.2]⟩
    have hU:|(p h).1.2.1|≤1/16:=abs_le.mpr ⟨by linarith [(hBox h).2.1.1],(hBox h).2.1.2⟩
    have hV:|(p h).1.2.2|≤1/16:=abs_le.mpr ⟨by linarith [(hBox h).2.2.1],(hBox h).2.2.2⟩
    rw [hY h]
    simpa only [Metric.mem_closedBall,dist_zero_right,inverseConfiguration] using
      (CenteredGeometry.source_box_geometry _ _ _ _ _ hA hU hV (hOff h)).2.1 i
  have hChi (h:Fin 2):Loff (Yc h)=chi h:=by
    rw [hY h]
    change (CenteredChart.axesCLM (pointsCLM (inverseTuple (p h)))).2=(p h).2.2
    rw [CenteredChart.axes_points]
    rfl
  have hTaylor (h:Fin 2):TaylorCore d τ R (M1 h) (M2 h) (U h) (c h n):=(hCore h).2.2.2.2.2.2.2.1
  have hCompare:=upper_offset_comparison (Scales.d_pos q L n) (Scales.tau_pos q L n)
    (Scales.R_pos L n) M1 M2 U (fun h=>c h n) hTaylor Yc hPoints
  have hNative (h:Fin 2):HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) (t/τ) (m h)=Hf h:=by
    apply (hCore h).2.2.2.2.2.2.2.2
    change 0+τ*(t/τ)=t
    field_simp [show τ≠0 from (Scales.tau_pos q L n).ne']
    simp only [zero_add]
  refine ⟨hCore,hYPhysical,hY,hChi,hPoints,hNative,?_⟩
  have hh:=hCompare.2.2
  change ‖projected (Yc 1) (Hf 1)-projected (Yc 0) (Hf 0)‖≤
    M1 1*‖Loff (Yc 1)-Loff (Yc 0)‖+(M1 0+M1 1)*‖Loff (Yc 0)‖+8*(d/R)*(M2 0+M2 1) at hh
  rw [hChi 1,hChi 0] at hh
  exact hh


end EulerLean.Patch.SelectedFineUpperOffsetAffineHelper

namespace EulerLean.Patch.SelectedFineUpperOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open ConfigurationField SourceOffsetProjection KernelGradient KernelSecondOperator
open HierarchyQuietSelectedLowerCoordinateC1 ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem upper_scalar_xi_payment {p M10 M11 M20 M21 B age:ℝ}{chi0 chi1 xi Du:Plane}
    (hp:0<p)(hM10:0≤M10)(hM11:0≤M11)
    (hDelta:chi1-chi0=p • xi)(hQuiet:‖chi0‖≤p*B*age)
    (hUpper:‖Du‖≤M11*‖chi1-chi0‖+(M10+M11)*‖chi0‖+8*p*(M20+M21)):
    ‖p⁻¹ • Du‖≤M11*‖xi‖+(M10+M11)*B*age+8*(M20+M21):=by
  have hNorm:‖chi1-chi0‖=p*‖xi‖:=by rw [hDelta,norm_smul,Real.norm_of_nonneg hp.le]
  have hInside:‖Du‖≤M11*(p*‖xi‖)+(M10+M11)*(p*B*age)+8*p*(M20+M21):=by
    rw [hNorm] at hUpper
    exact hUpper.trans (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hQuiet (add_nonneg hM10 hM11))) le_rfl)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (mul_le_mul_of_nonneg_left hInside (inv_nonneg.mpr hp.le)).trans_eq (by field_simp)

/-- OUTPUT only: the native upper term of the genuine fine-xi vector jet,
with the actual original-age scaling identities and OWN current tails. -/
private def FineUpperXiData (q L Cevt:ℝ)(n:ℕ)(N:Fin 2→ℕ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(t:ℝ)(Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let u:=t/τ
  let pn:=Scales.positionRatio q L n
  let Bn:=Cevt*pn^2
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let yc:=fun h i=>center (density d 1 (μ h n i t))
  let mc:=fun h=>Vortex.centroid (yc h 0) (yc h 1) (yc h 2) (yc h 3)
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J h,‖I h j‖)+96*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J h,‖I h j‖)+768*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) u (m h)
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
  let xi:=pn⁻¹ • (chi 1-chi 0)
  let Du:=projected (Yn 1) (H 1)-projected (Yn 0) (H 0)
  (∀h i,y h i=yc h i) ∧ (∀h,m h=mc h) ∧
  (∀h,Yn h=(fun i=>yc h i-mc h)) ∧
  chi 1-chi 0=pn • xi ∧ ‖chi 0‖≤pn*Bn*u ∧ 0≤u ∧ 0≤Bn ∧
  Bn≤Cevt*(τ*Scales.h L^Scales.beta q) ∧ pn^2*Bn*u≤1 ∧
  (∀h,0≤M1 h) ∧
  ‖pn⁻¹ • Du‖≤M1 1*‖xi‖+(M1 0+M1 1)*Bn*u+8*(M2 0+M2 1)

/-- PRIVATE packet consumer: both actual Taylor cores and signed tails were
already produced from original inputs; no field or tail bound is an oracle. -/
private theorem fine_upper_xi_from_actual {q L δ S Cscaled Cevt t:ℝ}{n:ℕ}{N:Fin 2→ℕ}
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(Z:Fin 2→Plane)(Φ:Fin 2→ℝ→ℝ)
    (hOld:FineUpperOffsetData q L δ n N μ t Z Φ)
    (hs:t/Scales.tau q L n∈Icc (0:ℝ) S)
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 S Cscaled Cevt n μ Φ):
    FineUpperOffsetData q L δ n N μ t Z Φ ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 S Cscaled Cevt n μ Φ ∧
    FineUpperXiData q L Cevt n N μ t Φ:=by
  refine ⟨hOld,hScaled,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let R:=Scales.R L n
  let u:=t/τ
  let pn:=Scales.positionRatio q L n
  let Bn:=Cevt*pn^2
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let yc:=fun h i=>center (density d 1 (μ h n i t))
  let mc:=fun h=>Vortex.centroid (yc h 0) (yc h 1) (yc h 2) (yc h 3)
  let Yc:=fun h i=>yc h i-mc h
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let y:=fun h i=>centers (ν h) i u
  let m:=fun h=>Vortex.centroid (y h 0) (y h 1) (y h 2) (y h 3)
  let Yn:=fun h i=>y h i-m h
  let ω:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let I:=fun h j=>∫x:Plane,ω h j x • x
  let B:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=fun h=>Finset.Ico (n+1) (N h+1)
  let M1:=fun h=>16*(τ/R^3)*(∑j∈J h,‖I h j‖)+96*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let M2:=fun h=>96*(τ/R^3)*(∑j∈J h,‖I h j‖)+768*(τ/R^4)*(∑j∈J h,Scales.Gamma q L j*B h j)
  let U:=fun h=>HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h) t
  let F:=fun (h:Fin 2)(z:Plane)=>(τ/d) • (U h (c h n+d • z)-U h (c h n))
  let H:=fun h=>HierarchyNormalizedRemoteSplit.centered 0 τ d
    (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) u (m h)
  let chi:=fun h=>(actualParameters q L (μ h) n (Φ h) t).2.2
  let xi:=pn⁻¹ • (chi 1-chi 0)
  let Du:=projected (Yn 1) (H 1)-projected (Yn 0) (H 0)
  -- ENTIRE actual original-input packet, including moments and true jets, is retained first.
  have hCores:=hOld.1
  have hMom (h:Fin 2):=(hCores h).2.1
  have hMean (h:Fin 2):mc h=d⁻¹ • c h n:=(hCores h).2.2.2.1
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  have hCenters (h:Fin 2)(i:Fin 4):y h i=yc h i:=by
    change center (density d 1 (μ h n i (time 0 τ u)))=_
    rw [hTime]
  have hMeanNative (h:Fin 2):m h=mc h:=by
    dsimp only [m,mc]
    rw [hCenters h 0,hCenters h 1,hCenters h 2,hCenters h 3]
  have hYn (h:Fin 2):Yn h=Yc h:=by
    funext i
    dsimp only [Yn,Yc]
    rw [hCenters h i,hMeanNative h]
  have hField (h:Fin 2):H h=F h:=by
    change HierarchyNormalizedRemoteSplit.centered 0 τ d
      (HierarchyNormalizedRemoteSplit.upper q L (N h) n strength (μ h)) u (m h)=F h
    rw [hMeanNative h]
    exact hOld.2.2.2.2.2.1 h
  have hUpper:‖Du‖≤M1 1*‖chi 1-chi 0‖+(M1 0+M1 1)*‖chi 0‖+8*pn*(M2 0+M2 1):=by
    dsimp only [Du]
    rw [hYn 1,hYn 0,hField 1,hField 0]
    exact hOld.2.2.2.2.2.2
  have hM1 (h:Fin 2):0≤M1 h:=by
    have hCore:TaylorCore d τ R (M1 h) (M2 h) (U h) (c h n):=(hCores h).2.2.2.2.2.2.2.1
    exact (norm_nonneg _).trans ((hCore.2.2.2 0 (by simp)).2.2.1)
  have hTimeRaw:time 0 (Scales.tau q L n) u=t:=hTime
  have hAt:=hScaled u (by simpa only [zero_div,neg_zero] using hs)
  simp only [hTimeRaw,zero_div,zero_add] at hAt
  have hDelta:chi 1-chi 0=pn • xi:=hAt.1
  have hQuiet:‖chi 0‖≤pn*Bn*u:=hAt.2.1
  refine ⟨hCenters,hMeanNative,hYn,hDelta,hQuiet,hAt.2.2.1,hAt.2.2.2.1,
    hAt.2.2.2.2.1,hAt.2.2.2.2.2.1,hM1,?_⟩
  exact upper_scalar_xi_payment (Scales.positionRatio_pos q L n) (hM1 0) (hM1 1) hDelta hQuiet hUpper

private theorem fine_upper_xi_at {q L δ S Cscaled Cevt:ℝ}(hL:Real.log 8≤L)
    (hδ:0≤δ)(hδmax:δ≤1/64)(n:ℕ)(N:Fin 2→ℕ)(hnN:∀h,n≤N h)
    (H:Fin 2→ℝ)(Ω:Fin 2→ℝ→Plane→ℝ)(X Y:Fin 2→ℝ→Plane→Plane)
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h j,j≤N h→∀i,Flow.ExactTransportOn (H h) (μ h j i) (μ₀ h j i) (X h))
    (h1:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) 1 volume)
    (hTop:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) ⊤ volume)
    (hpos:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ h j i x)
    (hmass:∀h j,j≤N h→∀i,(∫x:Plane,μ₀ h j i x)=1)
    (t:ℝ)(ht:∀h,t∈Icc (0:ℝ) (H h))(Z:Fin 2→Plane)
    (hcarrier:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ h j i t x=0)
    (hSize:2*Scales.d q L n≤δ*Scales.R L n)(Φ:Fin 2→ℝ→ℝ)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ h) t))
    (hs:t/Scales.tau q L n∈Icc (0:ℝ) S)
    (hScaled:HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 S Cscaled Cevt n μ Φ):
    FineUpperOffsetData q L δ n N μ t Z Φ ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 S Cscaled Cevt n μ Φ ∧
    FineUpperXiData q L Cevt n N μ t Φ :=by
  have hOld:=fine_upper_offset_at hL hδ hδmax n N hnN H Ω X Y hflow μ μ₀
    htr h1 hTop hpos hmass t ht Z hcarrier hSize Φ hBox hOff hAxes
  exact fine_upper_xi_from_actual μ Z Φ hOld hs hScaled

end EulerLean.Patch.SelectedFineUpperOffsetAffineHelper

/-! PRIVATE SAME selected-family fine upper-xi successor. Original transport,
macro carriers and numerical margin are discharged internally before queries.
No new constants, selected family, graph at n, phase or cofinal chooser. -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1

private def SelectedFineUpperXiData (q L δ T Cscaled Cevt:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin 2→ℝ→ℝ):Prop:=
  ∀t∈Icc (0:ℝ) T,
    SelectedFineUpperOffsetAffineHelper.FineUpperOffsetData q L δ n (fun _=>N) μ t
      (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t) Φ ∧
    HierarchyQuietSelectedScaledPhaseC1.ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ Φ ∧
    SelectedFineUpperOffsetAffineHelper.FineUpperXiData q L Cevt n (fun _=>N) μ t Φ

private def SelectedAlignedFineUpperCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        (∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))) ∧
        FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G ∧
        SelectedFineUpperXiData q L δ T Cscaled Cevt n N Ω μ (Φ (Fin.last n))

private theorem strengthen_fine_upper
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet ε ηQuiet:ℝ} (hδ:0<δ)(hδmax:δ≤1/64)
    (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  classical
  dsimp only [SelectedAlignedFineUpperCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hTransport (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ h k i=0:=by
    fin_cases h
    · exact ⟨hQP.1,hQP.2.2.2.2.2.1,fun k hk i=>⟨(hQP.2.2.2.2.2.2.1 k hk i).1,
        (hQP.2.2.2.2.2.2.1 k hk i).2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.1,(hQP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hQP.2.2.2.2.2.2.2 k hk i).2⟩
    · exact ⟨hTP.1,hTP.2.2.2.2.2.1,fun k hk i=>⟨(hTP.2.2.2.2.2.2.1 k hk i).1,
        (hTP.2.2.2.2.2.2.1 k hk i).2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.1,(hTP.2.2.2.2.2.2.1 k hk i).2.2.2.1⟩,
        fun k hk i=>(hTP.2.2.2.2.2.2.2 k hk i).2⟩
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:ℕ) (hj:j≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω h) t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ h j i t x=0:=by
    fin_cases h
    · let k:Fin (N+1):=⟨j,Nat.lt_succ_of_le hj⟩
      have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hQP.1 hQP.2.1 hQP.2.2.1 hQP.2.2.2.1
        (QuietHierarchyInitialCarrier.tag eQ p j) (QuietHierarchyInitialCarrier.initialTag q L B p j)
        (hQP.2.2.2.2.2.1 j)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hQP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hQData t (hTime t ht) k).2.2.1.le) i
    · have hReg:=CanonicalQuietStopMonitorsC1.properties zero_lt_one (Scales.d_pos q L j)
        hTP.1 hTP.2.1 hTP.2.2.1 hTP.2.2.2.1
        (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ j)
        (TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ j) (hTP.2.2.2.2.2.1 j)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.1)
        (fun i=>(hTP.2.2.2.2.2.2.1 j hj i).2.2.2.2.2) (Scales.R L j:Plane)
      exact ((hReg.2.2.2.2.2.1 t (hTime t ht) (δ*Scales.R L j)
        (mul_nonneg hδ.le (Scales.R_pos L j).le)).mp (hMacro t ht j hj)) i

  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hNew:SelectedFineUpperXiData q L δ T Cscaled Cevt n N Ω μ (Φ (Fin.last n)):=by
    intro t ht
    have hParam (h:Fin 2):=hΦ.2.2.1 t ht h (Fin.last n)
    have hSize:2*Scales.d q L n≤δ*Scales.R L n:=by
      have hm:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 n
      have ha:0≤Scales.a q L n:=(Scales.a_pos q L n).le
      have hr:0≤δ*Scales.R L n:=mul_nonneg hδ.le (Scales.R_pos L n).le
      linarith only [hm,ha,hr]
    have hs:t/Scales.tau q L n∈Icc (0:ℝ) (T/Scales.tau q L n):=
      ⟨div_nonneg ht.1 (Scales.tau_pos q L n).le,
        div_le_div_of_nonneg_right ht.2 (Scales.tau_pos q L n).le⟩
    exact SelectedFineUpperOffsetAffineHelper.fine_upper_xi_at hNumeric.1 hδ.le hδmax
      n (fun _=>N) (fun _=>hn.le) (fun _=>1) Ω X Y
      (fun h=>(hTransport h).1) μ μ0
      (fun h j _ i=>(hTransport h).2.1 j i)
      (fun h j hj i=>((hTransport h).2.2.1 j hj i).1)
      (fun h j hj i=>((hTransport h).2.2.1 j hj i).2.1)
      (fun h j hj i=>((hTransport h).2.2.1 j hj i).2.2.1)
      (fun h j hj i=>((hTransport h).2.2.1 j hj i).2.2.2)
      t (fun _=>hTime t ht) (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t)
      (fun h j hj i=>hCarrier h t ht j hj i) hSize (Φ (Fin.last n))
      (fun h=>(hParam h).2.1) (fun h=>(hParam h).2.2.1)
      (fun h=>(hParam h).2.2.2) hs ((hΦ.1 (Fin.last n)).2.2.1)
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hNew⟩

private theorem exists_aligned_fine_upper_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT:=by
  apply (exists_aligned_fine_lower_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hOld:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_fine_upper hδ hδmax degrees hNumeric hQuiet hFam.1.2.1 hOld
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hOld,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1


/-! PRIVATE actual fine-index whole point error, at ORIGINAL physical-zero age.
Current raw transport and geometry derive moments/Hessian/error internally.
No graph at the fine index, selected factory, supplied error cap, or variance
allowance is used. Arbitrary observed age is paid by original physical t. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedFineAbsolutePatchHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 Vortex ConfigurationField CorrectedEnergyStatic
open scoped ENNReal Topology

private def RawPointData (q L t:ℝ) (n N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let v:=fun z=>canonicalVelocity (Ω z)
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d v
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let V:=fun z=>HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i z)
  (∀y,Vn u y=velocity 0 τ d V u y) ∧
  ∀i:Fin 4,
    Integrable (fun x:Plane=>μ n i t x • x) volume ∧
    Integrable (fun y:Plane=>ν i u y • y) volume ∧
    centers ν i u=d⁻¹ • centers (μ n) i t ∧
    Integrable (fun x:Plane=>μ n i t x • v t x) volume ∧
    Integrable (fun y:Plane=>ν i u y • un u y) volume ∧
    HasDerivAt (centroid (μ n i)) (centroidRate (μ n i) v t) t ∧
    HasDerivAt (centroid (ν i)) (centroidRate (ν i) un u) u ∧
    centroidRate (ν i) un u=(τ/d) • centroidRate (μ n i) v t ∧
    deriv (centroid (ν i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i=
    (τ/d) • (deriv (centroid (μ n i)) t-V t (centers (μ n) i t)-
      ∑l∈Finset.univ.erase i,(Scales.Gamma q L n*strength l) •
        kernel (centers (μ n) i t-centers (μ n) l t))

private def FineAbsolutePatchData (q L r t:ℝ) (n N:ℕ) (Ω:ℝ→Plane→ℝ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun z=>canonicalVelocity (Ω z))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let V:=HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t)
  let b:=fun i=>center (μ n i t)
  let W:=fun i=>HierarchyVelocitySplitting.nonself q L N n i strength (fun k l=>μ k l t)
  let rp:=fun i=>(∫x:Plane,μ n i t x • W i x)-
    (V (b i)+∑l∈Finset.univ.erase i,(Scales.Gamma q L n*strength l) • kernel (b i-b l))
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn u
  let A:=∑i:Fin 4,variance (ν i u)
  RawPointData q L t n N Ω μ ∧
  (∀i:Fin 4,
    Integrable (fun x:Plane=>μ n i t x*‖x-b i‖^2) volume ∧
    Integrable (fun y:Plane=>ν i u y*‖y-center (ν i u)‖^2) volume ∧
    variance (ν i u)=(d⁻¹)^2*variance (μ n i t) ∧
    0≤variance (μ n i t) ∧ 0≤variance (ν i u) ∧
    Integrable (fun x:Plane=>μ n i t x • W i x) volume ∧
    e i=(τ/d) • rp i) ∧
  eLpNorm (fun y=>MaterialStreamHessian.spatialHessian (Function.uncurry Vn) (u,y)) ⊤
    ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) u))<⊤ ∧
  MemLp (fun y=>MaterialStreamHessian.spatialHessian (Function.uncurry Vn) (u,y)) ⊤
    ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*r) (centers ν) u)) ∧
  0≤Hn ∧ Hn≤256*(Scales.h L)^3 ∧ 0≤A ∧
  (∀i:Fin 4,‖e i‖≤8192*A+Hn*variance (ν i u)) ∧
  ‖e‖≤(8192+Hn)*A ∧ ‖SourceOffsetProjection.Loff e‖≤2*((8192+Hn)*A)

private theorem fine_absolute_patch_at {H q L δ r t:ℝ} (hH:0<H)
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<r) (hrmax:r≤1/16) {n N:ℕ} (hn:n≤N)
    (hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun z=>canonicalVelocity (Ω z)) X Y)
    (hΩtr:Flow.ExactTransportOn H Ω Ω0 X) (hΩ1:MemLp Ω0 1 volume) (hΩTop:MemLp Ω0 ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn H (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hpos:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 k i x)
    (hmass:∀k≤N,∀i,(∫x:Plane,μ0 k i x)=1)
    (hc:∀i,HasCompactSupport (μ0 n i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ n i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (ht:t∈Ioo (0:ℝ) H) (Z:Plane)
    (hMacro:∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t x=0)
    (hCore:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ n) i t) (Scales.d q L n*(r/2))→μ n i t x=0)
    (hBox:CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density
      (Scales.d q L n) 1 (μ n i t)))∈SourceQuietChartClosure.sourceBox):
    FineAbsolutePatchData q L r t n N Ω μ:=by
  classical
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun z=>canonicalVelocity (Ω z))
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν un
  let Vp:=ClusterVarianceDynamics.exteriorField (fun i=>Scales.Gamma q L n*strength i) (μ n)
    (fun z=>canonicalVelocity (Ω z))
  let Wn:=velocity 0 τ d Vp
  let b:=fun i=>center (μ n i t)
  let W:=fun i=>HierarchyVelocitySplitting.nonself q L N n i strength (fun k l=>μ k l t)
  let rp:=fun i=>(∫x:Plane,μ n i t x • W i x)-
    (HierarchyExteriorFiniteGradient.field q L N n strength (fun k l=>μ k l t) (b i)+
      ∑l∈Finset.univ.erase i,(Scales.Gamma q L n*strength l) • kernel (b i-b l))
  let e:=fun i=>deriv (centroid (ν i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Vn u i
  let Hn:=SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Vn u
  let A:=∑i:Fin 4,variance (ν i u)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hTime:time 0 τ u=t:=by simp only [time,zero_add,u,mul_div_cancel₀ _ hτ.ne']
  have hTime':time 0 (Scales.tau q L n) u=t:=hTime
  have hTime0:time 0 (Scales.tau q L n) (t/Scales.tau q L n)=t:=hTime
  have hu:u∈Ioo (0:ℝ) (H/τ):=⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have htC:t∈Icc (0:ℝ) H:=Ioo_subset_Icc_self ht
  have hε (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hRaw:RawPointData q L t n N Ω μ:=by
    simpa only [RawPointData,hTime'] using
      HierarchyNormalizedPatchRemainderC1.identity_at (tin:=0) (s:=u) hH hn strength
        hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ (by simpa only [hTime'] using ht)
  have hNow1 (k:ℕ) (hk:k≤N) (i:Fin 4):MemLp (μ k i t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk i) (h1 k hk i) t htC).1
  have hNowTop (k:ℕ) (hk:k≤N) (i:Fin 4):MemLp (μ k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk i) (hTop k hk i) t htC).1
  have hp (k:ℕ) (hk:k≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr k hk i t htC) (memLp_one_iff_integrable.mp (h1 k hk i)) (hpos k hk i)
  have hCenters (i:Fin 4):centers (μ n) i t∈
      Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n):=
    (SourceProbabilityCentroidBall.centroid_mem_closedBall (hNow1 n hn i) (hNowTop n hn i)
      (hp n hn i).2.1 ((hp n hn i).2.2.trans (hmass n hn i))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hMacro n hn i)).2.2
  have hMom (i:Fin 4):=SourceProbabilityMoments.centered_moment hd (hNowTop n hn i)
    (hMacro n hn i) (hp n hn i).2.1 2
  have hCoreN (i:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centers ν i u) r→ν i u x=0:=by
    have hh:=((SourceCenteredCarrierScalingC1.properties (r:=r/2) hd
      (hNowTop n hn i) (hMacro n hn i)).2.2.2).mp (hCore i)
    have hOpen:∀ᵐx∂(volume:Measure Plane),
        x∉Metric.ball (center (CanonicalSpatialRescaling.density d 1 (μ n i t))) r→
          CanonicalSpatialRescaling.density d 1 (μ n i t) x=0:=by
      filter_upwards [hh] with x hx hout
      exact hx (fun hin=>hout (Metric.closedBall_subset_ball (half_lt_self hr) hin))
    simpa only [ClusterCorrectedTransport.centers,ν,SourceNormalizationExteriorC1.components,hTime,hTime'] using hOpen
  have hChart:∃p:FullChartSmooth.Parameters,p.1∈smallSaddleBox ∧ ‖p.2.2‖≤1/16 ∧
      CenteredChart.axesCLM (fun i=>center (ν i u))=FullChartSmooth.inverseTuple p:=by
    have hb:CenteredChart.axesCLM (fun i=>center (ν i u))∈SourceQuietChartClosure.sourceBox:=by
      simpa only [ν,SourceNormalizationExteriorC1.components,hTime,hTime'] using hBox
    exact hb
  obtain ⟨p,hpBox,hξ,hActual⟩:=hChart
  have hA:|p.1.1-1|≤1/16:=abs_le.mpr ⟨by linarith only [hpBox.1.1],by linarith only [hpBox.1.2]⟩
  have hU:|p.1.2.1|≤1/16:=abs_le.mpr ⟨by linarith only [hpBox.2.1.1],hpBox.2.1.2⟩
  have hV:|p.1.2.2|≤1/16:=abs_le.mpr ⟨by linarith only [hpBox.2.2.1],hpBox.2.2.2⟩
  have hRec:=OffsetErrors.configuration_reconstruction (fun i=>center (ν i u))
  rw [hActual] at hRec
  have hGap (i j:Fin 4) (hne:j≠i):(1/2:ℝ)≤‖centers ν i u-centers ν j u‖:=by
    have hi:=congrFun hRec i
    have hj:=congrFun hRec j
    change Vortex.centroid (center (ν 0 u)) (center (ν 1 u)) (center (ν 2 u)) (center (ν 3 u))+
      FullChartSmooth.inverseConfiguration p i=center (ν i u) at hi
    change Vortex.centroid (center (ν 0 u)) (center (ν 1 u)) (center (ν 2 u)) (center (ν 3 u))+
      FullChartSmooth.inverseConfiguration p j=center (ν j u) at hj
    rw [show centers ν i u-centers ν j u=FullChartSmooth.inverseConfiguration p i-
      FullChartSmooth.inverseConfiguration p j by change center (ν i u)-center (ν j u)=_;rw [←hi,←hj];exact add_sub_add_left_eq_sub _ _ _]
    exact (CenteredGeometry.source_box_geometry p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2 hA hU hV hξ).2.2 i j hne.symm
  have hHess:=HierarchyNormalizedSourceHessianAt.bound_at hq hL hδ hδmax hr hn hMargin strength hε
    hflow hΩtr μ μ0 htr hInit h1 hTop hpos hmass 0 u (by simpa only [hTime'] using htC) Z
    (by simpa only [hTime'] using hMacro) (by simpa only [hTime'] using hCenters)
  let U:=Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
  have hVp:Vp t=HierarchyExteriorFiniteGradient.field q L N n strength (fun k i=>μ k i t):=by
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hn strength hflow hΩtr
      μ μ0 htr hInit h1 hTop t htC x).2.2
  have hSlice:ContDiffOn ℝ (⊤:ℕ∞) (Vp t) U:=by
    rw [hVp]
    exact (HierarchyExteriorSpatialRegularity.spatially_smooth hL hδ.le hδmax strength
      (fun k i=>μ k i t) Z (fun k hk i=>memLp_one_iff_integrable.mp (hNow1 k hk i)) hMacro).1
  have hTube (i:Fin 4) (x:Plane) (hx:x∈Metric.closedBall (centers (μ n) i t) (d*(2*r))):x∈U:=by
    have htri:=dist_triangle x (centers (μ n) i t) (Z+(Scales.R L n:Plane))
    have hxc:=Metric.mem_closedBall.mp hx
    have hbc:=Metric.mem_closedBall.mp (hCenters i)
    change dist x (Z+(Scales.R L n:Plane))<2*δ*Scales.R L n
    nlinarith only [htri,hxc,hbc,hMargin,mul_pos hd hr]
  have hError:=SourceNormalizedCentroidErrorC1.bound_at (τ:=τ) (tin:=0) (U:=U) hH hd (Scales.Gamma_pos q L n) rfl
    (div_nonneg hH.le hτ.le) (by norm_num) (by rw [zero_add,mul_div_cancel₀ _ hτ.ne'])
    hflow hΩtr hΩ1 hΩTop strength hε (μ n) (μ0 n) (htr n hn) (h1 n hn) (hTop n hn)
    (hpos n hn) (hmass n hn) hc hμ u hu hr (by norm_num:0<(1/2:ℝ))
    (by norm_num at hrmax ⊢;exact hrmax) hCoreN hGap Metric.isOpen_ball
    (by simpa only [Vp,hTime,hTime'] using hSlice) (by simpa only [hTime,hTime'] using hTube)
  have hW:Wn u=Vn u:=funext fun x=>(hError.1 x).symm
  have hVar (i:Fin 4):0≤variance (ν i u):=by
    simpa only [ν,SourceNormalizationExteriorC1.components,hTime,hTime',variance,CorrectedEnergyStatic.center]
      using (hMom i).2.2.2.2.2.2.2
  have hEach (i:Fin 4):‖e i‖≤8192*A+Hn*variance (ν i u):=by
    have hh:=(hError.2.2 i).2.2
    change ‖deriv (centroid (ν i)) u-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers ν) Wn u i‖≤
      (256*(Fintype.card (Fin 4):ℝ)/(1/2)^3)*A+
        SourceExteriorNormIdentification.hessianNorm (2*r) (centers ν) Wn u*variance (ν i u) at hh
    simpa only [e,Hn,PrescribedExteriorTransport.sourcePointVelocity,
      SourceExteriorNormIdentification.hessianNorm,MaterialStreamHessian.spatialHessian,
      MaterialStreamHessian.spatialJacobian,Function.uncurry,hW,Fintype.card_fin,Nat.cast_ofNat,
      show (256:ℝ)*4/(1/2)^3=8192 by norm_num] using hh
  have hHn0:0≤Hn:=hHess.2.2.1
  have hEeach (i:Fin 4):‖e i‖≤(8192+Hn)*A:=by
    have hi:variance (ν i u)≤A:=Finset.single_le_sum (fun k _=>hVar k) (Finset.mem_univ i)
    exact (hEach i).trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hHn0)).trans_eq (by ring))
  have hE:‖e‖≤(8192+Hn)*A:=(pi_norm_le_iff_of_nonneg (by
    exact mul_nonneg (add_nonneg (by norm_num) hHn0) (Finset.sum_nonneg fun i _=>hVar i))).mpr hEeach
  have hOff:‖SourceOffsetProjection.Loff e‖≤2*((8192+Hn)*A):=
    (SourceOffsetProjection.Loff.le_opNorm e).trans
      ((mul_le_mul SourceOffsetProjection.norm_Loff_le_two hE (norm_nonneg _) (by norm_num:0≤(2:ℝ))))
  have hIntegral (i:Fin 4):Integrable (fun x:Plane=>μ n i t x • W i x) volume ∧
      e i=(τ/d) • rp i:=by
    have hs:=HierarchyCentroidAverage.self_free_mean q L hn strength (fun k l=>μ k l t) i hNow1 hNowTop
    have hAvg:centroidRate (μ n i) (fun z=>canonicalVelocity (Ω z)) t=∫x:Plane,μ n i t x • W i x:=by
      change (∫x:Plane,μ n i t x • canonicalVelocity (Ω t) x)=_
      calc
        _=(∫x:Plane,μ n i t x • canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l=>μ k l t)) x):=by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [(TransportedHierarchyIdentification.canonical_at q L N strength hflow hΩtr hΩ1 hΩTop
            μ μ0 htr hInit h1 hTop t htC x).2.2.2.1]
        _=_:=hs.2.2.2.2
    have he:=(hRaw.2 i).2.2.2.2.2.2.2.2
    rw [(hRaw.2 i).2.2.2.2.2.1.deriv,hAvg] at he
    exact ⟨hs.2.2.2.1,by simpa only [e,rp,b,ν,Vn,un,u,τ,d,ClusterCorrectedTransport.centers,sub_add_eq_sub_sub] using he⟩
  refine ⟨hRaw,?_,hHess.1,hHess.2.1,hHess.2.2.1,hHess.2.2.2,Finset.sum_nonneg (fun i _=>hVar i),hEach,hE,hOff⟩
  intro i
  have hm:=hMom i
  simpa only [e,rp,b,W,Vn,un,ν,u,τ,d,SourceNormalizationExteriorC1.components,
      hTime0,variance,CorrectedEnergyStatic.center,ClusterCorrectedTransport.centers]
    using And.intro hm.2.2.2.1 (And.intro hm.2.2.2.2.1
      (And.intro hm.2.2.2.2.2.1 (And.intro hm.2.2.2.2.2.2.1
        (And.intro hm.2.2.2.2.2.2.2 (hIntegral i)))))

end EulerLean.Patch.SelectedFineAbsolutePatchHelper

namespace EulerLean.Patch.SelectedFineAbsolutePatchHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 Vortex ConfigurationField CorrectedEnergyStatic
open scoped ENNReal Topology

/-! PRIVATE paired absolute patch payment. Each history keeps its OWN original
positive horizon and finite cutoff. Only their physical query time, receiver
scale and normalization agree; no cutoff padding or moment allowance is used. -/

private def FineAbsolutePatchPairData (q L r t:ℝ) (n:ℕ) (N:Fin 2→ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let A:=fun h=>∑i:Fin 4,variance (ν h i u)
  (∀h,FineAbsolutePatchData q L r t n (N h) (Ω h) (μ h)) ∧
  ‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤
    2*p⁻¹*((8192+Hn 1)*A 1+(8192+Hn 0)*A 0)

private theorem fine_absolute_patch_pair_at {q L δ r t:ℝ}
    (H:Fin 2→ℝ) (hH:∀h,0<H h)
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<r) (hrmax:r≤1/16) {n:ℕ} (N:Fin 2→ℕ) (hn:∀h,n≤N h)
    (hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ)
    (X Y:Fin 2→ℝ→Plane→Plane)
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun z=>canonicalVelocity (Ω h z)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn (H h) (Ω h) (Ω0 h) (X h))
    (hΩ1:∀h,MemLp (Ω0 h) 1 volume) (hΩTop:∀h,MemLp (Ω0 h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h,∀k≤N h,∀i,Flow.ExactTransportOn (H h) (μ h k i) (μ0 h k i) (X h))
    (hInit:∀h,Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L (N h) strength (μ0 h))
    (h1:∀h,∀k≤N h,∀i,MemLp (μ0 h k i) 1 volume)
    (hTop:∀h,∀k≤N h,∀i,MemLp (μ0 h k i) ⊤ volume)
    (hpos:∀h,∀k≤N h,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x)
    (hmass:∀h,∀k≤N h,∀i,(∫x:Plane,μ0 h k i x)=1)
    (hc:∀h,∀i,HasCompactSupport (μ0 h n i))
    (hμ:∀h,∀i,AEStronglyMeasurable (Function.uncurry (μ h n i))
      (((volume:Measure ℝ).restrict (Icc 0 (H h))).prod (volume:Measure Plane)))
    (ht:∀h,t∈Ioo (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hMacro:∀h,∀k≤N h,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k i t x=0)
    (hCore:∀h,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ h n) i t) (Scales.d q L n*(r/2))→μ h n i t x=0)
    (hBox:∀h,CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density
      (Scales.d q L n) 1 (μ h n i t)))∈SourceQuietChartClosure.sourceBox):
    FineAbsolutePatchPairData q L r t n N Ω μ:=by
  have hAll (h:Fin 2):FineAbsolutePatchData q L r t n (N h) (Ω h) (μ h):=
    fine_absolute_patch_at (hH h) hq hL hδ hδmax hr hrmax (hn h) hMargin
      (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h) (μ h) (μ0 h) (htr h) (hInit h)
      (h1 h) (hTop h) (hpos h) (hmass h) (hc h) (hμ h) (ht h) (Z h) (hMacro h) (hCore h) (hBox h)
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let A:=fun h=>∑i:Fin 4,variance (ν h i u)
  let E:=fun h=>(8192+Hn h)*A h
  have hOff (h:Fin 2):‖SourceOffsetProjection.Loff (e h)‖≤2*E h:=
    (hAll h).2.2.2.2.2.2.2.2.2
  have hp:0≤p⁻¹:=inv_nonneg.mpr (Scales.positionRatio_pos q L n).le
  refine ⟨hAll,?_⟩
  change ‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤2*p⁻¹*(E 1+E 0)
  calc
    _=p⁻¹*‖SourceOffsetProjection.Loff (e 1-e 0)‖:=by
      rw [norm_smul,Real.norm_of_nonneg hp]
    _≤p⁻¹*(‖SourceOffsetProjection.Loff (e 1)‖+‖SourceOffsetProjection.Loff (e 0)‖):=
      mul_le_mul_of_nonneg_left (by rw [map_sub];exact norm_sub_le _ _) hp
    _≤p⁻¹*(2*E 1+2*E 0):=mul_le_mul_of_nonneg_left (add_le_add (hOff 1) (hOff 0)) hp
    _=2*p⁻¹*(E 1+E 0):=by ring

end EulerLean.Patch.SelectedFineAbsolutePatchHelper

/-! PRIVATE exact physical-variance payment of the actual paired fine patch.
The preceding ORIGINAL-input packets supply BOTH first/square rows before
this spatial identity. No concentration/variance allowance is assumed. -/
namespace EulerLean.Patch.SelectedFineAbsolutePatchHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 Vortex ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling
open scoped ENNReal Topology

private def FinePatchVarianceData (q L r t:ℝ) (n:ℕ) (_N:Fin 2→ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let A:=fun h=>∑i:Fin 4,variance (ν h i u)
  let V:=fun h=>(∑i:Fin 4,variance (μ h n i t))/(Scales.a q L n)^2
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  (∀h,A h=η^2*V h ∧ 0≤V h) ∧
  A 1+A 0=η^2*Vf ∧ V 1+V 0=Vf ∧ 0≤Vf ∧
  ‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤
    2*(η^2/p)*((8192+Hn 1)*V 1+(8192+Hn 0)*V 0) ∧
  ‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤
    2*(8192+max (Hn 0) (Hn 1))*(η^2/p)*Vf

private theorem fine_patch_variance_from_actual {q L r t:ℝ} {n:ℕ} {N:Fin 2→ℕ}
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (hPair:FineAbsolutePatchPairData q L r t n N Ω μ):
    FineAbsolutePatchPairData q L r t n N Ω μ ∧ FinePatchVarianceData q L r t n N Ω μ:=by
  classical
  refine ⟨hPair,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let A:=fun h=>∑i:Fin 4,variance (ν h i u)
  let V:=fun h=>(∑i:Fin 4,variance (μ h n i t))/(Scales.a q L n)^2
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  have hTime:time 0 τ u=t:=by rw [time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L n).ne']
  -- BOTH retained genuine weighted rows precede the dilation identity.
  have hFirst (h:Fin 2)(i:Fin 4):Integrable (fun x:Plane=>μ h n i t x • x) volume:=
    ((hPair.1 h).1.2 i).1
  have hSquare (h:Fin 2)(i:Fin 4):
      Integrable (fun x:Plane=>μ h n i t x*‖x-center (μ h n i t)‖^2) volume:=
    ((hPair.1 h).2.1 i).1
  have hScale (h:Fin 2)(i:Fin 4):variance (ν h i u)=(d⁻¹)^2*variance (μ h n i t):=by
    have hh:=SpatialDensityMoments.variance (Scales.d_pos q L n) (hFirst h i) (hSquare h i)
    simpa only [ν,SourceNormalizationExteriorC1.components,hTime] using hh.2
  have hCoeff:η^2/(Scales.a q L n)^2=(d⁻¹)^2:=by
    dsimp only [η,d,Scales.a]
    field_simp [(Scales.d_pos q L n).ne',(Scales.eta_pos q L n).ne']
  have hA (h:Fin 2):A h=η^2*V h:=by
    calc
      _=(d⁻¹)^2*(∑i:Fin 4,variance (μ h n i t)):=by
        dsimp only [A]
        simp_rw [hScale h]
        rw [Finset.mul_sum]
      _=η^2*V h:=by dsimp only [V];rw [←hCoeff];ring
  have hV (h:Fin 2):0≤V h:=div_nonneg (Finset.sum_nonneg
    (fun i _=>((hPair.1 h).2.1 i).2.2.2.1)) (sq_nonneg _)
  have hSum:V 1+V 0=Vf:=by
    dsimp only [V,Vf,HierarchyNthSourceGradientClock.varianceFactor]
    ring
  have hAN:A 1+A 0=η^2*Vf:=by rw [hA 1,hA 0,←mul_add,hSum]
  have hOld:‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤
      2*p⁻¹*((8192+Hn 1)*A 1+(8192+Hn 0)*A 0):=hPair.2
  have hWeighted:‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤
      2*(η^2/p)*((8192+Hn 1)*V 1+(8192+Hn 0)*V 0):=by
    exact hOld.trans_eq (by rw [hA 1,hA 0];ring)
  have hMax:(8192+Hn 1)*V 1+(8192+Hn 0)*V 0≤
      (8192+max (Hn 0) (Hn 1))*(V 1+V 0):=by
    calc
      _≤(8192+max (Hn 0) (Hn 1))*V 1+(8192+max (Hn 0) (Hn 1))*V 0:=
        add_le_add
          (mul_le_mul_of_nonneg_right (add_le_add (le_refl (8192:ℝ)) (le_max_right _ _)) (hV 1))
          (mul_le_mul_of_nonneg_right (add_le_add (le_refl (8192:ℝ)) (le_max_left _ _)) (hV 0))
      _=_:=by ring
  have hWeight:0≤2*(η^2/p):=mul_nonneg (by norm_num)
    (div_nonneg (sq_nonneg _) (Scales.positionRatio_pos q L n).le)
  have hVF:0≤Vf:=hSum ▸ add_nonneg (hV 1) (hV 0)
  exact ⟨fun h=>⟨hA h,hV h⟩,hAN,hSum,hVF,
    hWeighted,(hWeighted.trans (mul_le_mul_of_nonneg_left hMax hWeight)).trans_eq (by rw [hSum];ring)⟩

private theorem fine_absolute_patch_variance_at {q L δ r t:ℝ}
    (H:Fin 2→ℝ) (hH:∀h,0<H h)
    (hq:3≤q) (hL:Real.log 8≤L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<r) (hrmax:r≤1/16) {n:ℕ} (N:Fin 2→ℕ) (hn:∀h,n≤N h)
    (hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ)
    (X Y:Fin 2→ℝ→Plane→Plane)
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun z=>canonicalVelocity (Ω h z)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn (H h) (Ω h) (Ω0 h) (X h))
    (hΩ1:∀h,MemLp (Ω0 h) 1 volume) (hΩTop:∀h,MemLp (Ω0 h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h,∀k≤N h,∀i,Flow.ExactTransportOn (H h) (μ h k i) (μ0 h k i) (X h))
    (hInit:∀h,Ω0 h=ᵐ[volume] HierarchyVelocitySplitting.density q L (N h) strength (μ0 h))
    (h1:∀h,∀k≤N h,∀i,MemLp (μ0 h k i) 1 volume)
    (hTop:∀h,∀k≤N h,∀i,MemLp (μ0 h k i) ⊤ volume)
    (hpos:∀h,∀k≤N h,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x)
    (hmass:∀h,∀k≤N h,∀i,(∫x:Plane,μ0 h k i x)=1)
    (hc:∀h,∀i,HasCompactSupport (μ0 h n i))
    (hμ:∀h,∀i,AEStronglyMeasurable (Function.uncurry (μ h n i))
      (((volume:Measure ℝ).restrict (Icc 0 (H h))).prod (volume:Measure Plane)))
    (ht:∀h,t∈Ioo (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hMacro:∀h,∀k≤N h,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ h k i t x=0)
    (hCore:∀h,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centers (μ h n) i t) (Scales.d q L n*(r/2))→μ h n i t x=0)
    (hBox:∀h,CenteredChart.axesCLM (fun i=>center (CanonicalSpatialRescaling.density
      (Scales.d q L n) 1 (μ h n i t)))∈SourceQuietChartClosure.sourceBox):
    FineAbsolutePatchPairData q L r t n N Ω μ ∧ FinePatchVarianceData q L r t n N Ω μ:=by
  have hPair:=fine_absolute_patch_pair_at H hH hq hL hδ hδmax hr hrmax N hn hMargin Ω Ω0 X Y
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ ht Z hMacro hCore hBox
  exact fine_patch_variance_from_actual Ω μ hPair

end EulerLean.Patch.SelectedFineAbsolutePatchHelper

namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1

private def SelectedFinePatchData (q L rn T:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀t∈Ioo (0:ℝ) T,
    SelectedFineAbsolutePatchHelper.FineAbsolutePatchPairData q L (2*rn) t n (fun _=>N) Ω μ ∧
    SelectedFineAbsolutePatchHelper.FinePatchVarianceData q L (2*rn) t n (fun _=>N) Ω μ

private def SelectedAlignedFinePatchCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        (∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))) ∧
        FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G ∧
        SelectedFineUpperXiData q L δ T Cscaled Cevt n N Ω μ (Φ (Fin.last n)) ∧
        SelectedFinePatchData q L rn T n N Ω μ

private theorem strengthen_fine_patch
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {Cquiet ε ηQuiet:ℝ} (hq:3≤q) (hδ:0<δ)(hδmax:δ≤1/64)
    (hrn:0<rn) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedFinePatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT :=by
  classical
  dsimp only [SelectedAlignedFinePatchCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hAll (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h) ∧ MemLp (Ω0 h) 1 volume ∧ MemLp (Ω0 h) ⊤ volume ∧
      Ω0 h=HierarchyVelocitySplitting.density q L N strength (μ0 h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1 ∧
        HasCompactSupport (μ0 h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ0 h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · exact hQP
    · exact hTP
  have hReg (h:Fin 2) (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω h) t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQData t (hTime t ht) j).2.2.1.le
    · exact hMacro t ht k hk
  have hCoreCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h n) i t)
        (Scales.d q L n*((2*rn)/2))→μ h n i t x=0:=by
    rw [show (2*rn)/2=rn by ring]
    apply (((hReg h n).2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg (Scales.d_pos q L n).le hrn.le)).mp ?_) i
    fin_cases h
    · exact ((hQData t (hTime t ht) n).2.1.le).trans
        (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (Scales.d_pos q L n).le)
    · exact hCore t ht n le_rfl
  have hBoxBoth (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))∈
        SourceQuietChartClosure.sourceBox:=by
    fin_cases h
    · exact interior_subset (hQData t (hTime t ht) n).1
    · exact hBox t ht n le_rfl
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hPatch:SelectedFinePatchData q L rn T n N Ω μ:=by
    intro t ht
    have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
    have htOne:t∈Ioo (0:ℝ) 1:=⟨ht.1,ht.2.trans_le hEnd⟩
    have hr:0<2*rn:=mul_pos (by norm_num) hrn
    have hrmax:2*rn≤(1/16:ℝ):=by linarith only [hrnmax,hapmax]
    have hd:0<Scales.d q L n:=Scales.d_pos q L n
    have hSize:2*Scales.d q L n≤δ*Scales.R L n:=by
      have hm:=hNumeric.2.2.2.2.2.2.2.2.2.2.1 n
      have ha:0≤Scales.a q L n:=(Scales.a_pos q L n).le
      have hR:0≤δ*Scales.R L n:=mul_nonneg hδ.le (Scales.R_pos L n).le
      linarith only [hm,ha,hR]
    have hMargin:4*(Scales.d q L n*(2*rn))<δ*Scales.R L n:=by
      have hm:=mul_le_mul_of_nonneg_left hrmax hd.le
      nlinarith only [hm,hSize,hd]
    exact SelectedFineAbsolutePatchHelper.fine_absolute_patch_variance_at (fun _=>1) (fun _=>zero_lt_one)
      hq hNumeric.1 hδ hδmax hr hrmax (fun _=>N) (fun _=>hn.le) hMargin
      Ω Ω0 X Y (fun h=>(hAll h).1) (fun h=>(hAll h).2.1)
      (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1) μ μ0
      (fun h k _ i=>(hAll h).2.2.2.2.2.1 k i)
      (fun h=>Eventually.of_forall fun x=>congrFun (hAll h).2.2.2.2.1 x)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
      (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
      (fun h i=>((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.1)
      (fun h i=>((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.2)
      (fun _=>htOne) (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t)
      (fun h k hk i=>hCarrier h t htC k hk i)
      (fun h i=>hCoreCarrier h t htC i) (fun h=>hBoxBoth h t htC)
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hPatch⟩

private theorem exists_aligned_fine_patch_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFinePatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT
:=by
  apply (exists_aligned_fine_upper_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hOld:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_fine_patch hq hδ hδmax hrn hapmax hrnmax degrees hNumeric hQuiet hFam.1.2.1 hOld
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hOld,hNew⟩


end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1


namespace EulerLean.Patch.SelectedFineScaledOffsetJetHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyNormalizedRemoteSplit SourceOffsetProjection
open scoped ENNReal Topology

private def FineScaledOffsetSlopeData (q L t tinObs sObs:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin 2→ℝ→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let B:=p⁻¹*(‖Dl‖+‖Du‖+‖Loff (e 1-e 0)‖)
  FineScaledOffsetData q L t tinObs sObs n N Ω μ Φ ∧
  ‖deriv ξ sObs‖≤B ∧
  ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,(‖ξ (sObs+h)‖-‖ξ sObs‖)/h<B+ε

private theorem fine_scaled_offset_slope_at {q L T t tinObs sObs:ℝ} {n N:ℕ}
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (ht:t∈Ioo (0:ℝ) T) (hObs:time tinObs (Scales.tau q L n) sObs=t):
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    FineScaledOffsetSlopeData q L t tinObs sObs n N Ω μ (Φ (Fin.last n)):=by
  have hOld:=fine_scaled_offset_at Ω μ Φ hJets ht hObs
  refine ⟨hOld.1,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let r:=fun h=>projected (Y h) (Hl h)+projected (Y h) (Hu h)+Loff (e h)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  let B:=p⁻¹*(‖Dl‖+‖Du‖+‖Loff (e 1-e 0)‖)
  have hXi:HasDerivAt ξ rhs sObs:=hOld.2.2.2.1
  have hRate:‖rhs‖≤B:=by
    change ‖p⁻¹ • (Dl+Du+Loff (e 1-e 0))‖≤_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.positionRatio_pos q L n).le)]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      (inv_nonneg.mpr (Scales.positionRatio_pos q L n).le)
  refine ⟨hOld.2,by rw [hXi.deriv];exact hRate,?_⟩
  intro ε hε
  have hShift:HasDerivAt (fun h=>ξ (sObs+h)) rhs 0:=by
    have hAt:HasDerivAt ξ rhs (sObs+id (0:ℝ)):=by
      simpa only [id_eq,add_zero] using hXi
    simpa only [Function.comp_def,id_eq,add_zero,one_smul] using
      hAt.scomp 0 ((hasDerivAt_id (0:ℝ)).const_add sObs)
  have hSlope:=hShift.hasDerivWithinAt.limsup_slope_norm_le
    (s:=Ioi (0:ℝ)) (lt_add_of_pos_right ‖rhs‖ hε)
  filter_upwards [hSlope,self_mem_nhdsWithin] with h hh hpos
  change 0<h at hpos
  have hRaw:(‖ξ (sObs+h)‖-‖ξ sObs‖)/h<‖rhs‖+ε:=by
    simpa only [sub_zero,add_zero,Real.norm_eq_abs,abs_of_pos hpos,div_eq_mul_inv,mul_comm] using hh
  exact hRaw.trans_le (add_le_add hRate le_rfl)

end EulerLean.Patch.SelectedFineScaledOffsetJetHelper

namespace EulerLean.Patch.SelectedFineXiFieldRateHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth CorrectedEnergyStatic
open CanonicalSpatialRescaling SourceNormalizationJetsC1 TransportMoment ClusterCorrectedTransport
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyNormalizedRemoteSplit SourceOffsetProjection WeightedWienerSpace CircularMultiplier
open SelectedFineScaledOffsetJetHelper SelectedFineLowerOffsetAffineHelper SelectedFineUpperOffsetAffineHelper
open scoped ENNReal Topology
private def FineXiFieldRateData (q L t tinObs sObs κ Λ Cy Cevt:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let A:=τ*Scales.h L^Scales.beta q
  let Bn:=Cevt*p^2
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let impulse:=fun h j=>∫x:Plane,omega h j x • x
  let cost:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=fun h=>16*(τ/(Scales.R L n)^3)*(∑j∈J,‖impulse h j‖)+
    96*(τ/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*cost h j)
  let M2:=fun h=>96*(τ/(Scales.R L n)^3)*(∑j∈J,‖impulse h j‖)+
    768*(τ/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*cost h j)
  let Bl:=32*A*‖ξ sObs‖+135168*A*(5+4*Cy)*E*Bn*u+512*A*Q+(368640+12288*Cy)*A*E
  let Bu:=M1 1*‖ξ sObs‖+(M1 0+M1 1)*Bn*u+8*(M2 0+M2 1)
  let Bp:=‖p⁻¹ • Loff (e 1-e 0)‖
  let B:=Bl+Bu+Bp
  FineScaledOffsetSlopeData q L t tinObs sObs n N Ω μ (Φ (Fin.last n)) ∧
  ‖deriv ξ sObs‖≤B ∧
  ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,(‖ξ (sObs+h)‖-‖ξ sObs‖)/h<B+ε

private theorem fine_xi_fields_at {q L T t tinObs sObs κ Λ Cy Cevt:ℝ}{n N:ℕ}
    (Ω:Fin 2→ℝ→Plane→ℝ)(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ)(G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (hJets:ActualParameterJetsData q L T n N Ω μ Φ)
    (hLower:NativeLowerXiData q L κ Λ Cy Cevt μ n Φ G t)
    (hUpper:FineUpperXiData q L Cevt n (fun _=>N) μ t (Φ (Fin.last n)))
    (ht:t∈Ioo (0:ℝ) T)(hObs:time tinObs (Scales.tau q L n) sObs=t):
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    NativeLowerXiData q L κ Λ Cy Cevt μ n Φ G t ∧
    FineUpperXiData q L Cevt n (fun _=>N) μ t (Φ (Fin.last n)) ∧
    FineXiFieldRateData q L t tinObs sObs κ Λ Cy Cevt n N Ω μ Φ G:=by
  have hRaw:=fine_scaled_offset_slope_at Ω μ Φ hJets ht hObs
  refine ⟨hJets,hLower,hUpper,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun t=>canonicalVelocity (Ω h t))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let y:=fun h z i=>centers (ν h) i z
  let m:=fun h=>Vortex.centroid (y h u 0) (y h u 1) (y h u 2) (y h u 3)
  let Y:=fun h i=>y h u i-m h
  let Hl:=fun h=>centered 0 τ d (lower q L n strength (μ h)) u (m h)
  let Hu:=fun h=>centered 0 τ d (upper q L N n strength (μ h)) u (m h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let χ:=fun h z=>(actualParameters q L (μ h) n (Φ (Fin.last n) h) (time tinObs τ z)).2.2
  let ξ:=fun z=>p⁻¹ • (χ 1 z-χ 0 z)
  let r:=fun h=>projected (Y h) (Hl h)+projected (Y h) (Hu h)+Loff (e h)
  let Dl:=projected (Y 1) (Hl 1)-projected (Y 0) (Hl 0)
  let Du:=projected (Y 1) (Hu 1)-projected (Y 0) (Hu 0)
  let rhs:=p⁻¹ • (Dl+Du+Loff (e 1-e 0))
  let A:=τ*Scales.h L^Scales.beta q
  let Bn:=Cevt*p^2
  let E:=coordinateMaximum q L κ Λ μ n Φ G t
  let Q:=HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b:=fun h j i=>center (μ h j i t)
  let c:=fun h j=>Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let omega:=fun h j=>ClusterEnergy.vorticity (fun i=>Scales.Gamma q L j*strength i) (μ h j · t)
  let impulse:=fun h j=>∫x:Plane,omega h j x • x
  let cost:=fun h j=>‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑i:Fin 4,variance (μ h j i t)
  let J:=Finset.Ico (n+1) (N+1)
  let M1:=fun h=>16*(τ/(Scales.R L n)^3)*(∑j∈J,‖impulse h j‖)+
    96*(τ/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*cost h j)
  let M2:=fun h=>96*(τ/(Scales.R L n)^3)*(∑j∈J,‖impulse h j‖)+
    768*(τ/(Scales.R L n)^4)*(∑j∈J,Scales.Gamma q L j*cost h j)
  let Bl:=32*A*‖ξ sObs‖+135168*A*(5+4*Cy)*E*Bn*u+512*A*Q+(368640+12288*Cy)*A*E
  let Bu:=M1 1*‖ξ sObs‖+(M1 0+M1 1)*Bn*u+8*(M2 0+M2 1)
  let Bp:=‖p⁻¹ • Loff (e 1-e 0)‖
  let B:=Bl+Bu+Bp
  have hXiAt:ξ sObs=p⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t).2.2):=by
    dsimp only [ξ,χ]
    rw [hObs]
  have hL:‖p⁻¹ • Dl‖≤Bl:=by
    have hh:=hLower.2.2.2.2.2.2
    dsimp only [Bl]
    rw [hXiAt]
    exact hh
  have hU:‖p⁻¹ • Du‖≤Bu:=by
    have hh:=hUpper.2.2.2.2.2.2.2.2.2.2
    dsimp only [Bu]
    rw [hXiAt]
    exact hh
  have hNorm (D:Plane):‖p⁻¹ • D‖=p⁻¹*‖D‖:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Scales.positionRatio_pos q L n).le)]
  have hBudget:p⁻¹*(‖Dl‖+‖Du‖+‖Loff (e 1-e 0)‖)≤B:=by
    calc
      _=‖p⁻¹ • Dl‖+‖p⁻¹ • Du‖+Bp:=by dsimp only [Bp];rw [hNorm,hNorm,hNorm];ring
      _≤Bl+Bu+Bp:=add_le_add (add_le_add hL hU) le_rfl
  refine ⟨hRaw.2,hRaw.2.2.1.trans hBudget,?_⟩
  intro ε hε
  filter_upwards [hRaw.2.2.2 ε hε] with h hh
  exact hh.trans_le (add_le_add hBudget le_rfl)

end EulerLean.Patch.SelectedFineXiFieldRateHelper

/-! PRIVATE SAME-family fine vector/norm rate. All24 preceding packets stay
inside the SAME Phi/G. Original clock queries remain explicit; no variance,
tail or endpoint absorption is asserted. -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1

private def SelectedFineXiFieldRateData (q L T τStar Λ Cy Cevt:ℝ) (n N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)
    (Φ:Fin (n+1)→Fin 2→ℝ→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ):Prop:=
  ∀t∈Ioo (0:ℝ) T,(∀j:Fin n,t/Scales.tau q L j≤τStar)→
    ∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
      SelectedFineXiFieldRateHelper.FineXiFieldRateData q L t tinObs sObs (1/4) Λ Cy Cevt n N Ω μ Φ G

private def SelectedAlignedFineFieldRateCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        (∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))) ∧
        FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G ∧
        SelectedFineUpperXiData q L δ T Cscaled Cevt n N Ω μ (Φ (Fin.last n)) ∧
        SelectedFinePatchData q L rn T n N Ω μ ∧
        SelectedFineXiFieldRateData q L T τStar Λ Cy Cevt n N Ω μ Φ G

private theorem strengthen_fine_field_rate
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hOld:SelectedAlignedFinePatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedFineFieldRateCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT:=by
  dsimp only [SelectedAlignedFineFieldRateCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hNew:SelectedFineXiFieldRateData q L T τStar Λ Cy Cevt n N Ω μ Φ G:=by
    intro t ht hClock tinObs sObs hObs
    have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
    have hLower:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t htC hClock
    have hUpper:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t htC
    have hRate:=SelectedFineXiFieldRateHelper.fine_xi_fields_at Ω μ Φ G
      hG.2.2.2.2.2.2.2.2.1 hLower.2.2.2.2.2.2.2.2 hUpper.2.2 ht hObs
    exact hRate.2.2.2
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hNew⟩

private theorem exists_aligned_fine_field_rate_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFinePatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineFieldRateCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT
:=by
  apply (exists_aligned_fine_patch_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hOld:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_fine_field_rate hOld
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hOld,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! PRIVATE fine-patch coefficient smallness. The hierarchy threshold precedes
ALL indices, cutoffs, original histories and times. The actual physical variance
factor remains literal; no concentration or eta-squared-V absorption is claimed. -/
namespace EulerLean.Patch.SelectedFineAbsolutePatchHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1 Vortex ConfigurationField CorrectedEnergyStatic
open CanonicalSpatialRescaling
open scoped ENNReal Topology

private theorem eta_square_position_exact {q:ℝ} (hq:3≤q) (L:ℝ) (n:ℕ):
    (Scales.eta q L n)^2/Scales.positionRatio q L n=
      Real.exp (-L*(2*Scales.M q+2*Scales.E q-1+8*Scales.alpha q*(n:ℝ)^2)):=by
  rw [Scales.eta_eq_exp,Scales.positionRatio_eq_exp hq,←Real.exp_nat_mul,←Real.exp_sub]
  congr 1
  ring

private theorem eta_square_position_le_cost {q L:ℝ} (hq:3≤q) (hL:0≤L) (n:ℕ):
    (Scales.eta q L n)^2/Scales.positionRatio q L n≤Scales.SourceErrorSmall.cost q L n:=by
  have hExponent:Scales.beta q≤2*Scales.M q+2*Scales.E q-1:=by
    have hM:=Scales.ten_lt_M hq
    have hE:=Scales.E_pos hq
    have hBeta:=Scales.beta_lt_two hq
    linarith only [hM,hE,hBeta]
  have hQuad:0≤8*Scales.alpha q*(n:ℝ)^2:=
    mul_nonneg (mul_nonneg (by norm_num) (Scales.alpha_pos hq).le) (sq_nonneg _)
  have hBound:(Scales.eta q L n)^2/Scales.positionRatio q L n≤(Scales.h L)^Scales.beta q:=by
    rw [eta_square_position_exact hq,Scales.h,←Real.exp_mul]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left (hExponent.trans (le_add_of_nonneg_right hQuad)) hL
    nlinarith only [hh]
  have hVar:0≤(Scales.eta q L n)^2/Scales.tau q L n:=
    div_nonneg (sq_nonneg _) (Scales.tau_pos q L n).le
  have hOff:0≤(Scales.h L)^(2*Scales.beta q-1)*(Scales.R L n)^(4*Scales.alpha q):=
    mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  exact hBound.trans (show (Scales.h L)^Scales.beta q≤Scales.SourceErrorSmall.cost q L n from
    (le_add_of_nonneg_right hVar).trans (le_add_of_nonneg_right hOff))

private theorem fine_patch_coefficient_threshold {q epsilon:ℝ}
    (hq:3≤q) (hepsilon:0<epsilon) (Lbase:ℝ):
  ∃Lpatch:ℝ, max Lbase (Real.log 8)≤Lpatch ∧
    ∀L:ℝ,Lpatch≤L→∀n:ℕ,∀H0 H1:ℝ,
      (0≤H0 ∧ H0≤256*(Scales.h L)^3)→
      (0≤H1 ∧ H1≤256*(Scales.h L)^3)→
      0≤2*(8192+max H0 H1)*((Scales.eta q L n)^2/Scales.positionRatio q L n) ∧
      2*(8192+max H0 H1)*((Scales.eta q L n)^2/Scales.positionRatio q L n)<epsilon:=by
  obtain ⟨A,hA⟩:=eventually_atTop.mp
    (Scales.SourceErrorSmall.eventually_all_small hq (by norm_num:(0:ℝ)≤16896) hepsilon)
  refine ⟨max (max Lbase (Real.log 8)) A,le_max_left _ _,?_⟩
  intro L hL n H0 H1 hH0 hH1
  have hLA:A≤L:=(le_max_right _ _).trans hL
  have hL8:Real.log 8≤L:=(le_max_right Lbase (Real.log 8)).trans ((le_max_left _ _).trans hL)
  have hL0:0≤L:=(Scales.L_pos_of_log_eight_le hL8).le
  have hh:Scales.h L≤1:=by rw [Scales.h,Real.exp_le_one_iff];linarith only [hL0]
  have hCube:(Scales.h L)^3≤1:=pow_le_one₀ (Scales.h_pos L).le hh
  have hMax:max H0 H1≤256:=max_le
    (hH0.2.trans (by nlinarith only [hCube])) (hH1.2.trans (by nlinarith only [hCube]))
  have hRatio:0≤(Scales.eta q L n)^2/Scales.positionRatio q L n:=
    div_nonneg (sq_nonneg _) (Scales.positionRatio_pos q L n).le
  have hCoefficient:0≤2*(8192+max H0 H1):=by
    have hm:=le_max_left H0 H1
    nlinarith only [hH0.1,hm]
  refine ⟨mul_nonneg hCoefficient hRatio,?_⟩
  calc
    _≤16896*((Scales.eta q L n)^2/Scales.positionRatio q L n):=
      mul_le_mul_of_nonneg_right (by linarith only [hMax]) hRatio
    _≤16896*Scales.SourceErrorSmall.cost q L n:=
      mul_le_mul_of_nonneg_left (eta_square_position_le_cost hq hL0 n) (by norm_num)
    _<epsilon:=(hA L hLA).2 n

private def FinePatchSmallCoefficientData (q L r t epsilon:ℝ) (n:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let coefficient:=2*(8192+max (Hn 0) (Hn 1))*(η^2/p)
  0≤coefficient ∧ coefficient<epsilon ∧
    ‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤epsilon*Vf

private theorem exists_actual_fine_patch_coefficient_threshold {q epsilon:ℝ}
    (hq:3≤q) (hepsilon:0<epsilon) (Lbase:ℝ):
  ∃Lpatch:ℝ,max Lbase (Real.log 8)≤Lpatch ∧
    (∀L:ℝ,Lpatch≤L→∀n:ℕ,∀H0 H1:ℝ,
      (0≤H0 ∧ H0≤256*(Scales.h L)^3)→
      (0≤H1 ∧ H1≤256*(Scales.h L)^3)→
      0≤2*(8192+max H0 H1)*((Scales.eta q L n)^2/Scales.positionRatio q L n) ∧
      2*(8192+max H0 H1)*((Scales.eta q L n)^2/Scales.positionRatio q L n)<epsilon) ∧
    ∀L:ℝ,Lpatch≤L→∀r t:ℝ,∀n:ℕ,∀N:Fin 2→ℕ,
      ∀Ω:Fin 2→ℝ→Plane→ℝ,∀μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ,
      FineAbsolutePatchPairData q L r t n N Ω μ→FinePatchVarianceData q L r t n N Ω μ→
      FineAbsolutePatchPairData q L r t n N Ω μ ∧ FinePatchVarianceData q L r t n N Ω μ ∧
      FinePatchSmallCoefficientData q L r t epsilon n Ω μ:=by
  obtain ⟨Lpatch,hPrior,hThreshold⟩:=fine_patch_coefficient_threshold hq hepsilon Lbase
  refine ⟨Lpatch,hPrior,hThreshold,?_⟩
  intro L hL r t n N Ω μ hPair hVar
  refine ⟨hPair,hVar,?_⟩
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let u:=t/τ
  let p:=Scales.positionRatio q L n
  let η:=Scales.eta q L n
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vn:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let e:=fun h i=>deriv (centroid (ν h i)) u-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vn h) u i
  let Hn:=fun h=>SourceExteriorNormIdentification.hessianNorm (2*r) (centers (ν h)) (Vn h) u
  let Vf:=HierarchyNthSourceGradientClock.varianceFactor q L n
    (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let coefficient:=2*(8192+max (Hn 0) (Hn 1))*(η^2/p)
  -- Genuine actual Hessian caps are extracted from the internally proved packets.
  have hHess (h:Fin 2):0≤Hn h ∧ Hn h≤256*(Scales.h L)^3:=
    ⟨(hPair.1 h).2.2.2.2.1,(hPair.1 h).2.2.2.2.2.1⟩
  have hCoeff:0≤coefficient ∧ coefficient<epsilon:=
    hThreshold L hL n (Hn 0) (Hn 1) (hHess 0) (hHess 1)
  have hV:0≤Vf:=hVar.2.2.2.1
  have hPatch:‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤coefficient*Vf:=hVar.2.2.2.2.2
  exact ⟨hCoeff.1,hCoeff.2,hPatch.trans (mul_le_mul_of_nonneg_right hCoeff.2.le hV)⟩

end EulerLean.Patch.SelectedFineAbsolutePatchHelper

/-! PRIVATE one-chooser fine patch coefficient successor. The EXISTING
positive epsilon is reused directly; variance remains actual and literal. -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1

private def SelectedFineSmallCoefficientData (q L rn T epsilon:ℝ) (n:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀t∈Ioo (0:ℝ) T,
    SelectedFineAbsolutePatchHelper.FinePatchSmallCoefficientData q L (2*rn) t epsilon n Ω μ

private def SelectedAlignedFineSmallCoefficientCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (epsilon:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        (∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))) ∧
        FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G ∧
        SelectedFineUpperXiData q L δ T Cscaled Cevt n N Ω μ (Φ (Fin.last n)) ∧
        SelectedFinePatchData q L rn T n N Ω μ ∧
        SelectedFineXiFieldRateData q L T τStar Λ Cy Cevt n N Ω μ Φ G ∧
        SelectedFineSmallCoefficientData q L rn T epsilon n Ω μ

private theorem strengthen_fine_small_coefficient
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {epsilon:ℝ}
    (hSmall:∀r t:ℝ,∀m:ℕ,∀N':Fin 2→ℕ,
      ∀Ω':Fin 2→ℝ→Plane→ℝ,∀μ':Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ,
      SelectedFineAbsolutePatchHelper.FineAbsolutePatchPairData q L r t m N' Ω' μ'→
      SelectedFineAbsolutePatchHelper.FinePatchVarianceData q L r t m N' Ω' μ'→
      SelectedFineAbsolutePatchHelper.FineAbsolutePatchPairData q L r t m N' Ω' μ' ∧
      SelectedFineAbsolutePatchHelper.FinePatchVarianceData q L r t m N' Ω' μ' ∧
      SelectedFineAbsolutePatchHelper.FinePatchSmallCoefficientData q L r t epsilon m Ω' μ')
    (hOld:SelectedAlignedFineFieldRateCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N p u eQ eT):
    SelectedAlignedFineSmallCoefficientCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ epsilon N p u eQ eT:=by
  dsimp only [SelectedAlignedFineSmallCoefficientCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  have hNew:SelectedFineSmallCoefficientData q L rn T epsilon n Ω μ:=by
    intro t ht
    have hPacket:=hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
    have hAt:=hSmall (2*rn) t n (fun _=>N) Ω μ hPacket.1 hPacket.2
    exact hAt.2.2
  exact ⟨hG.1,hG.2.1,hG.2.2.1,hG.2.2.2.1,hG.2.2.2.2.1,hG.2.2.2.2.2.1,hG.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,hNew⟩

private theorem exists_aligned_fine_small_coefficient_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFinePatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineFieldRateCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineSmallCoefficientCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT
:=by
  apply (exists_aligned_fine_field_rate_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  obtain ⟨Lpatch,_,_,hActual⟩:=
    SelectedFineAbsolutePatchHelper.exists_actual_fine_patch_coefficient_threshold hq hε Ltop
  intro Lrequest
  apply (h35.2 (max Lrequest Lpatch)).imp
  intro L hLData
  have hOldLower:max Ltop Lrequest≤L:=
    (max_le_max_left Ltop (le_max_left Lrequest Lpatch)).trans hLData.1
  have hLPatch:Lpatch≤L:=(le_max_right Lrequest Lpatch).trans
    ((le_max_right Ltop (max Lrequest Lpatch)).trans hLData.1)
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hOldLower,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hOld:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_fine_small_coefficient (hActual L hLPatch) hOld
  exact ⟨hFam.1,hFam.2.1,hFam.2.2.1,hFam.2.2.2.1,hFam.2.2.2.2.1,hFam.2.2.2.2.2.1,hFam.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,hOld,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! PRIVATE selected sharp fine offset row; all current variances remain literal.
Only a new output is added. The inherited7221 prefix is retained unchanged. -/
namespace EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open CanonicalSpatialRescaling SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedAuxiliaryEntranceC1 HierarchyQuietSelectedInitialMeanC1
open HierarchyQuietSelectedInitialAlignmentC1 HierarchyQuietSelectedInitialComparisonC1
open QuietHierarchyEulerParameterFamily HierarchyQuietSelectedGlobalPhaseC1
open HierarchyQuietSelectedGlobalPhaseResidualC1 HierarchyQuietSelectedRelativePhaseC1
open HierarchyQuietSelectedScaledPhaseC1 HierarchyQuietSelectedNeutralUpperC1
open HierarchyQuietSelectedAngularPatchC1
open ReceiverShootingPhaseInterval (cw CW)
open scoped ENNReal Topology


open WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedCoefficientPathsC1
open HierarchyQuietSelectedCurrentConcentrationC1

open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open HierarchyMatchedLowerObserverIncrementC1 HierarchyMatchedLowerMeanIncrementC1
open HierarchyMatchedLowerMeanPointC1 HierarchyMatchedLowerMeanBallDerivativesC1
open HierarchyMatchedLowerMeanShapeCorrectionC1 HierarchyMatchedLowerMeanShapeSumC1
open HierarchyMatchedLowerMeanPointRemainderC1 HierarchyMatchedLowerReducedMeanDifferenceC1
open HierarchyMatchedLowerMeanPointGroupC1 HierarchyMatchedLowerMeanRemainderWeightsC1
open HierarchyMatchedLowerFullGradientCouplingC1 HierarchyMatchedLowerNeutralTailCouplingC1
open HierarchyMatchedLowerCenteredFieldC1 HierarchyMatchedLowerGraphCouplingC1 Vortex
open scoped ENNReal Topology

open HierarchyMatchedLowerCenteredPositionC1
open HierarchyMatchedLowerAlignedCenterC1

open HierarchyMatchedLowerPhaseProjectionC1 ConfigurationField

open HierarchyMatchedLowerPhaseProjectionC1 HierarchyMatchedLowerPhasePatchC1

open HierarchyMatchedLowerCoordinateComparisonC1 HierarchyMatchedLowerCoordinatePhaseC1


open HierarchyQuietSelectedLowerCoordinateC1

open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedLowerGraphSlopeC1
open HierarchySourceCurrentWeightedDefectC1
open MaterialStreamHessian FullChartSmooth HierarchyNormalizedRemoteSplit SourceQuadraticShapeDifference

open HierarchyQuietSelectedCurrentPatchC1

open HierarchyQuietSelectedStableRateC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedLowerGraphSlopeC1
open WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily CanonicalSpatialRescaling ClusterCorrectedTransport
open Vortex.ConfigurationField HierarchyQuietSelectedLowerShapeC1
open scoped Topology ENNReal
open HierarchyQuietSelectedLowerGraphMaximumC1

open HierarchyQuietSelectedPrefixLowerFieldC1

open HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1

open HierarchyQuietSelectedCommonProjectionsC1

open Set MeasureTheory Euler Vortex FullChartSmooth TransportMoment CorrectedEnergyStatic
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyMatchedLowerGradientBoundC1
open HierarchyMatchedLowerNeutralTailCouplingC1 ConfigurationField
open scoped ENNReal Topology

open HierarchyQuietSelectedCoarseComparisonC1

open HierarchyQuietSelectedCoarseSlopeC1

def SelectedSharpFinePatchData (q L _rn T:ℝ) (n _N:ℕ)
    (Ω:Fin 2→ℝ→Plane→ℝ) (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀t∈Ioo (0:ℝ) T,
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let age:=t/τ
    let p:=Scales.positionRatio q L n
    let η:=Scales.eta q L n
    let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
    let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
    let Vi:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
    let e:=fun h i=>deriv (centroid (ν h i)) age-
      PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vi h) age i
    ‖p⁻¹ • SourceOffsetProjection.Loff (e 1-e 0)‖≤
      128*p^2*η^2*HierarchyNthSourceGradientClock.varianceFactor q L n
        (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)

private theorem selected_sharp_patch_query
    {q L B δ rn ap Cquiet ε ηQuiet:ℝ} {N:ℕ} {p:Parameters q L B N}
    {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT):
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    SelectedSharpFinePatchData q L rn T n N Ω μ:=by
  classical
  dsimp only
  intro ψ n hn T hT hEnd hMacro _hBox hCore _hHighGap _hHighCore
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.initialTag q L B p
    else TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let Ω0:=fun (h:Fin 2)=>if h=0 then QuietHierarchyEulerParameterFamily.initial q L B p
    else TriggeredHierarchyInitialData.initial q L B p (u 0) ψ
  let X:=fun (h:Fin 2)=>if h=0 then (eQ p).flow else (eT ψ).flow
  let Y:=fun (h:Fin 2)=>if h=0 then (eQ p).inverseFlow else (eT ψ).inverseFlow
  have hQP:=QuietHierarchyFiniteTagDataC1.properties hQuiet.2.1 hQuiet.2.2.2.2.2.2.2.2.1 p
  have hTP:=TriggeredHierarchyFiniteTagDataC1.properties p (u 0) hTagT ψ
  have hAll (h:Fin 2):
      Flow.IsInvertibleRegularLagrangianFlowOn 1 (fun t=>canonicalVelocity (Ω h t)) (X h) (Y h) ∧
      Flow.ExactTransportOn 1 (Ω h) (Ω0 h) (X h) ∧ MemLp (Ω0 h) 1 volume ∧ MemLp (Ω0 h) ⊤ volume ∧
      Ω0 h=HierarchyVelocitySplitting.density q L N strength (μ0 h) ∧
      (∀k:ℕ,∀i:Fin 4,Flow.ExactTransportOn 1 (μ h k i) (μ0 h k i) (X h)) ∧
      (∀k≤N,∀i:Fin 4,MemLp (μ0 h k i) 1 volume ∧ MemLp (μ0 h k i) ⊤ volume ∧
        (∀ᵐx∂(volume:Measure Plane),0≤μ0 h k i x) ∧ (∫x:Plane,μ0 h k i x)=1 ∧
        HasCompactSupport (μ0 h k i) ∧ AEStronglyMeasurable (Function.uncurry (μ h k i))
          (((volume:Measure ℝ).restrict (Icc 0 1)).prod (volume:Measure Plane))) ∧
      ∀k:ℕ,N<k→∀i:Fin 4,μ0 h k i=0 ∧ μ h k i=0:=by
    fin_cases h
    · exact hQP
    · exact hTP
  have hReg (h:Fin 2) (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) (hAll h).1 (hAll h).2.1 (hAll h).2.2.1 (hAll h).2.2.2.1
    (μ h k) (μ0 h k) ((hAll h).2.2.2.2.2.1 k)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>((hAll h).2.2.2.2.2.2.1 k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hQData:=hQuiet.2.2.2.2.2.2.2.2.2.2
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hEnd⟩
  have hCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall
        (TransportedCanonicalReference.reference 1 (Ω h) t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ h k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    apply (((hReg h j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp ?_) i
    fin_cases h
    · exact (hQData t (hTime t ht) j).2.2.1.le
    · exact hMacro t ht k hk
  have hCoreCarrier (h:Fin 2) (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ h n) i t)
        (Scales.d q L n*rn)→μ h n i t x=0:=by
    apply (((hReg h n).2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg (Scales.d_pos q L n).le hrn.le)).mp ?_) i
    fin_cases h
    · exact ((hQData t (hTime t ht) n).2.1.le).trans
        (mul_le_mul_of_nonneg_left (half_le_self hrn.le) (Scales.d_pos q L n).le)
    · exact hCore t ht n le_rfl
  intro t ht
  have htC:t∈Icc (0:ℝ) T:=Ioo_subset_Icc_self ht
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let age:=t/τ
  let ν:=fun h=>SourceNormalizationExteriorC1.components 0 τ d (μ h n)
  let un:=fun h=>velocity 0 τ d (fun z=>canonicalVelocity (Ω h z))
  let Vi:=fun h=>ClusterVarianceDynamics.exteriorField strength (ν h) (un h)
  let Vp:=fun h=>ClusterVarianceDynamics.exteriorField
    (fun i=>Scales.Gamma q L n*strength i) (μ h n) (fun z=>canonicalVelocity (Ω h z))
  let Vr:=fun h=>velocity 0 τ d (Vp h)
  let er:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vr h) age i
  let ei:=fun h i=>deriv (centroid (ν h i)) age-
    PrescribedExteriorTransport.sourcePointVelocity strength (centers (ν h)) (Vi h) age i
  have hτ:0<τ:=Scales.tau_pos q L n
  have hAge:age∈Ioo (0:ℝ) (T/τ):=
    ⟨div_pos ht.1 hτ,div_lt_div_of_pos_right ht.2 hτ⟩
  have hTimeZero:time 0 (Scales.tau q L n) age=t:=by
    change time 0 τ age=t
    dsimp only [time,age]
    rw [zero_add,mul_div_cancel₀ _ hτ.ne']
  have hStop:0+τ*(T/τ)≤1:=by rw [zero_add,mul_div_cancel₀ _ hτ.ne'];exact hEnd
  have hRaw:=HierarchyNormalizedOffsetErrorSharpPairAt.bound_at (tin:=0) (s:=age)
    hq hNumeric.1 (fun _=>1) (fun _=>δ) (fun _=>rn) (fun _=>T/τ) (fun _=>N) n
    (fun _=>zero_lt_one) (fun _=>hδ) (fun _=>hδmax) (fun _=>hrn) (fun _=>hn.le)
    (fun _=>hNumeric.2.2.2.2.1 n) (fun _=>div_nonneg hT.le hτ.le) (by norm_num)
    (fun _=>hStop) (fun _=>hAge)
    Ω Ω0 X Y (fun h=>(hAll h).1) (fun h=>(hAll h).2.1)
    (fun h=>(hAll h).2.2.1) (fun h=>(hAll h).2.2.2.1) μ μ0
    (fun h k _ i=>(hAll h).2.2.2.2.2.1 k i)
    (fun h=>Eventually.of_forall fun x=>congrFun (hAll h).2.2.2.2.1 x)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.1)
    (fun h k hk i=>((hAll h).2.2.2.2.2.2.1 k hk i).2.2.2.1)
    (fun h i=>((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.1)
    (fun h i=>((hAll h).2.2.2.2.2.2.1 n hn.le i).2.2.2.2.2)
    (fun h=>TransportedCanonicalReference.reference 1 (Ω h) t)
    (fun h k hk i=>by simpa only [hTimeZero] using hCarrier h t htC k hk i)
    (fun h i=>by simpa only [hTimeZero] using hCoreCarrier h t htC i)
  have hField (h:Fin 2):Vi h age=Vr h age:=funext (hRaw.1 h).1.1
  have he (h:Fin 2):ei h=er h:=by
    funext i
    dsimp only [ei,er,PrescribedExteriorTransport.sourcePointVelocity]
    rw [hField h]
  have hBound:=hRaw.2.2.2
  change ‖(Scales.positionRatio q L n)⁻¹ • SourceOffsetProjection.Loff (ei 1-ei 0)‖≤_
  rw [he 1,he 0]
  change ‖(Scales.positionRatio q L n)⁻¹ • SourceOffsetProjection.Loff (er 1-er 0)‖≤
    128*(Scales.positionRatio q L n)^2*(Scales.eta q L n)^2*
      HierarchyNthSourceGradientClock.varianceFactor q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  simpa only [hTimeZero,er,ν,Vr,Vp,d,τ] using hBound

def SelectedAlignedFineSharpPatchCapability (Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
    Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ) (epsilon:ℝ) (N:ℕ)
    (p:Parameters q L B N) (u:ℝ→VortexState) {hq₁:1<q}
    (eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)):Prop:=
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    ∃Φ:Fin ((n:ℕ)+1)→Fin 2→ℝ→ℝ,
      (∀j:Fin ((n:ℕ)+1),GivenCoefficientPairData q L δ 0 (T/Scales.tau q L j) Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ (Φ j)) ∧
      (∀j:Fin ((n:ℕ)+1),∀tin S:ℝ,∀Ψ:Fin 2→ℝ→ℝ,
        GivenCoefficientPairData q L δ tin S Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ j N Ω μ Ψ→
        ∀h t,0≤t→t≤T→t≤tin+Scales.tau q L j*S→Φ j h t=Ψ h t) ∧
      (∀t∈Icc (0:ℝ) T,∀h (j:Fin ((n:ℕ)+1)),
        (∀i,Integrable (fun x:Plane=>μ h j i t x • x) volume ∧
          Integrable (fun x:Plane=>density (Scales.d q L j) 1 (μ h j i t) x • x) volume ∧
          center (density (Scales.d q L j) 1 (μ h j i t))=(Scales.d q L j)⁻¹ • center (μ h j i t)) ∧
        (actualParameters q L (μ h) j (Φ j h) t).1∈smallSaddleBox ∧
        ‖(actualParameters q L (μ h) j (Φ j h) t).2.2‖≤1/16 ∧
        CenteredChart.axesCLM (fun i=>center (density (Scales.d q L j) 1 (μ h j i t)))=
          FullChartSmooth.inverseTuple (actualParameters q L (μ h) j (Φ j h) t)) ∧
      ∃G:Fin (n:ℕ)→Fin 4→Fin 2→ℝ→Space ℤ,
        (GraphComparisonData (ap/2) q L T (1/4) Λ (1/2) (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar J Cp Cchart Cpatch Cproj Cy CphaseLower Ccompare (by norm_num)
          (fun _=>N) strength Ω μ n G ∧
        ActualCoordinateData q L T (1/4) Λ τStar Cy CphaseLower Ccompare μ n Φ G ∧
        coordinateMaximum q L (1/4) Λ μ n Φ G 0=0 ∧
        ActualLowerShapeData q L T (1/4) Λ τStar Cy Cshape μ n Φ G ∧
        GraphSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        GraphMaximumSlopeData q L T (1/4) Λ (1/2) τStar Cgraph Cy (fun _=>N) μ n Φ G ∧
        AllPrefixLowerFieldData q L T (1/4) Λ τStar strength μ n G ∧
        CoordinateCommonReceiverData q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        ActualParameterJetsData q L T n N Ω μ Φ ∧
        ClosedParameterData q L T n μ Φ ∧
        CommonProjectionData Csh Cph q L T (1/4) Λ τStar Cy strength μ n Φ G ∧
        (∀j:Fin (n:ℕ),GlobalShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph (1/2) τStar Caction (fun _=>N) strength μ j (G j)) ∧
        CoarseShapePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Caction (fun _=>N) strength μ n Φ G ∧
        PaidFullGradientCoordinateData q L T (1/4) Λ τStar Cy Cfine (fun _=>N) μ n Φ G ∧
        CoarsePhasePatchData q L T (1/4) Λ (1/8)
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph τStar Cy Cpatch (fun _=>N) strength μ n Φ G ∧
        CoarseObservedParameterData q L δ T τStar Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ n N Ω μ Φ ∧
        CurrentGradientPaidSlopeData Cs CnP Cc Ccentral CqShape CqPhase Clinear Cfine Csh Cph Caction Cpatch Cy
          (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2)))
          Cgraph q L T (1/4) Λ τStar n N Ω μ Φ G ∧
        FineConfigurationData Cc q L T n μ Φ ∧
        ObservedAlignedMeanData (ap/2) q L T (1/4) Λ (7*((512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2)*(16/(ap/2))) Cgraph τStar Cp Cy Cfine
          (fun _=>N) μ n Φ G ∧
        FineWeightedMeanData q L T Cscaled Cevt
          (HierarchyCentroidAverage.hessianConstant (ap/2)/4+12/(ap/2)^3) n μ (Φ (Fin.last n)) ∧
        (∀t∈Ioo (0:ℝ) T,∀tinObs sObs:ℝ,time tinObs (Scales.tau q L n) sObs=t→
          SelectedFineScaledOffsetJetHelper.FineScaledOffsetData q L t tinObs sObs n N Ω μ (Φ (Fin.last n))) ∧
        FineLowerXiData q L T (1/4) Λ τStar Cproj Cy CphaseLower Ccompare Cscaled Cevt n μ Φ G ∧
        SelectedFineUpperXiData q L δ T Cscaled Cevt n N Ω μ (Φ (Fin.last n)) ∧
        SelectedFinePatchData q L rn T n N Ω μ ∧
        SelectedFineXiFieldRateData q L T τStar Λ Cy Cevt n N Ω μ Φ G ∧
        SelectedFineSmallCoefficientData q L rn T epsilon n Ω μ) ∧
        SelectedSharpFinePatchData q L rn T n N Ω μ

private theorem strengthen_fine_sharp_patch
    {Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ:ℝ}
    {N:ℕ} {p:Parameters q L B N} {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    {epsilon ηQuiet Cquiet:ℝ}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B epsilon δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hOld:SelectedAlignedFineSmallCoefficientCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ epsilon N p u eQ eT):
    SelectedAlignedFineSharpPatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L B δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
      Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ epsilon N p u eQ eT:=by
  dsimp only [SelectedAlignedFineSharpPatchCapability]
  intro ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
    else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hSharp:SelectedSharpFinePatchData q L rn T n N Ω μ:=
    selected_sharp_patch_query hq hδ hδmax hrn degrees hNumeric hQuiet hTagT
      ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore
  apply (hOld ψ n hn T hT hEnd hMacro hBox hCore hHighGap hHighCore).imp
  intro Φ hΦ
  refine ⟨hΦ.1,hΦ.2.1,hΦ.2.2.1,?_⟩
  apply hΦ.2.2.2.imp
  intro G hG
  exact ⟨hG,hSharp⟩

theorem exists_aligned_fine_sharp_patch_constants {q Cfr hStar c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hStar0:0≤hStar)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees:Finset ℕ) (Lbase:ℝ):
    ∃Cs:ℝ,0<Cs ∧ ∃CnP:ℝ,0<CnP ∧ ∃Cc:ℝ,1≤Cc ∧
    SelectedNthMeanBallGradientHelper.NthStaticBounds Cs CnP Cc ∧
    ∃Cfine:ℝ,1≤Cfine ∧ ∃Ccentral:ℝ,1≤Ccentral ∧
    ∃CqShape:ℝ,0<CqShape ∧ ∃CqPhase:ℝ,0<CqPhase ∧
    CoarseInternalQuadraticCapability Ccentral CqShape CqPhase ∧
    CoarseFullRhsNormCapability Ccentral CqShape CqPhase ∧
    ∃Csh:ℝ,0<Csh ∧ ∃Cph:ℝ,0<Cph ∧ ∃Caction:ℝ,1≤Caction ∧
    ∃CbStable:ℝ,1≤CbStable ∧
    ∃CshapePatch:ℝ,0<CshapePatch ∧
    ∃Cshape:ℝ,0<Cshape ∧
    ∃Cy:ℝ,1≤Cy ∧ ∃CphaseLower:ℝ,0<CphaseLower ∧
    let Ccompare:=comparisonConstant Cy CphaseLower
    0<Ccompare ∧ ∃Cproj:ℝ,0<Cproj ∧ ∃Cp:ℝ,0<Cp ∧ ∃Cchart:ℝ,1≤Cchart ∧ ∃Cpatch:ℝ,1≤Cpatch ∧
    let R:=(1/2)/4
    let Ctotal:=(512/(ap/2)^2)+(33554432/(ap/2)^4)+(1179648/(ap/2)^4)*(16/(ap/2))^2
    let Ban:=16/(ap/2)
    let _M:=7*Ctotal*Ban
    ∃ηGraph∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃Cgraph≥1,∃J≥0,
      Λ*τStar≤(1/4)/4 ∧
    ∃Cupper>0,∃Cupperproj>0,
    ∃Cscaled>0,∃Cquad>0,∃Clinear≥1,∃Cres>0,∃Cphase>0,∃sEnt>0,
    let Cpaper:=HierarchySourceBudgetSmallC1.sourceAllowance Cfr hStar sEnt CW cw lambda
    ∃ηQuiet>0,ηQuiet<1 ∧ ∃Cquiet≥1,
    HierarchyQuietConcentrationC1.TechnicalData rn Cpaper ηQuiet Cquiet ∧
    let Cvar:=2*Cquiet
    let CpatchQ:=patchConstant Cvar Cres
    0<CpatchQ ∧
    let Cevt:=eventConstant Cvar
    let Bquiet:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃δPair>0,δPair≤1 ∧ ∃ηPair>0,ηPair<1 ∧ ηPair<Rpair ∧ ∃Cpair≥1,
      ∃K:ℝ,16≤K ∧ ∃a<0,∃u:ℝ→VortexState,∃C₀>0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u ∧
      ∃Cstar≥1,∃Ltop:ℝ,Lbase≤Ltop ∧ 0≤Ltop ∧
      TopUniformData q Bquiet rn ap Rpair Cpair Cstar K Ltop ηPair δPair δ u hq ∧
      ∃Cr:ℝ,0<Cr ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
      ∀Lrequest:ℝ,∃L:ℝ,max Ltop Lrequest≤L ∧ QuietNumericalData q L Bquiet ε δ rn ηQuiet Cvar degrees ∧
      HierarchyAllQuietOtherStopsC1.GenericOtherStopsData q L
        (HierarchySourceBudgetSmallC1.sourceAllowance Cfr 0 0 0 1 Vortex.lambda) c δ rn Cquiet ∧
      (∀n:ℕ,Bquiet*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n<1) ∧
      (∀n:ℕ,(Ccoef*Bquiet)*Scales.ReferenceBox.width q L n<1/16) ∧
      CurrentWeightedCapability q L Cfr hStar sEnt CW cw c δ rn Cquiet Cr ∧
      AuxiliaryData q L sEnt u ∧
      (∀j:ℕ,Scales.eta q L j<ηGraph) ∧
      ∀N:ℕ,∃eQ:∀p:Parameters q L Bquiet N,LagrangianEulerEvolution q
        (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) (QuietHierarchyEulerParameterFamily.initial q L Bquiet p),
      ∃pquiet:Parameters q L Bquiet N,QuietData q L Bquiet δ rn Cquiet N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ pquiet ∧
      ∃eT:∀ψ:ℝ,LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
        (TriggeredHierarchyInitialData.initial q L Bquiet pquiet (u 0) ψ),
      (TriggeredHierarchyTopInitializationUniformC1.TopInitializationData
        q L Bquiet rn ap Rpair Cpair Cstar K N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      LowerMatchingData q L Bquiet N pquiet u (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      InitialMeanData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      HierarchyQuietSelectedAdjacentLineC1.AdjacentLineCapability q L Bquiet δ c N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialAlignmentData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eT ∧
      InitialComparisonData q L Bquiet N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPhaseCapability q L Bquiet δ Cphase N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedResidualCapability q L Bquiet δ Cphase Cres N pquiet u (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedRelativePhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT  ∧
      QuietOffsetGrowthData q L Cevt N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedScaledPhaseCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      UpperData q L δ Cupper Cupperproj N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      QuietPatchBudgetData q L δ rn Cvar N (eQ pquiet).vorticity (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedQuietPatchCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoefficientPathsCapability q L Bquiet δ Cphase Cres Cquad Clinear Cscaled Cevt rn CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentConcentrationCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerCoordinateCapability q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerShapeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedLowerGraphSlopeCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCurrentPatchCapability q L Bquiet δ rn c Cquiet Cfr hStar sEnt CshapePatch
        Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      QuietStableData q L Cvar CbStable N (QuietHierarchyInitialCarrier.tag eQ pquiet) ∧
      SelectedLowerGraphMaximumCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedPrefixLowerFieldCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonLowerJetsCapability Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCommonProjectionsCapability Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarseComparisonCapability Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedCoarsePaidSlopeCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedMeanCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineLowerCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineUpperCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFinePatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineFieldRateCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT ∧
      SelectedAlignedFineSmallCoefficientCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT) ∧
      SelectedAlignedFineSharpPatchCapability Cs CnP Cc Ccentral CqShape CqPhase Cfine Csh Cph Caction Cshape q L Bquiet δ rn ap Cy CphaseLower Ccompare Cproj Cp Cchart Cpatch
        Λ Cgraph τStar J Cphase Cres Cquad Clinear Cscaled Cevt CpatchQ ε N pquiet u
        (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ eT
:=by
  apply (exists_aligned_fine_small_coefficient_constants
    hq hCfr hStar0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase).imp
  intro Cs hCsData
  refine ⟨hCsData.1,?_⟩
  apply hCsData.2.imp
  intro CnP hCnPData
  refine ⟨hCnPData.1,?_⟩
  apply hCnPData.2.imp
  intro Cc hCcData
  refine ⟨hCcData.1,hCcData.2.1,?_⟩
  apply hCcData.2.2.imp
  intro Cfine hCfineData
  refine ⟨hCfineData.1,?_⟩
  apply hCfineData.2.imp
  intro Ccentral hCentralData
  refine ⟨hCentralData.1,?_⟩
  apply hCentralData.2.imp
  intro CqShape hQShapeData
  refine ⟨hQShapeData.1,?_⟩
  apply hQShapeData.2.imp
  intro CqPhase hQPhaseData
  have hRhsStatic:=hQPhaseData.2.2.1
  refine ⟨hQPhaseData.1,hQPhaseData.2.1,hRhsStatic,?_⟩
  apply hQPhaseData.2.2.2.imp
  intro Csh hSh
  refine ⟨hSh.1,?_⟩
  apply hSh.2.imp
  intro Cph hPh
  refine ⟨hPh.1,?_⟩
  apply hPh.2.imp
  intro Caction hAction
  refine ⟨hAction.1,?_⟩
  apply hAction.2.imp
  intro CbStable h0
  refine ⟨h0.1,?_⟩
  apply h0.2.imp
  intro CshapePatch h1
  refine ⟨h1.1,?_⟩
  apply h1.2.imp
  intro Cshape h2
  refine ⟨h2.1,?_⟩
  apply h2.2.imp
  intro Cy h3
  refine ⟨h3.1,?_⟩
  apply h3.2.imp
  intro CphaseLower h4
  refine ⟨h4.1,h4.2.1,?_⟩
  apply h4.2.2.imp
  intro Cproj h5
  refine ⟨h5.1,?_⟩
  apply h5.2.imp
  intro Cp h6
  refine ⟨h6.1,?_⟩
  apply h6.2.imp
  intro Cchart h7
  refine ⟨h7.1,?_⟩
  apply h7.2.imp
  intro Cpatch h8
  refine ⟨h8.1,?_⟩
  apply h8.2.imp
  intro ηGraph h9
  refine ⟨h9.1,?_⟩
  apply h9.2.imp
  intro τStar h10
  refine ⟨h10.1,?_⟩
  apply h10.2.imp
  intro Λ h11
  refine ⟨h11.1,?_⟩
  apply h11.2.imp
  intro Cgraph h12
  refine ⟨h12.1,?_⟩
  apply h12.2.imp
  intro J h13
  refine ⟨h13.1,h13.2.1,?_⟩
  apply h13.2.2.imp
  intro Cupper h14
  refine ⟨h14.1,?_⟩
  apply h14.2.imp
  intro Cupperproj h15
  refine ⟨h15.1,?_⟩
  apply h15.2.imp
  intro Cscaled h16
  refine ⟨h16.1,?_⟩
  apply h16.2.imp
  intro Cquad h17
  refine ⟨h17.1,?_⟩
  apply h17.2.imp
  intro Clinear h18
  refine ⟨h18.1,?_⟩
  apply h18.2.imp
  intro Cres h19
  refine ⟨h19.1,?_⟩
  apply h19.2.imp
  intro Cphase h20
  refine ⟨h20.1,?_⟩
  apply h20.2.imp
  intro sEnt h21
  refine ⟨h21.1,?_⟩
  apply h21.2.imp
  intro ηQuiet h22
  refine ⟨h22.1,h22.2.1,?_⟩
  apply h22.2.2.imp
  intro Cquiet h23
  refine ⟨h23.1,h23.2.1,h23.2.2.1,?_⟩
  apply h23.2.2.2.imp
  intro Rpair h24
  refine ⟨h24.1,h24.2.1,h24.2.2.1,?_⟩
  apply h24.2.2.2.imp
  intro δPair h25
  refine ⟨h25.1,h25.2.1,?_⟩
  apply h25.2.2.imp
  intro ηPair h26
  refine ⟨h26.1,h26.2.1,h26.2.2.1,?_⟩
  apply h26.2.2.2.imp
  intro Cpair h27
  refine ⟨h27.1,?_⟩
  apply h27.2.imp
  intro K h28
  refine ⟨h28.1,?_⟩
  apply h28.2.imp
  intro a h29
  refine ⟨h29.1,?_⟩
  apply h29.2.imp
  intro u h30
  apply h30.imp
  intro C₀ h31
  refine ⟨h31.1,h31.2.1,?_⟩
  apply h31.2.2.imp
  intro Cstar h32
  refine ⟨h32.1,?_⟩
  apply h32.2.imp
  intro Ltop h33
  refine ⟨h33.1,h33.2.1,h33.2.2.1,?_⟩
  apply h33.2.2.2.imp
  intro Cr h34
  refine ⟨h34.1,?_⟩
  apply h34.2.imp
  intro Ccoef h35
  refine ⟨h35.1,?_⟩
  intro Lrequest
  apply (h35.2 Lrequest).imp
  intro L hLData
  have hNumeric:=hLData.2.1
  have hFamilies:=hLData.2.2.2.2.2.2.2.2.2
  refine ⟨hLData.1,hNumeric,hLData.2.2.1,hLData.2.2.2.1,hLData.2.2.2.2.1,
    hLData.2.2.2.2.2.1,hLData.2.2.2.2.2.2.1,hLData.2.2.2.2.2.2.2.1,
    hLData.2.2.2.2.2.2.2.2.1,?_⟩
  intro N
  apply (hFamilies N).imp
  intro eQ hQ
  apply hQ.imp
  intro pquiet hQData
  have hQuiet:=hQData.1
  refine ⟨hQuiet,?_⟩
  apply hQData.2.imp
  intro eT hFam
  have hOld:=hFam.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNew:=strengthen_fine_sharp_patch hq hδ hδmax hrn degrees
    hNumeric hQuiet hFam.1.2.1 hOld
  exact ⟨hFam,hNew⟩

end EulerLean.Patch.HierarchyQuietSelectedAlignedMeanC1

/-! Callable actual impulse API. The entire7855 predecessor remains above.
The original physical inputs produce the sharp patch and true offset jet;
no desired differential inequality, new family or attained level is assumed. -/
namespace EulerLean.Patch.ReceiverActualImpulseRow
open Set Filter MeasureTheory Euler Vortex ConfigurationField FullChartSmooth
open TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic CanonicalSpatialRescaling
open SourceNormalizationJetsC1 HierarchyNormalizedRemoteSplit SourceOffsetProjection
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonLowerJetsC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyQuietSelectedScaledPhaseC1
open HierarchyMatchedLowerMeanBallDerivativesC1 HierarchyMatchedLowerCenteredFieldC1
open HierarchyQuietSelectedLowerShapeC1 HierarchyQuietSelectedAngularPatchC1
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedAlignedMeanC1
open SelectedFineUpperOffsetAffineHelper WeightedWienerSpace CircularMultiplier
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem sharp_patch_from_original
    {q L B δ rn ap Cquiet ε ηQuiet:ℝ} {N:ℕ} {p:Parameters q L B N}
    {u:ℝ→VortexState} {hq₁:1<q}
    {eQ:∀p:Parameters q L B N,LagrangianEulerEvolution q hq₁ (QuietHierarchyEulerParameterFamily.initial q L B p)}
    {eT:∀ψ:ℝ,LagrangianEulerEvolution q hq₁ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (hq:3≤q) (hδ:0<δ) (hδmax:δ≤1/64) (hrn:0<rn) (degrees:Finset ℕ)
    (hNumeric:QuietNumericalData q L B ε δ rn ηQuiet (2*Cquiet) degrees)
    (hQuiet:QuietData q L B δ rn Cquiet N eQ p)
    (hTagT:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT):
  ∀ψ:ℝ,∀n:Fin (N+1),(n:ℕ)<N→∀T:ℝ,0<T→T≤1→
    let Ω:=fun (h:Fin 2)=>if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ:=fun (h:Fin 2)=>if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity ((eT ψ).vorticity t))
    let Z:=TransportedCanonicalReference.reference 1 ((eT ψ).vorticity)
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ 1 k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→CenteredChart.axesCLM (fun i=>center (density (Scales.d q L k) 1 (μ 1 k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k:ℕ,k≤n→core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ 1 k) i t-centers (μ 1 k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,(n:ℕ)<k→core k t≤Scales.d q L k*(ap/64))→
    SelectedSharpFinePatchData q L rn T n N Ω μ:= by
  exact HierarchyQuietSelectedAlignedMeanC1.selected_sharp_patch_query hq hδ hδmax hrn degrees hNumeric hQuiet hTagT

/-- Literal current lower, upper and sharp averaging prices. -/
def budget (q L t tinObs sObs κ Λ Cy Cevt : ℝ) (n N : ℕ)
    (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ) : ℝ :=
  let τ := Scales.tau q L n
  let p := Scales.positionRatio q L n
  let age := t/τ
  let xi := p⁻¹ • ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time tinObs τ sObs)).2.2-
    (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time tinObs τ sObs)).2.2)
  let A := τ*Scales.h L^Scales.beta q
  let B := Cevt*p^2
  let E := coordinateMaximum q L κ Λ μ n Φ G t
  let Q := HierarchyNthSourceGradientClock.shapeDifference q L n (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
  let b := fun h j i => center (μ h j i t)
  let c := fun h j => Vortex.centroid (b h j 0) (b h j 1) (b h j 2) (b h j 3)
  let omega := fun h j => ClusterEnergy.vorticity (fun i => Scales.Gamma q L j*strength i) (μ h j · t)
  let impulse := fun h j => ∫ x : Plane,omega h j x • x
  let cost := fun h j => ‖GeneralPairs.d₁ (b h j)‖*(‖GeneralPairs.m₁ (b h j)-c h j‖+‖GeneralPairs.d₁ (b h j)‖)+
    ‖GeneralPairs.d₂ (b h j)‖*(‖GeneralPairs.m₂ (b h j)-c h j‖+‖GeneralPairs.d₂ (b h j)‖)+
    ∑ i : Fin 4,variance (μ h j i t)
  let J := Finset.Ico (n+1) (N+1)
  let M1 := fun h => 16*(τ/(Scales.R L n)^3)*(∑ j∈J,‖impulse h j‖)+
    96*(τ/(Scales.R L n)^4)*(∑ j∈J,Scales.Gamma q L j*cost h j)
  let M2 := fun h => 96*(τ/(Scales.R L n)^3)*(∑ j∈J,‖impulse h j‖)+
    768*(τ/(Scales.R L n)^4)*(∑ j∈J,Scales.Gamma q L j*cost h j)
  (32*A*‖xi‖+135168*A*(5+4*Cy)*E*B*age+512*A*Q+(368640+12288*Cy)*A*E)+
    (M1 1*‖xi‖+(M1 0+M1 1)*B*age+8*(M2 0+M2 1))+
    128*p^2*(Scales.eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)

/-- The original produced packets give the SAME actual normalized impulse
vector jet and right norm slope, with literal current moment and variance prices. -/
theorem at_query {q L δ rn T t tinObs sObs κ Λ τStar Cproj Cy Cphase Ccompare Cscaled Cevt : ℝ} {n N : ℕ}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hCy : 0 ≤ Cy)
    (Ω : Fin 2 → ℝ → Plane → ℝ) (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ) (G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ)
    (hJets : ActualParameterJetsData q L T n N Ω μ Φ)
    (hMean : MeanBallDerivativeData q L T κ Λ τStar strength μ n G)
    (hCentered : CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G)
    (hActual : ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G)
    (hEta : ∀ j : Fin n,Scales.eta q L j ≤ 1) (ht : t ∈ Ioo (0:ℝ) T)
    (hClock : ∀ j : Fin n,t/Scales.tau q L j ≤ τStar)
    (hBox : ∀ h,(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).1 ∈ smallSaddleBox)
    (hOff : ∀ h,‖(actualParameters q L (μ h) n (Φ (Fin.last n) h) t).2.2‖ ≤ 1/16)
    (hAxes : ∀ h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (hScaled : ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)))
    (Z : Fin 2 → Plane) (hUpper : FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)))
    (hSharp : SelectedSharpFinePatchData q L rn T n N Ω μ)
    (hObs : time tinObs (Scales.tau q L n) sObs=t) :
    ActualParameterJetsData q L T n N Ω μ Φ ∧
    MeanBallDerivativeData q L T κ Λ τStar strength μ n G ∧
    CenteredLowerFieldData q L T κ Λ τStar Cproj strength μ n G ∧
    ActualCoordinateData q L T κ Λ τStar Cy Cphase Ccompare μ n Φ G ∧
    ScaledQueryData q L 0 (T/Scales.tau q L n) Cscaled Cevt n μ (Φ (Fin.last n)) ∧
    FineUpperOffsetData q L δ n (fun _=>N) μ t Z (Φ (Fin.last n)) ∧
    SelectedSharpFinePatchData q L rn T n N Ω μ ∧
    let xi := fun s => (Scales.positionRatio q L n)⁻¹ •
      ((actualParameters q L (μ 1) n (Φ (Fin.last n) 1) (time tinObs (Scales.tau q L n) s)).2.2-
       (actualParameters q L (μ 0) n (Φ (Fin.last n) 0) (time tinObs (Scales.tau q L n) s)).2.2)
    ∃ v : Plane, HasDerivAt xi v sObs ∧ deriv xi sObs=v ∧
      ‖v‖ ≤ budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G ∧
      ∀ ε > 0,∀ᶠ h : ℝ in 𝓝[>] 0,(‖xi (sObs+h)‖-‖xi sObs‖)/h <
        budget q L t tinObs sObs κ Λ Cy Cevt n N μ Φ G+ε := by
  obtain ⟨_,_,_,_,_,_,_,_,hLower⟩ := SelectedFineLowerOffsetAffineHelper.native_lower_xi_paid_at
    hq hL hScale hCy μ Φ G hMean hCentered hActual hEta t (Ioo_subset_Icc_self ht) hClock hBox hOff hAxes hScaled
  have hs : t/Scales.tau q L n ∈ Icc (0:ℝ) (T/Scales.tau q L n) :=
    ⟨div_nonneg ht.1.le (Scales.tau_pos q L n).le,(div_le_div_iff_of_pos_right (Scales.tau_pos q L n)).mpr ht.2.le⟩
  obtain ⟨_,_,hUpperXi⟩ := SelectedFineUpperOffsetAffineHelper.fine_upper_xi_from_actual μ Z (Φ (Fin.last n)) hUpper hs hScaled
  obtain ⟨_,_,_,hFields⟩ := SelectedFineXiFieldRateHelper.fine_xi_fields_at Ω μ Φ G hJets hLower hUpperXi ht hObs
  have hXi := hFields.1.1.2.2.1
  refine ⟨hJets,hMean,hCentered,hActual,hScaled,hUpper,hSharp,_,hXi,hXi.deriv,?_,?_⟩
  · rw [←hXi.deriv]
    apply hFields.2.1.trans
    dsimp only [budget]
    exact add_le_add le_rfl (hSharp t ht)
  · intro ε hε
    filter_upwards [hFields.2.2 ε hε] with h hh
    apply hh.trans_le
    apply add_le_add _ (le_refl ε)
    dsimp only [budget]
    exact add_le_add le_rfl (hSharp t ht)

end EulerLean.Patch.ReceiverActualImpulseRow


/-! Callable applications of already proved same-history center and fine
upper-offset results. Original guards, constants, clocks and output packets
are kept literally; no new selected family or conclusion is supplied. -/
namespace EulerLean.Patch.SelectedActualAlignedMeanWeightedPaymentHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open WeightedWienerSpace CircularMultiplier HierarchyQuietSelectedLowerCoordinateC1
open HierarchyQuietSelectedCoarseComparisonC1 HierarchyMatchedLowerAlignedCenterC1 ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem aligned_mean_observed_slope_from_packets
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
      inverseTuple (actualParameters q L (μ h) n (Φ (Fin.last n) h) t))
    (tinObs sObs:ℝ)
    (hObs:SourceNormalizationJetsC1.time tinObs (Scales.tau q L n) sObs=t):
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
    (AlignedCenterData cGap q L T κ Λ R M C (1/2) τStar Cp N strength μ n G ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*DeltaN+4*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ‖deriv (fun s=>r (τn*s)) (t/τn)‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1) ∧
    HasDerivAt (fun z=>r (SourceNormalizationJetsC1.time tinObs τn z))
      (deriv (fun s=>r (τn*s)) (t/τn)) sObs ∧
    ‖deriv (fun z=>r (SourceNormalizationJetsC1.time tinObs τn z)) sObs‖≤
      (Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1 ∧
    ∀ε>0,∀ᶠh:ℝ in 𝓝[>] 0,
      (‖r (SourceNormalizationJetsC1.time tinObs τn (sObs+h))‖-
        ‖r (SourceNormalizationJetsC1.time tinObs τn sObs)‖)/h<
      ((Pk+(7072+204*Cy+270336*(5+4*Cy))*An)*En+(C/4)*pkRatio*η^4*Hk+
      (Scales.d q L n/Rk)*(8*‖(pn 1).2.2-(pn 0).2.2‖+64*‖(pn 0).2.2‖*Qfine+Cgap*(Scales.eta q L n)^2*Vn)+
      (10*pnRatio^3+256*An*pnRatio^2)*Qfine+480*(Scales.eta q L n)^2*Vn+
      tailBudget 0+tailBudget 1)+ε:=by
  exact actual_aligned_mean_observed_slope_at hq hL hScale hCy hM hC hCp hη N μ Φ G
    hAligned hActual hPaid k t ht hClock hBoxK hOffK hAxesK hBoxN hOffN hAxesN tinObs sObs hObs

end EulerLean.Patch.SelectedActualAlignedMeanWeightedPaymentHelper

namespace EulerLean.Patch.SelectedFineUpperOffsetAffineHelper
open Set Filter MeasureTheory Euler Vortex FullChartSmooth CorrectedEnergyStatic CanonicalSpatialRescaling
open ConfigurationField SourceOffsetProjection KernelGradient KernelSecondOperator
open HierarchyQuietSelectedLowerCoordinateC1 ClusterCorrectedTransport SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem fine_upper_offset_from_original {q L δ:ℝ}(hL:Real.log 8≤L)
    (hδ:0≤δ)(hδmax:δ≤1/64)(n:ℕ)(N:Fin 2→ℕ)(hnN:∀h,n≤N h)
    (H:Fin 2→ℝ)(Ω:Fin 2→ℝ→Plane→ℝ)(X Y:Fin 2→ℝ→Plane→Plane)
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h) (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h j,j≤N h→∀i,Flow.ExactTransportOn (H h) (μ h j i) (μ₀ h j i) (X h))
    (h1:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) 1 volume)
    (hTop:∀h j,j≤N h→∀i,MemLp (μ₀ h j i) ⊤ volume)
    (hpos:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ h j i x)
    (hmass:∀h j,j≤N h→∀i,(∫x:Plane,μ₀ h j i x)=1)
    (t:ℝ)(ht:∀h,t∈Icc (0:ℝ) (H h))(Z:Fin 2→Plane)
    (hcarrier:∀h j,j≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ h j i t x=0)
    (hSize:2*Scales.d q L n≤δ*Scales.R L n)(Φ:Fin 2→ℝ→ℝ)
    (hBox:∀h,(actualParameters q L (μ h) n (Φ h) t).1∈smallSaddleBox)
    (hOff:∀h,‖(actualParameters q L (μ h) n (Φ h) t).2.2‖≤1/16)
    (hAxes:∀h,CenteredChart.axesCLM (fun i=>center (density (Scales.d q L n) 1 (μ h n i t)))=
      inverseTuple (actualParameters q L (μ h) n (Φ h) t)):
    FineUpperOffsetData q L δ n N μ t Z Φ:=by
  exact fine_upper_offset_at hL hδ hδmax n N hnN H Ω X Y hflow μ μ₀ htr h1 hTop hpos hmass
    t ht Z hcarrier hSize Φ hBox hOff hAxes

end EulerLean.Patch.SelectedFineUpperOffsetAffineHelper
