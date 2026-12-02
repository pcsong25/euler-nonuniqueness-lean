import EulerLean.Patch.HierarchyAdjacentMeanDisplacementC1
import EulerLean.Patch.HierarchySourceInitialMidpoint
import EulerLean.Foundation.ACTimeScaling
import EulerLean.Euler.RestartedIntervalFlow
import EulerLean.Vortex.ExitMap
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Actual adjacent line and radial freezing in the native clock

Source printed56. The original transported balanced disks determine the
physical-zero adjacent mean difference before normalization. ONE existing
actual mean-displacement estimate retains its original reference/horizon,
all original tag moments and stops. The normalized interval starts at
-tin/tau, so no stage entry is substituted for the physical-zero anchor.
Radial freezing requires an explicit late scalar smallness guard only.
No phase path, crossing, forcing, desired speed or moment law is input.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAdjacentMeanNormalizedLineC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

/-- Primary scalar MVT on the honest positive half-line. -/
theorem inverse_four_difference {a:ℝ} (ha:1/2≤a):
    |a^(-4:ℤ)-1|≤128*|a-1|:=by
  let f:=fun x:ℝ=>x^(-4:ℤ)
  have hJ (x:ℝ) (hx:x∈Ici (1/2:ℝ)):
      HasDerivAt f ((-4:ℝ)*x^(-5:ℤ)) x:=by
    simpa only [Int.cast_neg,Int.cast_ofNat,show (-4:ℤ)-1=-5 from rfl] using
      hasDerivAt_zpow (-4) x (Or.inl (ne_of_gt (by exact lt_of_lt_of_le (by norm_num) hx)))
  have hB (x:ℝ) (hx:x∈Ici (1/2:ℝ)):‖deriv f x‖≤128:=by
    have hxpos:0<x:=by exact lt_of_lt_of_le (by norm_num) hx
    rw [(hJ x hx).deriv,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (zpow_nonneg hxpos.le _)]
    norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤4),zpow_neg,zpow_natCast]
    have hh:(1/2:ℝ)^5≤x^5:=pow_le_pow_left₀ (by norm_num) hx 5
    have hb:4/x^5≤128:=(div_le_iff₀ (pow_pos hxpos 5)).mpr (by
      calc
        (4:ℝ)=128*(1/2:ℝ)^5:=by norm_num
        _≤128*x^5:=mul_le_mul_of_nonneg_left hh (by norm_num))
    convert! hb using 1
  have hh:=(convex_Ici (1/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx=>(hJ x hx).differentiableAt) hB (show (1:ℝ)∈Ici (1/2:ℝ) by norm_num) ha
  simpa only [f,one_zpow,Real.norm_eq_abs] using hh

theorem inverse_four_jet {f:ℝ→Plane}{fp:Plane}{s:ℝ}
    (hf:HasDerivAt f fp s) (hhalf:1/2≤‖f s‖):
    HasDerivAt (fun t=>‖f t‖^(-4:ℤ)) (-4*inner ℝ (f s) fp/‖f s‖^6) s ∧
    ‖-4*inner ℝ (f s) fp/‖f s‖^6‖≤128*‖fp‖:=by
  have hn:‖f s‖≠0:=ne_of_gt (lt_of_lt_of_le (by norm_num) hhalf)
  have hh:=((hf.norm_sq).pow 2).inv (pow_ne_zero 2 (pow_ne_zero 2 hn))
  have hFun:(fun t=>‖f t‖^(-4:ℤ))=(fun t=>((‖f t‖^2)^2)⁻¹):=by
    funext t
    change (‖f t‖^4)⁻¹=((‖f t‖^2)^2)⁻¹
    norm_num only [←pow_mul]
  have hD:-(2*(‖f s‖^2)^(2-1)*(2*inner ℝ (f s) fp))/((‖f s‖^2)^2)^2=
      -4*inner ℝ (f s) fp/‖f s‖^6:=by
    field_simp [hn]
    ring
  have hJet:HasDerivAt (fun t=>‖f t‖^(-4:ℤ)) (-4*inner ℝ (f s) fp/‖f s‖^6) s:=by
    rw [hFun]
    change HasDerivAt (fun t=>((‖f t‖^2)^2)⁻¹)
      (-(2*(‖f s‖^2)^(2-1)*(2*inner ℝ (f s) fp))/((‖f s‖^2)^2)^2) s at hh
    rw [hD] at hh
    exact hh
  refine ⟨hJet,?_⟩
  rw [norm_div,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
  norm_num only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  have hp:(1/2:ℝ)^5≤‖f s‖^5:=pow_le_pow_left₀ (by norm_num) hhalf 5
  have hc:4/‖f s‖^5≤128:=(div_le_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num) hhalf) 5)).mpr
    (by calc
      (4:ℝ)=128*(1/2:ℝ)^5:=by norm_num
      _≤128*‖f s‖^5:=mul_le_mul_of_nonneg_left hp (by norm_num))
  calc
    _≤(4*(‖f s‖*‖fp‖))/‖f s‖^6:=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
        (pow_nonneg (norm_nonneg _) 6)
    _=(4/‖f s‖^5)*‖fp‖:=by field_simp
    _≤128*‖fp‖:=mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-- Transparent OUTPUT on the entire original physical-zero time interval. -/
def NormalizedData (q L tin S Cline:ℝ) (n:ℕ) (g gr:ℝ→Plane):Prop:=
  let gap:=Scales.R L n-Scales.R L (n+1)
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let z:=fun s=>gap⁻¹ • g (tin+τ*s)
  let zr:=fun s=>(τ/gap) • gr (tin+τ*s)
  let Cz:=2*Cline
  let A:=τ*Scales.h L^Scales.beta q+Scales.positionRatio q L n
  let Dact:=fun s=>‖g (tin+τ*s)‖/Scales.d q L n
  0<gap ∧ g 0=(gap:Plane) ∧ z (-s0)=1 ∧
  AbsolutelyContinuousOnInterval z (-s0) S ∧ ContinuousOn z (Icc (-s0) S) ∧
  ContinuousOn zr (Icc (-s0) S) ∧
  (∀s∈Ioo (-s0) S,HasDerivAt z (zr s) s ∧ ‖zr s‖≤Cz*A) ∧
  (∀s∈Icc (-s0) S,‖z s-1‖≤Cz*(s0+s)*A) ∧
  (Cz*(s0+S)*A≤1/2→
    (∀s∈Icc (-s0) S,1/2≤‖z s‖ ∧
      ‖Vortex.ExitMap.normalized (z s)-1‖≤4*‖z s-1‖ ∧
      0<Dact s ∧ (Scales.D q L n/Dact s)^4=‖z s‖^(-4:ℤ) ∧
      |‖z s‖^(-4:ℤ)-1|≤128*‖z s-1‖) ∧
    ∀s∈Ioo (-s0) S,
      HasDerivAt (fun v=>‖z v‖^(-4:ℤ)) (-4*inner ℝ (z s) (zr s)/‖z s‖^6) s ∧
      ‖-4*inner ℝ (z s) (zr s)/‖z s‖^6‖≤128*‖zr s‖)


private theorem normalized_from_original {T q L tin S Cline:ℝ} {n:ℕ}
    (hT:0<T) (hL:Real.log 8≤L) (hC:0<Cline) (htin:0≤tin) (hS:0≤S)
    (hEnd:tin+Scales.tau q L n*S≤T) (g gr:ℝ→Plane)
    (hg0:g 0=((Scales.R L n-Scales.R L (n+1):ℝ):Plane))
    (hgAC:AbsolutelyContinuousOnInterval g 0 T) (hgrC:ContinuousOn gr (Icc 0 T))
    (hgJet:∀t∈Ioo (0:ℝ) T,HasDerivAt g (gr t) t ∧
      ‖gr t‖≤Cline*
        (Scales.Gamma q L n/Scales.d q L n+Scales.h L^Scales.beta q*Scales.R L n))
    (hgDrift:∀t∈Icc (0:ℝ) T,‖g t-g 0‖≤Cline*
      (Scales.Gamma q L n/Scales.d q L n+Scales.h L^Scales.beta q*Scales.R L n)*t):
    NormalizedData q L tin S Cline n g gr:=by
  let v:=Scales.Gamma q L n/Scales.d q L n
  let gap:=Scales.R L n-Scales.R L (n+1)
  let τ:=Scales.tau q L n
  let s0:=tin/τ
  let z:=fun s=>gap⁻¹ • g (tin+τ*s)
  let zr:=fun s=>(τ/gap) • gr (tin+τ*s)
  let Cz:=2*Cline
  let A:=τ*Scales.h L^Scales.beta q+Scales.positionRatio q L n
  let Dact:=fun s=>‖g (tin+τ*s)‖/Scales.d q L n
  have hR:=Scales.R_pos L n
  have hFine:Scales.R L (n+1)≤Scales.R L n/8:=
    StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self n)
  have hGapHalf:Scales.R L n/2≤gap:=by
    have hf:Scales.R L (n+1)≤Scales.R L n/2:=hFine.trans
      (div_le_div_of_nonneg_left hR.le (by norm_num) (by norm_num : (2:ℝ)≤8))
    exact (le_sub_iff_add_le).mpr ((add_le_add le_rfl hf).trans_eq (add_halves _))
  have hGap:0<gap:=(half_pos hR).trans_le hGapHalf
  have hτ:0<τ:=Scales.tau_pos q L n
  have hd:0<Scales.d q L n:=Scales.d_pos q L n
  have hCz:0<Cz:=mul_pos (by norm_num) hC
  have hA:0≤A:=add_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) (Scales.positionRatio_pos q L n).le
  have hStart:tin+τ*(-s0)=0:=by
    change tin+τ*(-(tin/τ))=0
    rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
  have hS0:0≤s0:=div_nonneg htin hτ.le
  have hTimes (s:ℝ) (hs:s∈Icc (-s0) S):tin+τ*s∈Icc (0:ℝ) T:=by
    constructor
    · calc
        0=tin+τ*(-s0):=hStart.symm
        _≤tin+τ*s:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.1 hτ.le)
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd
  have hTimesO (s:ℝ) (hs:s∈Ioo (-s0) S):tin+τ*s∈Ioo (0:ℝ) T:=by
    constructor
    · calc
        0=tin+τ*(-s0):=hStart.symm
        _<tin+τ*s:=add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.1 hτ)
    · exact (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs.2 hτ)).trans_le hEnd
  have hStartValue:z (-s0)=1:=by
    dsimp only [z]
    rw [hStart,hg0]
    simp only [Complex.real_smul,Complex.ofReal_inv]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hGap.ne')
  have hCoeff:τ*Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)/gap≤Cz*A:=by
    have he:τ*v=Scales.d q L n:=by
      dsimp only [τ,v,Scales.tau]
      field_simp [(Scales.Gamma_pos q L n).ne',hd.ne']
    have hh:Cline*(Scales.d q L n+τ*Scales.h L^Scales.beta q*Scales.R L n)/gap≤
        Cline*(Scales.d q L n+τ*Scales.h L^Scales.beta q*Scales.R L n)/(Scales.R L n/2):=
      div_le_div_of_nonneg_left (mul_nonneg hC.le (add_nonneg hd.le (mul_nonneg (mul_nonneg hτ.le (Real.rpow_pos_of_pos (Scales.h_pos L) _).le) hR.le))) (half_pos hR) hGapHalf
    calc
      _=Cline*(Scales.d q L n+τ*Scales.h L^Scales.beta q*Scales.R L n)/gap:=by
        rw [←he]
        simp only [mul_add]
        ac_rfl
      _≤_:=hh
      _=Cz*A:=by
        change (Cline*(Scales.d q L n+τ*Scales.h L^Scales.beta q*Scales.R L n))/(Scales.R L n/2)=
          (2*Cline)*(τ*Scales.h L^Scales.beta q+Scales.d q L n/Scales.R L n)
        rw [div_div_eq_mul_div,mul_right_comm Cline _ 2,mul_div_assoc,add_div,
          mul_div_cancel_right₀ _ hR.ne']
        ac_rfl
  have hGend:0≤tin+τ*S:=add_nonneg htin (mul_nonneg hτ.le hS)
  have hPre:AbsolutelyContinuousOnInterval g 0 (tin+τ*S):=hgAC.mono (by
    rw [uIcc_of_le hGend,uIcc_of_le hT.le]
    exact Icc_subset_Icc le_rfl hEnd)
  have hShift:AbsolutelyContinuousOnInterval (fun u=>g (tin+u)) (-tin) (τ*S):=by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_neg_cancel] using hPre
  have hAC:AbsolutelyContinuousOnInterval z (-s0) S:=by
    have hTime:AbsolutelyContinuousOnInterval (fun s=>g (tin+τ*s)) (-s0) S:=by
      apply ACTimeScaling.precomp_positive_mul (f:=fun u=>g (tin+u)) (a:=-s0) (b:=S) hτ
      have he:τ*(-s0)=-tin:=by
        change τ*(-(tin/τ))=-tin
        rw [mul_neg,mul_div_cancel₀ _ hτ.ne']
      simpa only [he] using hShift
    exact hTime.const_smul gap⁻¹
  have hCont:ContinuousOn z (Icc (-s0) S):=by
    simpa only [uIcc_of_le (le_trans (neg_nonpos.mpr hS0) hS)] using hAC.continuousOn
  have hRateCont:ContinuousOn zr (Icc (-s0) S):=by
    exact (hgrC.comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn hTimes).const_smul (τ/gap)
  have hJet (s:ℝ) (hs:s∈Ioo (-s0) S):HasDerivAt z (zr s) s:=by
    have hh:=((hgJet _ (hTimesO s hs)).1.scomp s
      (((hasDerivAt_id s).const_mul τ).const_add tin)).const_smul gap⁻¹
    convert! hh using 1
    simp only [zr,smul_smul,div_eq_mul_inv,mul_comm,one_mul]
  have hRate (s:ℝ) (hs:s∈Ioo (-s0) S):‖zr s‖≤Cz*A:=by
    dsimp only [zr]
    rw [norm_smul,Real.norm_of_nonneg (div_pos hτ hGap).le]
    calc
      _≤(τ/gap)*(Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)):=
        mul_le_mul_of_nonneg_left (hgJet _ (hTimesO s hs)).2 (div_pos hτ hGap).le
      _≤Cz*A:=by simpa only [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hCoeff
  have hDrift (s:ℝ) (hs:s∈Icc (-s0) S):‖z s-1‖≤Cz*(s0+s)*A:=by
    have ht:=hTimes s hs
    have he:z s-1=gap⁻¹ • (g (tin+τ*s)-g 0):=by
      rw [smul_sub,hg0]
      dsimp only [z]
      congr 1
      simp only [Complex.real_smul,Complex.ofReal_inv]
      exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hGap.ne')).symm
    rw [he,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hGap).le]
    calc
      _≤gap⁻¹*(Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)*(tin+τ*s)):=
        mul_le_mul_of_nonneg_left (hgDrift _ ht) (inv_pos.mpr hGap).le
      _=(τ*Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)/gap)*(s0+s):=by
        have he:tin+τ*s=τ*(s0+s):=by rw [mul_add];change tin+τ*s=τ*(tin/τ)+τ*s;rw [mul_div_cancel₀ _ hτ.ne']
        rw [he,div_eq_mul_inv]
        ac_rfl
      _≤(Cz*A)*(s0+s):=mul_le_mul_of_nonneg_right hCoeff (by simpa only [add_neg_cancel] using (add_le_add (le_refl s0) hs.1))
      _=Cz*(s0+s)*A:=mul_right_comm _ _ _
  have hLate:Cz*(s0+S)*A≤1/2→
      (∀s∈Icc (-s0) S,1/2≤‖z s‖ ∧
        ‖Vortex.ExitMap.normalized (z s)-1‖≤4*‖z s-1‖ ∧ 0<Dact s ∧
        (Scales.D q L n/Dact s)^4=‖z s‖^(-4:ℤ) ∧
        |‖z s‖^(-4:ℤ)-1|≤128*‖z s-1‖) ∧
      ∀s∈Ioo (-s0) S,
        HasDerivAt (fun v=>‖z v‖^(-4:ℤ)) (-4*inner ℝ (z s) (zr s)/‖z s‖^6) s ∧
        ‖-4*inner ℝ (z s) (zr s)/‖z s‖^6‖≤128*‖zr s‖:=by
    intro hSmall
    have hHalf (s:ℝ) (hs:s∈Icc (-s0) S):1/2≤‖z s‖:=by
      have hMono:Cz*(s0+s)*A≤Cz*(s0+S)*A:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs.2) hCz.le) hA
      have hh:‖z s-1‖≤1/2:=(hDrift s hs).trans (hMono.trans hSmall)
      have ht:=norm_sub_norm_le (1:Plane) (z s)
      rw [norm_one,norm_sub_rev] at ht
      calc
        (1/2:ℝ)=1-1/2:=by norm_num
        _≤1-‖z s-1‖:=sub_le_sub_left hh 1
        _≤‖z s‖:=sub_le_comm.mp ht
    refine ⟨?_,fun s hs=>inverse_four_jet (hJet s hs) (hHalf s (Ioo_subset_Icc_self hs))⟩
    intro s hs
    have hnz:0<‖z s‖:=lt_of_lt_of_le (by norm_num) (hHalf s hs)
    have hg:‖g (tin+τ*s)‖=gap*‖z s‖:=by
      dsimp only [z]
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hGap).le]
      field_simp
    have hDir:=Vortex.ExitMap.normalized_comparison (hHalf s hs)
      (show (1/2:ℝ)≤‖(1:Plane)‖ by norm_num)
    have hRat:(Scales.D q L n/Dact s)^4=‖z s‖^(-4:ℤ):=by
      dsimp only [Scales.D,Dact]
      rw [hg]
      simp only [zpow_neg]
      field_simp
      rfl
    refine ⟨hHalf s hs,?_,div_pos (by rw [hg];exact mul_pos hGap hnz) hd,hRat,?_⟩
    · simpa only [Vortex.ExitMap.normalized,norm_one,Complex.ofReal_one,div_one] using hDir
    · exact (inverse_four_difference (hHalf s hs)).trans
        (mul_le_mul_of_nonneg_left (by simpa only [norm_one] using abs_norm_sub_norm_le (z s) (1:Plane)) (by norm_num))
  exact ⟨hGap,hg0,hStartValue,hAC,hCont,hRateCont,fun s hs=>⟨hJet s hs,hRate s hs⟩,hDrift,hLate⟩

theorem bound {H T q L δ cGap : ℝ} (hT : 0<T) (hTH : T≤H)
    (hq : 3≤q) (hL : Real.log 8≤L)
    (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hc : 0<cGap)
    (hMargin : Scales.h L/4≤δ) {n N : ℕ} (hnN : n+1≤N)
    (ε : Fin 4→ℝ) (hε : ∀i,|ε i|=1)
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H
      (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn H Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀j≤N,∀i,Flow.ExactTransportOn H (μ j i) (μ₀ j i) X)
    (hInit : Ω₀=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀j≤N,∀i,MemLp (μ₀ j i) 1 volume)
    (hTop : ∀j≤N,∀i,MemLp (μ₀ j i) ⊤ volume)
    (hpos : ∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ j i y)
    (hmass : ∀j≤N,∀i,(∫y:Plane,μ₀ j i y)=1)
    (hCS : ∀j≤N,∀i,HasCompactSupport (μ₀ j i))
    (hμ : ∀j≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ j i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (hcarrier : ∀t∈Icc (0:ℝ) T,∀j≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportedCanonicalReference.reference H Ω t+(Scales.R L j:Plane))
        (δ*Scales.R L j)→μ j i t y=0)
    (σ : ℝ→ℕ→ℝ)
    (hσ : ∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),cGap≤σ t k ∧ σ t k≤1)
    (hsep : ∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),∀i:Fin 4,∀j∈Finset.univ.erase i,
      σ t k*Scales.d q L k≤‖centroid (μ k i) t-centroid (μ k j) t‖)
    (hCore : ∀t∈Icc (0:ℝ) T,∀k∈Icc n (n+1),∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ k i) t) (σ t k*Scales.d q L k/32)→μ k i t y=0)
    (v0:ℕ→Fin 4→Plane)
    (hBalanced:∀k∈Icc n (n+1),(∑i:Fin 4,v0 k i)=0)
    (hDisk:∀k∈Icc n (n+1),∀i,μ₀ k i=ᵐ[volume]
      InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i))
    (tin S:ℝ) (htin:0≤tin) (hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤T) :
    let u:=fun t=>canonicalVelocity (Ω t)
    let Z:=TransportedCanonicalReference.reference H Ω
    let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
    let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) u t
    let Kspeed:=256/cGap^2+8/cGap
    let v:=Scales.Gamma q L n/Scales.d q L n
    let Cline:=2*Kspeed+272
    let g:=fun t=>c n t-c (n+1) t
    let gr:=fun t=>r n t-r (n+1) t
    ((∀t∈Icc (0:ℝ) T,∀j≤N,∀i,
      MemLp (μ j i t) 1 volume ∧ MemLp (μ j i t) ⊤ volume ∧
      (∀ᵐy∂(volume:Measure Plane),0≤μ j i t y) ∧ (∫y:Plane,μ j i t y)=1 ∧
      Integrable (fun y:Plane=>μ j i t y • y) volume ∧
      centroid (μ j i) t∈Metric.closedBall (Z t+(Scales.R L j:Plane)) (δ*Scales.R L j) ∧
      Integrable (fun y:Plane=>μ j i t y • u t y) volume) ∧
    (∀k∈Icc n (n+1),AbsolutelyContinuousOnInterval (c k) 0 T ∧
      ContinuousOn (r k) (Icc 0 T) ∧ Integrable (r k) ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      ∀t∈Ioo (0:ℝ) T,HasDerivAt (c k) (r k t) t ∧
        ‖r k t-u t (Z t)‖≤136*Scales.h L^Scales.beta q*Scales.R L k+
          Kspeed*(Scales.Gamma q L k/Scales.d q L k)) ∧
    AbsolutelyContinuousOnInterval g 0 T ∧ ContinuousOn gr (Icc 0 T) ∧
    Integrable gr ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
    (∀t∈Ioo (0:ℝ) T,HasDerivAt g (gr t) t ∧
      ‖gr t‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)) ∧
    (∀t∈Icc (0:ℝ) T,g t=g 0+∫s in 0..t,gr s) ∧
    ∀t∈Icc (0:ℝ) T,‖g t-g 0‖≤Cline*(v+Scales.h L^Scales.beta q*Scales.R L n)*t) ∧
    (∀k∈Icc n (n+1),∀i,
      μ k i 0=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i) ∧
      Integrable (fun y:Plane=>μ₀ k i y • y) volume ∧
      Integrable (fun y:Plane=>μ k i 0 y • y) volume ∧
      centroid (μ k i) 0=(Scales.R L k:Plane)+Scales.d q L k • v0 k i) ∧
    NormalizedData q L tin S Cline n g gr :=by
  dsimp only
  classical
  let u:=fun t=>canonicalVelocity (Ω t)
  let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
  let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) u t
  let Kspeed:=256/cGap^2+8/cGap
  let Cline:=2*Kspeed+272
  let v:=Scales.Gamma q L n/Scales.d q L n
  let g:=fun t=>c n t-c (n+1) t
  let gr:=fun t=>r n t-r (n+1) t
  let gap:=Scales.R L n-Scales.R L (n+1)
  have hBase:=HierarchyAdjacentMeanDisplacementC1.bound hT hTH hq hL hScale hδ hδmax hc
    hMargin hnN ε hε hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier σ hσ hsep hCore
  have hBaseKeep:=hBase
  obtain ⟨hMomKeep,hMeanKeep,hgAC,hgrC,hgrI,hgJet,hgFTC,hgDrift⟩:=hBase
  have hn:n∈Icc n (n+1):=⟨le_rfl,Nat.le_succ n⟩
  have hn1:n+1∈Icc n (n+1):=⟨Nat.le_succ n,le_rfl⟩
  have hInitial (k:ℕ) (hk:k∈Icc n (n+1)):=
    HierarchySourceInitialMidpoint.initial_centers (hT.trans_le hTH).le (Scales.a_pos q L k)
      hflow (htr k (hk.2.trans hnN))
      (fun i=>(Scales.R L k:Plane)+Scales.d q L k • v0 k i) (hDisk k hk)
  have hMean0 (k:ℕ) (hk:k∈Icc n (n+1)):c k 0=(Scales.R L k:Plane):=by
    change (4:ℝ)⁻¹ • ∑i:Fin 4,centroid (μ k i) 0=(Scales.R L k:Plane)
    have hCenter (i:Fin 4):centroid (μ k i) 0=(Scales.R L k:Plane)+Scales.d q L k • v0 k i:=
      (hInitial k hk i).2.2.2
    simp_rw [hCenter]
    rw [Finset.sum_add_distrib,←Finset.smul_sum,hBalanced k hk,smul_zero,add_zero]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    norm_num [Complex.real_smul]
    ring
  have hg0:g 0=(gap:Plane):=by
    change c n 0-c (n+1) 0=(gap:Plane)
    rw [hMean0 n hn,hMean0 (n+1) hn1]
    exact (Complex.ofReal_sub (Scales.R L n) (Scales.R L (n+1))).symm
  refine ⟨hBaseKeep,hInitial,?_⟩
  have hC:0<Cline:=by dsimp only [Cline,Kspeed];positivity
  exact normalized_from_original hT hL hC htin hS hEnd g gr hg0 hgAC hgrC hgJet hgDrift

end EulerLean.Patch.HierarchyAdjacentMeanNormalizedLineC1
