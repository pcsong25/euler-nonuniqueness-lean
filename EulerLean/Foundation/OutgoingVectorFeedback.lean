import EulerLean.Foundation.OutgoingMidpointBound

/-!
# Actual first-row feedback substitution for the outgoing comparison

Source PDF42, between(5.6) and(5.7). Genuine AC x,y and the TWO actual
AE derivative inequalities give all weighted integrabilities first.
The proved bounded midpoint row is integrated against D^-4, and the
true triangular feedback bound retains its factor1/3. Actual nonnegative
J3 and the forcing primitive justify every scalar coefficient comparison.

With C1=C*K*exp(C*(1/(2*K^2)+1)), the fixed C2=1+C*(2+C1) yields the
first-row integral inequality with cost(D^-3+M)*x. The cost remains
integrable and time dependent. No midpoint-bound premise, pointwise FTC
for arbitrary L1 forcing, new Gronwall, final growth or PDE law is assumed.
The true first-row AC FTC includes both endpoints and T=0.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.OutgoingVectorFeedback
open Set Filter MeasureTheory
open scoped Topology

theorem bound {x y:ℝ→ℝ} {K C E M T:ℝ}
    (hK:1≤K) (hC:1≤C) (hE:0≤E) (hM:0≤M) (hT:0≤T) (hSmall:M*T≤1)
    (hx:AbsolutelyContinuousOnInterval x 0 T) (hy:AbsolutelyContinuousOnInterval y 0 T)
    (hpos:∀t∈Icc (0:ℝ) T,0≤x t) (hX₀:x 0≤E) (hY₀:0≤y 0 ∧ y 0≤E)
    (hDX:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv x t≤C*(((K+t)^3)⁻¹*x t+((K+t)^4)⁻¹*y t+E*((K+t)^4)⁻¹+M*(1+x t)))
    (hDY:∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
      deriv y t≤C*(x t+E+M*(K+t))+C*(((K+t)^3)⁻¹+M)*y t) :
    let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
    let C₂:=1+C*(2+C₁)
    IntervalIntegrable (fun s=>(((K+s)^3)⁻¹+M)*x s) volume 0 T ∧
      ∀t∈Icc (0:ℝ) T,
        x t≤C₂*(E+M*t)+C₂*(∫s in 0..t,(((K+s)^3)⁻¹+M)*x s) :=by
  dsimp only
  let C₁:=C*K*Real.exp (C*(1/(2*K^2)+1))
  let C₂:=1+C*(2+C₁)
  let w:ℕ→ℝ→ℝ:=fun n s=>((K+s)^n)⁻¹
  let X:ℝ→ℝ:=fun u=>∫s in 0..u,x s
  have hK0:0<K:=lt_of_lt_of_le (by norm_num) hK
  have hC0:0≤C:=zero_le_one.trans hC
  have hC₁:0≤C₁:=mul_nonneg (mul_nonneg hC0 hK0.le) (Real.exp_pos _).le
  have hXC:ContinuousOn x (Icc (0:ℝ) T):=hx.continuousOn.mono Icc_subset_uIcc
  have hYC:ContinuousOn y (Icc (0:ℝ) T):=hy.continuousOn.mono Icc_subset_uIcc
  have hxI:IntervalIntegrable x volume 0 T:=hXC.intervalIntegrable_of_Icc hT
  have hPos:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),0≤x t:=by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hpos t ht
  have hW (n:ℕ):ContinuousOn (w n) (Icc (0:ℝ) T):=
    ((continuousOn_const.add continuousOn_id).pow n).inv₀
      (fun s hs=>pow_ne_zero n (by linarith only [hK0,hs.1]:0<K+s).ne')
  have hWI (n:ℕ):IntervalIntegrable (w n) volume 0 T:=(hW n).intervalIntegrable_of_Icc hT
  have hJ3I:IntervalIntegrable (fun s=>w 3 s*x s) volume 0 T:=
    ((hW 3).mul hXC).intervalIntegrable_of_Icc hT
  have hYWI:IntervalIntegrable (fun s=>w 4 s*y s) volume 0 T:=
    ((hW 4).mul hYC).intervalIntegrable_of_Icc hT
  have hCostI:IntervalIntegrable (fun s=>(w 3 s+M)*x s) volume 0 T:=
    (((hW 3).add continuousOn_const).mul hXC).intervalIntegrable_of_Icc hT
  have hF:IntervalIntegrable (fun s=>C*(w 3 s*x s+w 4 s*y s+E*w 4 s+M*(1+x s))) volume 0 T:=
    (((hJ3I.add hYWI).add ((hWI 4).const_mul E)).add
      ((intervalIntegrable_const.add hxI).const_mul M)).const_mul C
  have hY:=OutgoingMidpointBound.bound hK hC hE hM hT hSmall hxI hPos hy hY₀ hDY
  have hDXclosed:∀ᵐt∂((volume:Measure ℝ).restrict (Icc 0 T)),
      deriv x t≤C*(w 3 t*x t+w 4 t*y t+E*w 4 t+M*(1+x t)):=by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hDX
  refine ⟨hCostI,?_⟩
  intro t ht
  have hsub:uIcc 0 t⊆uIcc (0:ℝ) T:=by
    simpa only [uIcc_of_le ht.1,uIcc_of_le hT] using Icc_subset_Icc le_rfl ht.2
  have hPosSmall:∀ᵐs∂((volume:Measure ℝ).restrict (Icc 0 t)),0≤x s:=
    hPos.filter_mono (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  let J:ℝ:=∫s in 0..t,w 3 s*x s
  let I:ℝ:=∫s in 0..t,x s
  let b:ℝ:=1/(2*K^2)
  have hI:0≤I:=intervalIntegral.integral_nonneg_of_ae_restrict ht.1 hPosSmall
  have hJ:0≤J:=by
    apply intervalIntegral.integral_nonneg_of_ae_restrict ht.1
    filter_upwards [hPosSmall,ae_restrict_mem measurableSet_Icc] with s hs hst
    have hs0:0≤s:=hst.1
    exact mul_nonneg (by dsimp only [w];positivity) hs
  have hb:b≤1:=by
    have hKsq:1≤K^2:=by nlinarith only [sq_nonneg (K-1),hK]
    apply (div_le_iff₀ (by positivity : 0<2*K^2)).mpr
    nlinarith only [hKsq]
  have hFB:=OutgoingFeedbackDecayIntegrals.feedback hK ht.1
  have hLast:(∫s in 0..t,w 4 s*(s+s^2))≤t*b:=by
    simpa only [b,div_eq_mul_inv,one_mul] using hFB.2.2.2
  have hN:=OutgoingTriangularFeedback.bound hK0 ht.1 (hxI.mono_set hsub) hPosSmall
  have hXAC:AbsolutelyContinuousOnInterval X 0 T:=hxI.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hMajorC:ContinuousOn (fun s=>C₁*(E*(1+s)+X s+M*(s+s^2))) (Icc (0:ℝ) T):=
    (((continuousOn_const.add continuousOn_id).const_mul E).add
      (hXAC.continuousOn.mono Icc_subset_uIcc) |>.add
        ((continuousOn_id.add (continuousOn_id.pow 2)).const_mul M)).const_mul C₁
  have hMajorI:IntervalIntegrable
      (fun s=>w 4 s*(C₁*(E*(1+s)+X s+M*(s+s^2)))) volume 0 t:=
    ((hW 4).mul hMajorC).intervalIntegrable_of_Icc hT |>.mono_set hsub
  have hYInt:(∫s in 0..t,w 4 s*y s)≤C₁*(E*b+(1/3:ℝ)*J+M*(t*b)):=by
    have hMono:=intervalIntegral.integral_mono_on ht.1 (hYWI.mono_set hsub) hMajorI
      (fun s hs=>mul_le_mul_of_nonneg_left (hY.2.2 s ⟨hs.1,hs.2.trans ht.2⟩) (by dsimp only [w];positivity))
    have hEq:(∫s in 0..t,w 4 s*(C₁*(E*(1+s)+X s+M*(s+s^2))))=
        C₁*(E*(∫s in 0..t,w 4 s*(1+s))+(∫s in 0..t,w 4 s*X s)+
          M*(∫s in 0..t,w 4 s*(s+s^2))):=by
      have he:(fun s=>w 4 s*(C₁*(E*(1+s)+X s+M*(s+s^2))))=
          (fun s=>C₁*(E*(w 4 s*(1+s))+w 4 s*X s+M*(w 4 s*(s+s^2)))):=by funext s;ring
      rw [he,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hFB.1.const_mul E).add hN.1) (hFB.2.1.const_mul M),
        intervalIntegral.integral_add (hFB.1.const_mul E) hN.1,
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rw [hEq] at hMono
    exact hMono.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hFB.2.2.1 hE) hN.2.2)
        (mul_le_mul_of_nonneg_left hLast hM)) hC₁)
  have hYCoarse:(∫s in 0..t,w 4 s*y s)≤C₁*(E+J+M*t):=by
    apply hYInt.trans
    apply mul_le_mul_of_nonneg_left _ hC₁
    have he:E*b≤E:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hE
    have hj:(1/3:ℝ)*J≤J:=by linarith only [hJ]
    have hm:M*(t*b)≤M*t:=by
      have hh:=mul_le_mul_of_nonneg_left hb (mul_nonneg hM ht.1)
      simpa only [mul_assoc,mul_one] using hh
    exact add_le_add (add_le_add he hj) hm
  have hW4Bound:(∫s in 0..t,w 4 s)≤1:=by
    have hh:=intervalIntegral.integral_mono_on ht.1 ((hWI 4).mono_set hsub) hFB.1
      (fun s hs=>by
        have hw:0≤w 4 s:=by dsimp only [w];positivity
        nlinarith only [mul_nonneg hw hs.1])
    exact (hh.trans hFB.2.2.1).trans hb
  have hFTC:x t≤E+C*(J+(∫s in 0..t,w 4 s*y s)+E*(∫s in 0..t,w 4 s)+M*(t+I)):=by
    have hac:=hx.mono hsub
    have hh:=intervalIntegral.integral_mono_ae_restrict ht.1 hac.intervalIntegrable_deriv
      (hF.mono_set hsub) (hDXclosed.filter_mono
        (ae_mono (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl)))
    rw [hac.integral_deriv_eq_sub,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (((hJ3I.mono_set hsub).add (hYWI.mono_set hsub)).add ((hWI 4).mono_set hsub |>.const_mul E))
        ((intervalIntegrable_const.add (hxI.mono_set hsub)).const_mul M),
      intervalIntegral.integral_add ((hJ3I.mono_set hsub).add (hYWI.mono_set hsub)) ((hWI 4).mono_set hsub |>.const_mul E),
      intervalIntegral.integral_add (hJ3I.mono_set hsub) (hYWI.mono_set hsub),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hxI.mono_set hsub),
      intervalIntegral.integral_const] at hh
    simp only [sub_zero,smul_eq_mul,mul_one] at hh
    linarith only [hh,hX₀]
  have hBound:x t≤E+C*(J+C₁*(E+J+M*t)+E+M*(t+I)):=by
    have he:E*(∫s in 0..t,w 4 s)≤E:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hW4Bound hE
    have hh:=add_le_add (add_le_add (add_le_add (le_refl J) hYCoarse) he) (le_refl (M*(t+I)))
    exact hFTC.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hC0))
  let Z:ℝ:=E+M*t+J+M*I
  have hMI:0≤M*I:=mul_nonneg hM hI
  have hMt:0≤M*t:=mul_nonneg hM ht.1
  have hZ:0≤Z:=add_nonneg (add_nonneg (add_nonneg hE hMt) hJ) hMI
  have heZ:E≤Z:=by dsimp only [Z];linarith only [hMt,hJ,hMI]
  have hBase:E+J+M*t≤Z:=by dsimp only [Z];linarith only [hMI]
  have hScalar:E+C*(J+C₁*(E+J+M*t)+E+M*(t+I))≤C₂*Z:=by
    calc
      _=E+C*(Z+C₁*(E+J+M*t)):=by dsimp only [Z];ring
      _≤Z+C*(Z+C₁*Z):=add_le_add heZ (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl Z) (mul_le_mul_of_nonneg_left hBase hC₁)) hC0)
      _=(1+C*(1+C₁))*Z:=by ring
      _≤C₂*Z:=mul_le_mul_of_nonneg_right (by dsimp only [C₂];linarith only [hC0]) hZ
  have hCostEq:(∫s in 0..t,(w 3 s+M)*x s)=J+M*I:=by
    have he:(fun s=>(w 3 s+M)*x s)=(fun s=>w 3 s*x s+M*x s):=by funext s;ring
    rw [he,intervalIntegral.integral_add (hJ3I.mono_set hsub) ((hxI.mono_set hsub).const_mul M),
      intervalIntegral.integral_const_mul]
  apply (hBound.trans hScalar).trans_eq
  rw [hCostEq]
  dsimp only [Z]
  ring

end EulerLean.OutgoingVectorFeedback
