import EulerLean.Foundation.OutgoingPairConcentrationCost

/-! The four separate physical companion costs, printed36. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceSharpCompanionCosts
open Set Filter MeasureTheory
open scoped Topology

/-- Exact original-clock identities for the sharp PHYSICAL envelopes.
The material remote term is tau*m, never a reset or a new clock. -/
theorem physical_clock {Γ d τ ell ap m : ℝ} (hΓ : 0<Γ) (hd : 0<d)
    (hell : 0<ell) (hap : 0<ap) (hτ : τ=d^2/Γ) :
    τ*(320*Γ*d/ell^3)=320*((ell/d)^3)⁻¹ ∧
    τ^2*(1536*Γ^2/ell^4+(6144/ap)*Γ*(Γ/d)/ell^3+16384*m*Γ/ell^2)=
      1536*((ell/d)^4)⁻¹+(6144/ap)*((ell/d)^3)⁻¹+16384*(τ*m)*((ell/d)^2)⁻¹ ∧
    τ*d*(3840*Γ*d/ell^4)=3840*((ell/d)^4)⁻¹ ∧
    τ^2*d^2*(3840*Γ*d/ell^4)^2=14745600*((ell/d)^8)⁻¹ := by
  rw [hτ]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hΓ.ne',hd.ne',hell.ne',hap.ne']
  all_goals ring

theorem inverse_power {K S : ℝ} (hK : 0<K) (hS : 0≤S) (p : ℕ) (hp : 1≤p) :
    IntervalIntegrable (fun s : ℝ=>((K+s)^(p+1))⁻¹) volume 0 S ∧
    (∫ s in 0..S,((K+s)^(p+1))⁻¹)≤1/((p:ℝ)*K^p) := by
  have hp0 : (p:ℝ)≠0:=by exact_mod_cast (show p≠0 by omega)
  let F : ℝ→ℝ:=fun s=>-((1/(p:ℝ))/(K+s)^p)
  have hPos (s : ℝ) (hs : s∈Icc (0:ℝ) S) : 0<K+s:=by linarith only [hK,hs.1]
  have hI : IntervalIntegrable (fun s : ℝ=>((K+s)^(p+1))⁻¹) volume 0 S:=
    (((continuousOn_const.add continuousOn_id).pow (p+1)).inv₀
      (fun s hs=>pow_ne_zero _ (hPos s hs).ne')).intervalIntegrable_of_Icc hS
  have hD (s : ℝ) (hs : s∈Icc (0:ℝ) S) : HasDerivAt F (((K+s)^(p+1))⁻¹) s := by
    have hh:=(((((hasDerivAt_id s).const_add K).pow p).inv
      (pow_ne_zero p (hPos s hs).ne')).const_mul (1/(p:ℝ))).neg
    convert! hh using 1
    dsimp only [id_eq,Pi.pow_apply]
    field_simp [(hPos s hs).ne',hp0]
    rw [←pow_add,←pow_mul]
    congr 1
    omega
  have hEq:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hS
    (fun s hs=>(hD s hs).continuousAt.continuousWithinAt)
    (fun s hs=>hD s (Ioo_subset_Icc_self hs)) hI
  refine ⟨hI,?_⟩
  rw [hEq]
  dsimp only [F]
  simp only [add_zero]
  have ht : 0≤(1/(p:ℝ))/(K+S)^p:=by positivity
  calc
    -((1/(p:ℝ))/(K+S)^p)-(-((1/(p:ℝ))/K^p)) ≤ (1/(p:ℝ))/K^p:=by linarith only [ht]
    _=1/((p:ℝ)*K^p):=by ring

theorem decay {K S c : ℝ} (hK : 0<K) (hS : 0≤S) (hc : 0<c)
    (D : ℝ→ℝ) (hD : ContinuousOn D (Icc (0:ℝ) S))
    (hLower : ∀s∈Icc (0:ℝ) S,c*(K+s)≤D s) (p : ℕ) (hp : 1≤p) :
    IntervalIntegrable (fun s : ℝ=>((D s)^(p+1))⁻¹) volume 0 S ∧
    (∫ s in 0..S,((D s)^(p+1))⁻¹)≤1/(c^(p+1)*(p:ℝ)*K^p) := by
  have hbase (s : ℝ) (hs : s∈Icc (0:ℝ) S) : 0<K+s:=by linarith only [hK,hs.1]
  have hpos (s : ℝ) (hs : s∈Icc (0:ℝ) S) : 0<D s:=
    (mul_pos hc (hbase s hs)).trans_le (hLower s hs)
  have hI : IntervalIntegrable (fun s : ℝ=>((D s)^(p+1))⁻¹) volume 0 S:=
    ((hD.pow (p+1)).inv₀ (fun s hs=>pow_ne_zero _ (hpos s hs).ne')).intervalIntegrable_of_Icc hS
  have hRef:=inverse_power hK hS p hp
  have hpoint (s : ℝ) (hs : s∈Icc (0:ℝ) S) :
      ((D s)^(p+1))⁻¹≤(c^(p+1))⁻¹*((K+s)^(p+1))⁻¹ := by
    have hle:=pow_le_pow_left₀ (mul_nonneg hc.le (hbase s hs).le) (hLower s hs) (p+1)
    have hInv:=inv_anti₀ (pow_pos (mul_pos hc (hbase s hs)) (p+1)) hle
    simpa only [mul_pow,mul_inv_rev,mul_comm] using hInv
  have hCmp:=intervalIntegral.integral_mono_on hS hI (hRef.1.const_mul (c^(p+1))⁻¹) hpoint
  refine ⟨hI,?_⟩
  calc
    _≤(c^(p+1))⁻¹*(∫ s in 0..S,((K+s)^(p+1))⁻¹):=by
      simpa only [intervalIntegral.integral_const_mul] using hCmp
    _≤(c^(p+1))⁻¹*(1/((p:ℝ)*K^p)):=
      mul_le_mul_of_nonneg_left hRef.2 (by positivity)
    _=1/(c^(p+1)*(p:ℝ)*K^p):=by simp only [div_eq_mul_inv,mul_inv_rev];ring

/-- Four separate costs; the square retains its inverse-eighth power.
The dimensionless remote coefficient is the original tau*h^beta. -/
theorem envelope_costs {K S c ap m : ℝ} (hK : 0<K) (hS : 0≤S) (hc : 0<c)
    (hap : 0<ap) (hm : 0≤m) (D : ℝ→ℝ) (hD : ContinuousOn D (Icc (0:ℝ) S))
    (hLower : ∀s∈Icc (0:ℝ) S,c*(K+s)≤D s) :
    let A := fun s=>320*((D s)^3)⁻¹
    let B := fun s=>1536*((D s)^4)⁻¹+(6144/ap)*((D s)^3)⁻¹+16384*m*((D s)^2)⁻¹
    let H := fun s=>3840*((D s)^4)⁻¹
    IntervalIntegrable A volume 0 S ∧ IntervalIntegrable B volume 0 S ∧
    IntervalIntegrable H volume 0 S ∧ IntervalIntegrable (fun s=>(H s)^2) volume 0 S ∧
    (∫s in 0..S,A s)≤160/(c^3*K^2) ∧
    (∫s in 0..S,B s)≤512/(c^4*K^3)+3072/(ap*c^3*K^2)+16384*m/(c^2*K) ∧
    (∫s in 0..S,H s)≤1280/(c^4*K^3) ∧
    (∫s in 0..S,(H s)^2)≤14745600/(7*c^8*K^7) := by
  dsimp only
  have h2:=decay hK hS hc D hD hLower 1 (by norm_num)
  have h3:=decay hK hS hc D hD hLower 2 (by norm_num)
  have h4:=decay hK hS hc D hD hLower 3 (by norm_num)
  have h8:=decay hK hS hc D hD hLower 7 (by norm_num)
  norm_num only [Nat.reduceAdd,Nat.cast_ofNat,pow_one] at h2 h3 h4 h8
  have hB:=((h4.1.const_mul 1536).add (h3.1.const_mul (6144/ap))).add (h2.1.const_mul (16384*m))
  have hSquare (s : ℝ) : (3840*((D s)^4)⁻¹)^2=14745600*((D s)^8)⁻¹ := by
    norm_num only [mul_pow,inv_pow,←pow_mul]
  refine ⟨h3.1.const_mul 320,hB,h4.1.const_mul 3840,?_,?_,?_,?_,?_⟩
  · simpa only [hSquare] using h8.1.const_mul 14745600
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h3.2 (by norm_num)).trans_eq (by field_simp; ring)
  · rw [intervalIntegral.integral_add ((h4.1.const_mul 1536).add (h3.1.const_mul (6144/ap)))
      (h2.1.const_mul (16384*m)),intervalIntegral.integral_add (h4.1.const_mul 1536) (h3.1.const_mul (6144/ap))]
    simp only [intervalIntegral.integral_const_mul]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h4.2 (by norm_num))
      (mul_le_mul_of_nonneg_left h3.2 (by positivity)))
      (mul_le_mul_of_nonneg_left h2.2 (by positivity))).trans_eq (by field_simp; ring)
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h4.2 (by norm_num)).trans_eq (by field_simp; ring)
  · simp only [hSquare,intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left h8.2 (by norm_num)).trans_eq (by field_simp)


/-- All four physical integrals on the ORIGINAL entry-to-endpoint interval.
Only the separation cone is a geometric input; no cost or slope is supplied. -/
theorem physical_costs {Γ d τ tin S K c ap m : ℝ}
    (hΓ : 0<Γ) (hd : 0<d) (hτ : τ=d^2/Γ) (hS : 0≤S)
    (hK : 0<K) (hc : 0<c) (hap : 0<ap) (hm : 0≤m)
    (ell : ℝ→ℝ) (hEll : ContinuousOn ell (Icc tin (tin+τ*S)))
    (hCone : ∀t∈Icc tin (tin+τ*S),c*(K*d+(Γ/d)*(t-tin))≤ell t) :
    let A:=fun t=>320*Γ*d/(ell t)^3
    let B:=fun t=>1536*Γ^2/(ell t)^4+(6144/ap)*Γ*(Γ/d)/(ell t)^3+16384*m*Γ/(ell t)^2
    let H:=fun t=>3840*Γ*d/(ell t)^4
    IntervalIntegrable A volume tin (tin+τ*S) ∧
    IntervalIntegrable B volume tin (tin+τ*S) ∧
    IntervalIntegrable H volume tin (tin+τ*S) ∧
    IntervalIntegrable (fun t=>(H t)^2) volume tin (tin+τ*S) ∧
    (∫t in tin..tin+τ*S,A t)≤160/(c^3*K^2) ∧
    τ*(∫t in tin..tin+τ*S,B t)≤512/(c^4*K^3)+3072/(ap*c^3*K^2)+16384*(τ*m)/(c^2*K) ∧
    d*(∫t in tin..tin+τ*S,H t)≤1280/(c^4*K^3) ∧
    τ*d^2*(∫t in tin..tin+τ*S,(H t)^2)≤14745600/(7*c^8*K^7) := by
  have htau : 0<τ:=by rw [hτ];positivity
  have he (s : ℝ) : K*d+(Γ/d)*((tin+τ*s)-tin)=d*(K+s):=by rw [hτ];field_simp;ring
  have hTime (s : ℝ) (hs : s∈Icc (0:ℝ) S) : tin+τ*s∈Icc tin (tin+τ*S):=by
    constructor <;> linarith only [mul_nonneg htau.le hs.1,mul_le_mul_of_nonneg_left hs.2 htau.le]
  have hp (t : ℝ) (ht : t∈Icc tin (tin+τ*S)) : 0<ell t:=by
    have ha:=hCone t ht
    have hz:=mul_nonneg (div_nonneg hΓ.le hd.le) (sub_nonneg.mpr ht.1)
    exact (mul_pos hc (by nlinarith only [mul_pos hK hd,hz])).trans_le ha
  let D:=fun s=>(ell (tin+τ*s))/d
  have hDc : ContinuousOn D (Icc (0:ℝ) S):=
    (hEll.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) hTime).div_const d
  have hDl (s : ℝ) (hs : s∈Icc (0:ℝ) S) : c*(K+s)≤D s:=by
    apply (le_div_iff₀ hd).mpr
    simpa only [he,mul_assoc,mul_comm d] using hCone _ (hTime s hs)
  have hw:=envelope_costs hK hS hc hap (mul_nonneg htau.le hm) D hDc hDl
  let A:=fun t=>320*Γ*d/(ell t)^3
  let B:=fun t=>1536*Γ^2/(ell t)^4+(6144/ap)*Γ*(Γ/d)/(ell t)^3+16384*m*Γ/(ell t)^2
  let H:=fun t=>3840*Γ*d/(ell t)^4
  have hI {f : ℝ→ℝ} (hf : ContinuousOn f (Icc tin (tin+τ*S))) :
      IntervalIntegrable f volume tin (tin+τ*S):=hf.intervalIntegrable_of_Icc (by linarith only [mul_nonneg htau.le hS])
  have hInv (p : ℕ) : ContinuousOn (fun t=>((ell t)^p)⁻¹) (Icc tin (tin+τ*S)):=
    (hEll.pow p).inv₀ (fun t ht=>pow_ne_zero _ (hp t ht).ne')
  have hA : IntervalIntegrable A volume tin (tin+τ*S):=hI (by simpa only [A,div_eq_mul_inv,Pi.inv_apply] using (hInv 3).const_mul (320*Γ*d))
  have hB : IntervalIntegrable B volume tin (tin+τ*S):=hI (by
    simpa only [B,div_eq_mul_inv,Pi.inv_apply,Pi.add_apply] using! (((hInv 4).const_mul (1536*Γ^2)).add
      ((hInv 3).const_mul ((6144/ap)*Γ*(Γ/d)))).add ((hInv 2).const_mul (16384*m*Γ)))
  have hHc : ContinuousOn H (Icc tin (tin+τ*S)):=by
    simpa only [H,div_eq_mul_inv,Pi.inv_apply] using (hInv 4).const_mul (3840*Γ*d)
  have htA (s : ℝ) : τ*A (tin+τ*s)=320*((D s)^3)⁻¹:=by
    dsimp only [A,D];rw [hτ];field_simp [hΓ.ne',hd.ne']
  have htB (s : ℝ) : τ^2*B (tin+τ*s)=1536*((D s)^4)⁻¹+(6144/ap)*((D s)^3)⁻¹+16384*(τ*m)*((D s)^2)⁻¹:=by
    dsimp only [B,D];rw [hτ];field_simp [hΓ.ne',hd.ne',hap.ne']
  have htH (s : ℝ) : τ*d*H (tin+τ*s)=3840*((D s)^4)⁻¹:=by
    dsimp only [H,D];rw [hτ];field_simp [hΓ.ne',hd.ne']
  have htHH (s : ℝ) : τ^2*d^2*(H (tin+τ*s))^2=14745600*((D s)^8)⁻¹:=by
    dsimp only [H,D];rw [hτ];field_simp [hΓ.ne',hd.ne']
    all_goals ring
  have hChange (f : ℝ→ℝ) : (∫t in tin..tin+τ*S,f t)=τ*(∫s in 0..S,f (tin+τ*s)):=by
    simpa only [smul_eq_mul,mul_zero,add_zero] using
      (intervalIntegral.smul_integral_comp_add_mul f τ tin (a:=0) (b:=S)).symm
  refine ⟨hA,hB,hI hHc,hI (hHc.pow 2),?_,?_,?_,?_⟩
  · rw [hChange,←intervalIntegral.integral_const_mul]
    change (∫s in 0..S,τ*A (tin+τ*s))≤_
    simp_rw [htA]
    exact hw.2.2.2.2.1
  · rw [hChange,←mul_assoc,←pow_two,←intervalIntegral.integral_const_mul]
    change (∫s in 0..S,τ^2*B (tin+τ*s))≤_
    simp_rw [htB]
    exact hw.2.2.2.2.2.1
  · rw [hChange,←mul_assoc,mul_comm d τ,←intervalIntegral.integral_const_mul]
    change (∫s in 0..S,τ*d*H (tin+τ*s))≤_
    simp_rw [htH]
    exact hw.2.2.2.2.2.2.1
  · rw [hChange,←mul_assoc]
    have heq : τ*d^2*τ=τ^2*d^2:=by ring
    rw [heq,←intervalIntegral.integral_const_mul]
    change (∫s in 0..S,τ^2*d^2*(H (tin+τ*s))^2)≤_
    simp_rw [htHH]
    have he (s : ℝ) : (3840*((D s)^4)⁻¹)^2=14745600*((D s)^8)⁻¹:=by
      norm_num only [mul_pow,inv_pow,←pow_mul]
    simpa only [he] using hw.2.2.2.2.2.2.2

end EulerLean.Patch.SourceSharpCompanionCosts
