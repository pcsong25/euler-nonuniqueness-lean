import EulerLean.Scales.DeepNeutralTail

/-! The polynomial error in (5.4), including the cost of replacing the
exterior pole by the actual donor mean. All coefficients can be fixed
before the large scale and the finite cutoff. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.SourceUpperGradientEnvelope

/-- Uniform scalar coefficient for the grouped adjacent, deep and quiet
errors. The units and the index-dependent scales stay outside it. -/
def coefficient (Cabs Cmom Cimp CI CB QI QB C₀ : ℝ) : ℝ :=
  16*(4*Cabs+6*Cmom*321+Cimp) + (32*CI+192*CB) + (32*QI+192*QB) + 36864*(C₀+4)

/-- Compress the separate physical errors into the manuscript's sixth
degree envelope. The pole shift pays one radial ratio, bounded by the
time ratio in the hierarchy. The physical age is s₀+s. -/
theorem bound {r rd A B G H E η₂ x Dext Dnom radial δ s₀ s : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hrd1 : rd ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) (hH : 0 ≤ H) (hE : 0 ≤ E) (hη : η₂ ≤ 1)
    (hx : 0 ≤ x) (hd : 0 < Dnom) (hExt : Dnom ≤ 2*Dext)
    (hRad : 0 ≤ radial) (hRadR : radial ≤ r) (hδ : δ ≤ 1)
    (hs₀ : 0 ≤ s₀) (hs : 0 ≤ s)
    {Cabs Cmom Cimp CI CB QI QB C₀ : ℝ}
    (hAbs : 0 ≤ Cabs) (hMom : 0 ≤ Cmom) (hImp : 0 ≤ Cimp) (hCI : 0 ≤ CI) (hCB : 0 ≤ CB)
    (hQI : 0 ≤ QI) (hQB : 0 ≤ QB) (hC₀ : 0 ≤ C₀) :
    let age := s₀+s
    let rem := Cabs*x/Dext*((r+s)+r*η₂)
    let mom := 6*Cmom*(E*(r+s)+320*A*(r*s+s^2))
    let imp := Cimp*B*(r*age+age^2)
    let ad := CI*B*H*(rd*age+age^2)
    let pd := CB*G*(rd+age)
    let aq := QI*B*(r*age+age^2)
    let pq := QB*r
    16*(rem+mom+imp)+(32*ad+192*pd)+(32*aq+192*pq)+36864*δ*radial*(C₀*r+4*s) ≤
      coefficient Cabs Cmom Cimp CI CB QI QB C₀*(1+s₀+s)^6*
        (E+r+A+B+G+B*H+(1+x)/Dnom) := by
  dsimp only
  let P := 1+s₀+s
  let age := s₀+s
  let space := (1+x)/Dnom
  let Z := E+r+A+B+G+B*H+space
  let U := Z*P^2
  have hAge : 0 ≤ age := add_nonneg hs₀ hs
  have hP1 : 1 ≤ P := by dsimp only [P]; linarith only [hs₀,hs]
  have hP : 0 ≤ P := zero_le_one.trans hP1
  have hP2 : P ≤ P^2 := by nlinarith only [mul_nonneg hP (sub_nonneg.mpr hP1)]
  have hsP : s ≤ P := by dsimp only [P]; linarith only [hs₀]
  have hAgeP : age ≤ P := by dsimp only [age,P]; linarith
  have hRS : r+s ≤ P := by dsimp only [P]; linarith only [hr1,hs₀]
  have hSpace : 0 ≤ space := div_nonneg (by linarith only [hx]) hd.le
  have hBH : 0 ≤ B*H := mul_nonneg hB hH
  have hZs : E ≤ Z ∧ r ≤ Z ∧ A ≤ Z ∧ B ≤ Z ∧ G ≤ Z ∧ B*H ≤ Z ∧ space ≤ Z := by
    dsimp only [Z]
    repeat' apply And.intro
    all_goals linarith only [hE,hr,hA,hB,hG,hBH,hSpace]
  obtain ⟨eZ,rZ,aZ,bZ,gZ,bhZ,spaceZ⟩ := hZs
  have hZ := hE.trans eZ
  have hU (w t : ℝ) (hw : w ≤ Z) (ht : 0 ≤ t) (ht2 : t ≤ P^2) : w*t ≤ U :=
    mul_le_mul hw ht2 ht hZ
  have hExt0 : 0 < Dext := by linarith only [hd,hExt]
  have hxSpace : x/Dext ≤ 2*space := by
    change x/Dext ≤ 2*((1+x)/Dnom)
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hExt0 hd).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hExt hx,hExt0]
  have hRemLen : r+s+r*η₂ ≤ 2*P := by
    have h1 := mul_le_mul_of_nonneg_left hη hr
    have hrP := hr1.trans hP1
    linarith only [h1,hRS,hrP]
  have hRem : Cabs*x/Dext*(r+s+r*η₂) ≤ (4*Cabs)*U := by
    calc
      _ = Cabs*((x/Dext)*(r+s+r*η₂)) := by ring
      _ ≤ Cabs*((x/Dext)*(2*P)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hRemLen (div_nonneg hx hExt0.le)) hAbs
      _ ≤ Cabs*((2*space)*(2*P)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hxSpace (by positivity)) hAbs
      _ = (4*Cabs)*(space*P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hU space P spaceZ hP hP2) (by positivity)
  have hQuad (b t : ℝ) (hb : b+t ≤ P) (ht : 0 ≤ t) (htP : t ≤ P) : b*t+t^2 ≤ P^2 := by
    rw [show b*t+t^2=(b+t)*t by ring,pow_two]
    exact mul_le_mul hb htP ht hP
  have hMom1 := hU E (r+s) eZ (add_nonneg hr hs) (hRS.trans hP2)
  have hMom2 : A*(r*s+s^2) ≤ U := hU A _ aZ (by positivity) (hQuad r s hRS hs hsP)
  have hMomBound : 6*Cmom*(E*(r+s)+320*A*(r*s+s^2)) ≤ 6*Cmom*321*U := by
    rw [mul_assoc (6*Cmom) 321 U]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hMom1,hMom2]
  have hAt (b : ℝ) (hb : b ≤ 1) : b+age ≤ P := by dsimp only [P,age]; linarith
  have hAgePay : B*(r*age+age^2) ≤ U := hU B _ bZ (by positivity) (hQuad r age (hAt r hr1) hAge hAgeP)
  have hDPay : B*H*(rd*age+age^2) ≤ U := by
    calc
      _ ≤ B*H*P^2 := mul_le_mul_of_nonneg_left (hQuad rd age (hAt rd hrd1) hAge hAgeP) hBH
      _ ≤ _ := mul_le_mul_of_nonneg_right bhZ (sq_nonneg _)
  have hGPay : G*(rd+age) ≤ U := by
    calc
      _ ≤ G*P := mul_le_mul_of_nonneg_left (hAt rd hrd1) hG
      _ ≤ _ := hU G P gZ hP hP2
  have hRPay : r ≤ U := (mul_one r).ge.trans (hU r 1 rZ zero_le_one (hP1.trans hP2))
  have hPole : 36864*δ*radial*(C₀*r+4*s) ≤ 36864*(C₀+4)*U := by
    have hLen : C₀*r+4*s ≤ (C₀+4)*P := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hr1.trans hP1) hC₀) (mul_le_mul_of_nonneg_left hsP (by norm_num))
    have hFac : δ*radial ≤ r := (mul_le_mul_of_nonneg_right hδ hRad).trans (by simpa only [one_mul] using hRadR)
    calc
      _ = 36864*((δ*radial)*(C₀*r+4*s)) := by ring
      _ ≤ 36864*(r*((C₀+4)*P)) := mul_le_mul_of_nonneg_left (mul_le_mul hFac hLen (by positivity) hr) (by norm_num)
      _ = 36864*(C₀+4)*(r*P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hU r P rZ hP hP2) (by positivity)
  have imp := mul_le_mul_of_nonneg_left hAgePay hImp
  have ad := mul_le_mul_of_nonneg_left hDPay hCI
  have pd := mul_le_mul_of_nonneg_left hGPay hCB
  have aq := mul_le_mul_of_nonneg_left hAgePay hQI
  have pq := mul_le_mul_of_nonneg_left hRPay hQB
  let C := coefficient Cabs Cmom Cimp CI CB QI QB C₀
  have hC : 0 ≤ C := by dsimp only [C,coefficient]; positivity
  have hP6 : P^2 ≤ P^6 := pow_le_pow_right₀ hP1 (by norm_num)
  calc
    _ ≤ C*U := by
      dsimp only [C,coefficient]
      change 16*(_+_+Cimp*B*(r*age+age^2))+(32*(CI*B*H*(rd*age+age^2))+192*(CB*G*(rd+age)))+
        (32*(QI*B*(r*age+age^2))+192*(QB*r))+36864*δ*radial*(C₀*r+4*s) ≤ _
      linarith only [hRem,hMomBound,imp,ad,pd,aq,pq,hPole]
    _ = C*P^2*Z := by dsimp only [U]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP6 hC) hZ

end EulerLean.Scales.SourceUpperGradientEnvelope
