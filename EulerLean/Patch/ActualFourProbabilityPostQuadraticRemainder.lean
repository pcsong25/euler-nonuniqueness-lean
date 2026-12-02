import EulerLean.Patch.ActualFourProbabilityGradientExpansion
import EulerLean.Foundation.KernelSecondOperator
import EulerLean.Patch.ProbabilityPostQuadraticCovarianceRemainder

/-! Actual four-density sharp post-quadratic gradient remainder.
Source43--44. Genuine weighted moments and canonical jets precede
the expansion. Full signed density tensor, current impulse, both pair
costs and all four covariance payments remain literal; no stage claim.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualFourProbabilityPostQuadraticRemainder
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open SignedMoment GeneralPairs KernelGradient KernelSecondOperator RemoteGradient
open scoped ENNReal

private theorem weighted_four_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin 4 → Plane → ℝ) (w : Fin 4 → ℝ) (f : Plane → F)
    (hI : ∀ i, Integrable (fun y : Plane => μ i y • f y) volume) :
    let ω := ClusterEnergy.vorticity w μ
    Integrable (fun y : Plane => ω y • f y) volume ∧
      (∫ y : Plane, ω y • f y) = ∑ i : Fin 4, w i • (∫ y : Plane, μ i y • f y) := by
  dsimp only
  have hRow (i : Fin 4) : Integrable (fun y : Plane => w i • (μ i y • f y)) volume :=
    (hI i).smul (w i)
  have hEq (y : Plane) : ClusterEnergy.vorticity w μ y • f y =
      ∑ i : Fin 4, w i • (μ i y • f y) := by
    simp only [ClusterEnergy.vorticity, Finset.sum_smul, smul_smul]
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => hRow i)).congr
    (Eventually.of_forall fun y => (hEq y).symm), ?_⟩
  simp_rw [hEq]
  rw [integral_finsetSum Finset.univ (fun i _ => hRow i)]
  simp only [integral_smul]

private def coefficientMap (a : Plane) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.lsmul ℝ ℂ a).comp Complex.conjCLE.toContinuousLinearMap

private theorem coefficientMap_apply (a z : Plane) : coefficientMap a z = a * star z := rfl

private theorem quadratic_eq_coefficient (X z : Plane) :
    quadratic X z = antiLinear (-Complex.I / (star X) ^ 2 +
      coefficientMap (-2 * Complex.I / (star X) ^ 3) z +
        coefficientMap (-3 * Complex.I / (star X) ^ 4) (z ^ 2)) := by
  rw [coefficientMap_apply, coefficientMap_apply]
  ext v
  simp only [quadratic, antiLinear_apply, star_pow, div_eq_mul_inv]
  ring

private theorem quadratic_density_identity {μ : Fin 4 → Plane → ℝ}
    (hTop : ∀ i, MemLp (μ i) ⊤ volume)
    (hpos : ∀ i, ∀ᵐ y ∂(volume : Measure Plane), 0 ≤ μ i y)
    (hmass : ∀ i, (∫ y : Plane, μ i y) = 1)
    {r : ℝ} (hr : 0 < r)
    (hcarrier : ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (center (μ i)) r → μ i y = 0)
    (b x : Plane) (hD : 0 < ‖x - b‖)
    (hsize : ∀ i, ‖center (μ i) - b‖ ≤ ‖x - b‖ / 2)
    (hfar : 8 * r ≤ ‖x - b‖) (Γ : ℝ) :
    let X := x - b
    let w := fun i : Fin 4 => Γ * strength i
    let ω := ClusterEnergy.vorticity w μ
    let I := ∫ y : Plane, ω y • y
    let T := ComplexMomentTensor.tensorMoment ω b
    let P := antiLinear (-2 * Complex.I * star I / (star X) ^ 3)
    (∀ i, Integrable (fun y : Plane => μ i y • quadratic X (y - b)) volume) ∧
    Integrable (fun y : Plane => ω y • quadratic X (y - b)) volume ∧
    (∫ y : Plane, ω y • quadratic X (y - b)) =
      ∑ i : Fin 4, w i • (∫ y : Plane, μ i y • quadratic X (y - b)) ∧
    Integrable (fun y : Plane => ω y • (y - b)) volume ∧
    (∫ y : Plane, ω y • (y - b)) = I ∧
    Integrable (fun y : Plane => ω y • (y - b) ^ 2) volume ∧
    (∫ y : Plane, ω y • quadratic X (y - b)) = P + thirdContraction X T := by
  dsimp only
  let X := x - b
  let w := fun i : Fin 4 => Γ * strength i
  let ω := ClusterEnergy.vorticity w μ
  let I := ∫ y : Plane, ω y • y
  let M := ∫ y : Plane, ω y • (y - b) ^ 2
  let T := ComplexMomentTensor.tensorMoment ω b
  let a₀ := -Complex.I / (star X) ^ 2
  let L₁ := coefficientMap (-2 * Complex.I / (star X) ^ 3)
  let L₂ := coefficientMap (-3 * Complex.I / (star X) ^ 4)
  let f := fun y : Plane => a₀ + L₁ (y - b) + L₂ ((y - b) ^ 2)
  obtain ⟨_, hω, _, hFirst, _, _, _, hNeutral, _, _, hSquare, hSym, hCoeff, _, _, _, _⟩ :=
    ActualFourProbabilityGradientExpansion.density_at_point
      hTop hpos hmass hr hcarrier b x hD hsize hfar Γ
  change Integrable ω volume at hω
  change Integrable (fun y : Plane => ω y • y) volume at hFirst
  change (∫ y : Plane, ω y) = 0 at hNeutral
  change Integrable (fun y : Plane => ω y • (y - b) ^ 2) volume at hSquare
  change (T Complex.I).re = (T 1).im at hSym
  change momentCoefficient T = star M at hCoeff
  have hPoly (y : Plane) : quadratic X (y - b) = antiLinearMap (f y) :=
    quadratic_eq_coefficient X (y - b)
  have hCont : Continuous f :=
    (continuous_const.add (L₁.continuous.comp (continuous_id.sub continuous_const))).add
      (L₂.continuous.comp ((continuous_id.sub continuous_const).pow 2))
  have hScalarTag (i : Fin 4) : Integrable (fun y : Plane => μ i y • f y) volume :=
    CenteredDensityEstimate.integrable_weighted (hTop i) (hcarrier i) hCont.continuousOn
  have hScalar := weighted_four_integral μ w f hScalarTag
  have hScalarI : Integrable (fun y : Plane => ω y • f y) volume := hScalar.1
  have hTag (i : Fin 4) : Integrable (fun y : Plane => μ i y • quadratic X (y - b)) volume := by
    exact (antiLinearMap.integrable_comp (hScalarTag i)).congr
      (Eventually.of_forall fun y => by
        change antiLinearMap (μ i y • f y) = μ i y • quadratic X (y - b)
        rw [hPoly, map_smul])
  have hFinite := weighted_four_integral μ w (fun y => quadratic X (y - b)) hTag
  have hShiftI : Integrable (fun y : Plane => ω y • (y - b)) volume := by
    exact (hFirst.sub (hω.smul_const b)).congr
      (Eventually.of_forall fun y => (smul_sub (ω y) y b).symm)
  have hShift : (∫ y : Plane, ω y • (y - b)) = I := by
    simp_rw [smul_sub]
    rw [integral_sub hFirst (hω.smul_const b), integral_smul_const, hNeutral,
      zero_smul, sub_zero]
  have h₀ : Integrable (fun y : Plane => ω y • a₀) volume := hω.smul_const _
  have h₁ : Integrable (fun y : Plane => L₁ (ω y • (y - b))) volume :=
    L₁.integrable_comp hShiftI
  have h₂ : Integrable (fun y : Plane => L₂ (ω y • (y - b) ^ 2)) volume :=
    L₂.integrable_comp hSquare
  have h₀₁ : Integrable (fun y : Plane => ω y • a₀ + L₁ (ω y • (y - b))) volume := by
    exact (h₀.add h₁).congr (Eventually.of_forall fun _ => rfl)
  have hEq (y : Plane) : ω y • f y =
      (ω y • a₀ + L₁ (ω y • (y - b))) + L₂ (ω y • (y - b) ^ 2) := by
    simp only [f, smul_add, map_smul]
  have hScalarInt : (∫ y : Plane, ω y • f y) = L₁ I + L₂ M := by
    simp_rw [hEq]
    rw [integral_add h₀₁ h₂, integral_add h₀ h₁,
      L₁.integral_comp_comm hShiftI, L₂.integral_comp_comm hSquare,
      integral_smul_const, hNeutral, zero_smul, zero_add, hShift]
  have hInt : (∫ y : Plane, ω y • quadratic X (y - b)) = antiLinear (L₁ I + L₂ M) := by
    calc
      _ = ∫ y : Plane, antiLinearMap (ω y • f y) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change ω y • quadratic X (y - b) = antiLinearMap (ω y • f y)
          rw [hPoly, map_smul]
      _ = antiLinearMap (∫ y : Plane, ω y • f y) := antiLinearMap.integral_comp_comm hScalarI
      _ = _ := by rw [hScalarInt]; rfl
  have hLinear : antiLinear (L₁ I) = antiLinear (-2 * Complex.I * star I / (star X) ^ 3) := by
    rw [show L₁ I = (-2 * Complex.I / (star X) ^ 3) * star I from coefficientMap_apply _ _]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  have hQuadratic : antiLinear (L₂ M) = thirdContraction X T := by
    rw [thirdContraction_eq_leading (norm_pos_iff.mp hD) T hSym, leading, hCoeff]
    rw [show L₂ M = (-3 * Complex.I / (star X) ^ 4) * star M from coefficientMap_apply _ _]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  exact ⟨hTag, hFinite.1, hFinite.2, hShiftI, hShift, hSquare,
    hInt.trans (by rw [antiLinear_add, hLinear, hQuadratic])⟩

def ProbabilityAverageData (μ : Plane → ℝ) (r : ℝ) (x b : Plane) : Prop :=
  let c := center μ
  let F := fun y : Plane => taylorRemainderCoefficient (x-b) (y-b)
  let L := antiLinear (scalarTaylorRemainderDerivative (star (x-b)) (star (c-b)))
  Integrable μ volume ∧ Integrable (fun y : Plane => μ y • y) volume ∧
  Integrable (fun y : Plane => μ y • (y-c)) volume ∧
  Integrable (fun y : Plane => μ y*‖y-c‖^2) volume ∧
  Integrable (fun y : Plane => μ y • F y) volume ∧
  Integrable (fun y : Plane => μ y • F c) volume ∧
  Integrable (fun y : Plane => μ y • L (y-c)) volume ∧
  Integrable (fun y : Plane => μ y • (F y-F c-L (y-c))) volume ∧
  HasFDerivAt F L c ∧ (∫ y : Plane, μ y • L (y-c)) = 0 ∧
  (∫ y : Plane, μ y • (F y-F c-L (y-c))) = (∫ y : Plane, μ y • F y)-F c ∧
  ‖(∫ y : Plane, μ y • F y)-F c‖ ≤
    1024*(‖c-b‖+r)*variance μ/‖x-b‖^5

private theorem point_coefficient_bound {X : Plane} {D : ℝ} (hD : 0 < D) (hX : ‖X‖ = D)
    (Y : Configuration) (hsize : ∀ i, ‖Y i‖ ≤ D / 2) :
    ‖(taylorRemainderCoefficient X (Y 0)-taylorRemainderCoefficient X (Y 2))+
      (taylorRemainderCoefficient X (Y 1)-taylorRemainderCoefficient X (Y 3))‖ ≤
      192*(‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2)/D^5 := by
  have h := NonzeroImpulsePairExpansionHelper.current_impulse_pair_expansion hD hX Y hsize
  have hPair := h.2.1
  rw [← h.1] at hPair
  have hR (i : Fin 4) : fderiv ℝ kernel (X-Y i)-quadratic X (Y i) =
      antiLinear (taylorRemainderCoefficient X (Y i)) :=
    actual_gradient_remainder_eq_coefficient (half_distance_sub_ne_zero hD hX (hsize i))
  have hEq :
      (fderiv ℝ kernel (X-Y 0)+fderiv ℝ kernel (X-Y 1)-
        fderiv ℝ kernel (X-Y 2)-fderiv ℝ kernel (X-Y 3))-
        (quadratic X (Y 0)+quadratic X (Y 1)-quadratic X (Y 2)-quadratic X (Y 3)) =
      antiLinear ((taylorRemainderCoefficient X (Y 0)-taylorRemainderCoefficient X (Y 2))+
        (taylorRemainderCoefficient X (Y 1)-taylorRemainderCoefficient X (Y 3))) := by
    calc
      _ = ((fderiv ℝ kernel (X-Y 0)-quadratic X (Y 0))-
          (fderiv ℝ kernel (X-Y 2)-quadratic X (Y 2)))+
        ((fderiv ℝ kernel (X-Y 1)-quadratic X (Y 1))-
          (fderiv ℝ kernel (X-Y 3)-quadratic X (Y 3))) := by
            ext v
            simp only [add_apply, sub_apply]
            ring
      _ = _ := by rw [hR 0,hR 2,hR 1,hR 3,← antiLinear_sub,← antiLinear_sub,← antiLinear_add]
  rw [hEq,norm_antiLinear] at hPair
  exact hPair.trans_eq (by ring)

theorem sharp_density_at_point {μ:Fin 4→Plane→ℝ}
    (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hpos:∀i,∀ᵐy∂(volume:Measure Plane),0≤μ i y)
    (hmass:∀i,(∫y:Plane,μ i y)=1)
    {r:ℝ} (hr:0<r)
    (hcarrier:∀i,∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (center (μ i)) r→μ i y=0)
    (b x:Plane) (hD:0<‖x-b‖)
    (hsize:∀i,‖center (μ i)-b‖≤‖x-b‖/2) (hfar:8*r≤‖x-b‖) (Γ:ℝ):
    let c:=fun i=>center (μ i)
    let Y:=fun i=>c i-b
    let X:=x-b
    let D:=‖X‖
    let ω:=ClusterEnergy.vorticity (fun i=>Γ*strength i) μ
    let I:=∫y:Plane,ω y • y
    let P:=antiLinear (-2*Complex.I*star I/(star X)^3)
    let M:=∫y:Plane,ω y • (y-b)^2
    let Mp:=Γ • (∑i:Fin 4,strength i • (Y i)^2)
    let C:=fun i=>∫y:Plane,μ i y • (y-c i)^2
    let B:=‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
    (
    (∀i,Integrable (fun y:Plane=>μ i y • (y-b)^2) volume ∧
      Integrable (fun y:Plane=>μ i y • (y-c i)^2) volume ∧
      Integrable (fun y:Plane=>μ i y*‖y-c i‖^2) volume) ∧
    Integrable ω volume ∧ MemLp ω ⊤ volume ∧
    Integrable (fun y:Plane=>ω y • y) volume ∧
    Integrable (fun y:Plane=>ω y • kernel (x-y)) volume ∧
    Integrable (fun y:Plane=>ω y • gradient (x-y)) volume ∧
    HasFDerivAt (canonicalVelocity ω) (∫y:Plane,ω y • gradient (x-y)) x ∧
    (∫y:Plane,ω y)=0 ∧ I=Γ • signedImpulse Y ∧
    Integrable (fun y:Plane=>ω y • tensor (y-b) (y-b)) volume ∧
    Integrable (fun y:Plane=>ω y • (y-b)^2) volume ∧
    (ComplexMomentTensor.tensorMoment ω b Complex.I).re=(ComplexMomentTensor.tensorMoment ω b 1).im ∧
    momentCoefficient (ComplexMomentTensor.tensorMoment ω b)=star M ∧
    M=Mp+Γ • ((C 0-C 2)+(C 1-C 3)) ∧ ‖M-Mp‖≤|Γ| *(∑i:Fin 4,variance (μ i)) ∧
    ‖thirdContraction X (ComplexMomentTensor.tensorMoment ω b)-
      thirdContraction X (Γ • secondMoment Y)‖=3*‖M-Mp‖/D^4 ∧
    ‖fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖≤
      |Γ| *(1411*(∑i:Fin 4,variance (μ i))/D^4+192*B/D^5)
    ) ∧
    let F := fun y : Plane => taylorRemainderCoefficient X (y-b)
    (∀ i, ProbabilityAverageData (μ i) r x b) ∧
    Integrable (fun y : Plane => ω y • F y) volume ∧
    (∫ y : Plane, ω y • F y) = ∑ i : Fin 4, (Γ*strength i) • (∫ y : Plane, μ i y • F y) ∧
    fderiv ℝ (canonicalVelocity ω) x-
      (P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b)) =
        antiLinear (∫ y : Plane, ω y • F y) ∧
    ‖fderiv ℝ (canonicalVelocity ω) x-
      (P+thirdContraction X (ComplexMomentTensor.tensorMoment ω b))‖ ≤
      |Γ| *(192*B+1024*(∑ i : Fin 4, (‖Y i‖+r)*variance (μ i)))/D^5 := by
  dsimp only
  let c := fun i => center (μ i)
  let Y := fun i => c i-b
  let X := x-b
  let D := ‖X‖
  let w := fun i : Fin 4 => Γ*strength i
  let ω := ClusterEnergy.vorticity w μ
  let I := ∫ y : Plane, ω y • y
  let P := antiLinear (-2*Complex.I*star I/(star X)^3)
  let T := ComplexMomentTensor.tensorMoment ω b
  let B := ‖d₁ Y‖*(‖m₁ Y‖+‖d₁ Y‖)^2+‖d₂ Y‖*(‖m₂ Y‖+‖d₂ Y‖)^2
  let F := fun y : Plane => taylorRemainderCoefficient X (y-b)
  have hOld := ActualFourProbabilityGradientExpansion.density_at_point
    hTop hpos hmass hr hcarrier b x hD hsize hfar Γ
  refine ⟨hOld, ?_⟩
  have hAverage (i : Fin 4) : ProbabilityAverageData (μ i) r x b :=
    PostQuadraticCenteredScalarRemainder.probability_average
      (hTop i) (hpos i) (hmass i) hr (hcarrier i) x b hD (hsize i) hfar
  have hRow (i : Fin 4) : Integrable (fun y : Plane => μ i y • F y) volume :=
    (hAverage i).2.2.2.2.1
  have hError (i : Fin 4) : ‖(∫ y : Plane, μ i y • F y)-F (c i)‖ ≤
      1024*(‖Y i‖+r)*variance (μ i)/D^5 :=
    (hAverage i).2.2.2.2.2.2.2.2.2.2.2
  have hFinite := weighted_four_integral μ w F hRow
  have hFI : Integrable (fun y : Plane => ω y • F y) volume := hFinite.1
  have hQuadratic := quadratic_density_identity hTop hpos hmass hr hcarrier b x hD hsize hfar Γ
  have hQI : Integrable (fun y : Plane => ω y • quadratic X (y-b)) volume := hQuadratic.2.1
  have hQEq : (∫ y : Plane, ω y • quadratic X (y-b)) = P+thirdContraction X T :=
    hQuadratic.2.2.2.2.2.2
  have hG : Integrable (fun y : Plane => ω y • gradient (x-y)) volume := hOld.2.2.2.2.2.1
  have hFD : HasFDerivAt (canonicalVelocity ω) (∫ y : Plane, ω y • gradient (x-y)) x :=
    hOld.2.2.2.2.2.2.1
  have hPoint (y : Plane) : gradient (x-y)-quadratic X (y-b) = antiLinearMap (F y) := by
    have hh := gradient_remainder_eq_coefficient X (y-b)
    rw [show X-(y-b) = x-y by dsimp only [X]; ring] at hh
    exact hh
  have hExact : fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X T) =
      antiLinear (∫ y : Plane, ω y • F y) := by
    calc
      _ = (∫ y : Plane, ω y • gradient (x-y))-
          (∫ y : Plane, ω y • quadratic X (y-b)) := by rw [hFD.fderiv,hQEq]
      _ = ∫ y : Plane, (ω y • gradient (x-y)-ω y • quadratic X (y-b)) := by
        simpa only [Pi.sub_apply] using (integral_sub hG hQI).symm
      _ = ∫ y : Plane, antiLinearMap (ω y • F y) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change ω y • gradient (x-y)-ω y • quadratic X (y-b) = antiLinearMap (ω y • F y)
          rw [map_smul]
          ext v
          have hh := congrArg (fun z : Plane => ω y • z)
            (congrArg (fun J : Plane →L[ℝ] Plane => J v) (hPoint y))
          simpa only [sub_apply,smul_sub,smul_apply] using hh
      _ = _ := antiLinearMap.integral_comp_comm hFI
  let A := fun i : Fin 4 => ∫ y : Plane, μ i y • F y
  let Z := fun i : Fin 4 => F (c i)
  let S := ∑ i : Fin 4, w i • Z i
  let E := ∑ i : Fin 4, w i • (A i-Z i)
  have hSplit : (∫ y : Plane, ω y • F y) = S+E := by
    rw [hFinite.2]
    change (∑ i : Fin 4, w i • A i) =
      (∑ i : Fin 4, w i • Z i)+(∑ i : Fin 4, w i • (A i-Z i))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_add]
    congr 1
    ring
  have hSigned : S = Γ • ((Z 0-Z 2)+(Z 1-Z 3)) := by
    simp [S,w,Fin.sum_univ_four,strength,Complex.real_smul]
    ring
  have hS : ‖S‖ ≤ |Γ| *(192*B/D^5) := by
    rw [hSigned,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (point_coefficient_bound hD rfl Y hsize) (abs_nonneg Γ)
  have hE : ‖E‖ ≤ |Γ| *(1024*(∑ i : Fin 4, (‖Y i‖+r)*variance (μ i))/D^5) := by
    calc
      _ ≤ ∑ i : Fin 4, ‖w i • (A i-Z i)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin 4, |Γ| *(1024*(‖Y i‖+r)*variance (μ i)/D^5) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs,show |w i| = |Γ| by fin_cases i <;> simp [w,strength]]
        exact mul_le_mul_of_nonneg_left (hError i) (abs_nonneg Γ)
      _ = _ := by simp only [Fin.sum_univ_four]; ring
  refine ⟨hAverage,hFI,hFinite.2,hExact,?_⟩
  change ‖fderiv ℝ (canonicalVelocity ω) x-(P+thirdContraction X T)‖ ≤ _
  rw [hExact,norm_antiLinear,hSplit]
  calc
    _ ≤ ‖S‖+‖E‖ := norm_add_le _ _
    _ ≤ |Γ| *(192*B/D^5)+|Γ| *(1024*(∑ i : Fin 4, (‖Y i‖+r)*variance (μ i))/D^5) := add_le_add hS hE
    _ = _ := by ring

end EulerLean.Patch.ActualFourProbabilityPostQuadraticRemainder
