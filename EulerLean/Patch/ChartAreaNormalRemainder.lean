/-
The SAME actual area chart gives the reduced source PDF84 remainder.
The actual full area remainder is composed with the originally selected
radial shape (now genuinely W2); its bound is2048|epsilon|A^2 G1 G2,
and its two-graph difference is65536|epsilon|A^2(S1 D2+S2 D1).
All coefficient sums are proved finite BEFORE comparison; ONLY both high
input W1 norms<=1/64 are small. The reduced coefficients are the literal
high-frequency mask, proved equal to the actual bounded high projection.
The ORIGINAL canonical patch normal-velocity formula supplies its full
physical value. Genuine convolution reflection and the bounded sign
commutator prove both full and reduced arrays REAL for real inputs.
This is a fixed-graph source(7.16) estimate, not a contour evolution,
Galerkin existence, prescribed forcing or completed Lemma3.4 claim.
-/
import EulerLean.Patch.WienerAreaChartDifference
import EulerLean.Patch.AreaNormalRemainderDifference
import EulerLean.Patch.RadialNormalRemainderReality

noncomputable section
namespace EulerLean.Patch.ChartAreaNormalRemainder
open Set WeightedWienerSpace WienerProjections WienerAreaChart WienerAreaChartGeometry
open WienerAreaChartRegularity WienerAreaChartDifference CircularMultiplier WienerNormalRemainder
open WienerLogDifference FourierAngularDerivative FourierRadialConstraints RadialNormalRemainder
local notation "E" => Space ℤ

def highCoefficients (F : ℤ → ℂ) : ℤ → ℂ := lowSetᶜ.indicator F

theorem highCoefficients_sub (F G : ℤ → ℂ) :
    highCoefficients (F-G)=highCoefficients F-highCoefficients G := by
  funext m
  by_cases hm : m∈lowSetᶜ <;> simp [highCoefficients,hm]

theorem actual_high (ρ : ℝ) (k : ℕ) {F : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ k m*‖F m‖)) :
    coefficients (weight ρ k) (high (ofCoefficients (weight_pos ρ k) F hF))=highCoefficients F := by
  change coefficients (weight ρ k) (mask lowSetᶜ (ofCoefficients (weight_pos ρ k) F hF))=_
  rw [coefficients_mask,coefficients_ofCoefficients]
  rfl

theorem high_weighted (ρ : ℝ) (k : ℕ) {F : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ k m*‖F m‖)) :
    Summable (fun m => weight ρ k m*‖highCoefficients F m‖) ∧
      wienerNorm ρ k (highCoefficients F) ≤ wienerNorm ρ k F := by
  have hs := summable_coefficients (weight_pos ρ k) (high (ofCoefficients (weight_pos ρ k) F hF))
  rw [actual_high] at hs
  have hleft : wienerNorm ρ k (highCoefficients F)=‖high (ofCoefficients (weight_pos ρ k) F hF)‖ := by
    rw [norm_eq_wienerNorm,actual_high]
  have hright : ‖ofCoefficients (weight_pos ρ k) F hF‖=wienerNorm ρ k F := by
    rw [norm_eq_wienerNorm,coefficients_ofCoefficients]
  exact ⟨hs,hleft.le.trans ((WienerAreaChart.norm_high_le _).trans_eq hright)⟩

def fullCoefficients {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) : ℤ → ℂ :=
  AreaNormalRemainder.coefficients ε (radialCoefficients hρ g)

def reducedCoefficients {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) : ℤ → ℂ :=
  highCoefficients (fullCoefficients hρ ε g)

theorem tame_numeric {S R D Z : ℝ} (hS : 0≤S) (hR : 0≤R) (hD : 0≤D) (hZ : 0≤Z) (hs : S≤1/32) :
    ((9/4:ℝ)*S)*(2*Z+89*R*D)+((33/8:ℝ)*R)*(3*D) ≤ 32*(S*Z+R*D) := by
  have hsmall := mul_le_mul_of_nonneg_right hs (mul_nonneg hR hD)
  have hSZ := mul_nonneg hS hZ
  have hRD := mul_nonneg hR hD
  nlinarith only [hsmall,hSZ,hRD]

theorem full_bound {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖)) :
    Summable (fun m => weight ρ 1 m*‖fullCoefficients hρ ε g m‖) ∧
      wienerNorm ρ 1 (fullCoefficients hρ ε g) ≤
        2048* |ε| *phase ρ^2*‖g‖*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  have hR1 := radial_first_order hρ g hg
  have hR2 := radial_second_order hρ g hg hgl hg2
  have hN := AreaNormalRemainder.weighted_bound hρ hR2.1 hR1.2.2 ε
  have hNN : 0≤wienerNorm ρ 2 (radialCoefficients hρ g) :=
    RegularLogRemainderDifference.wienerNorm_nonneg ρ 2 _
  have hRaw : 0≤wienerNorm ρ 2 (coefficients (weight ρ 1) g) :=
    RegularLogRemainderDifference.wienerNorm_nonneg ρ 2 _
  have hP := mul_le_mul hR1.2.1 hR2.2 hNN (by positivity : 0≤(9/4:ℝ)*‖g‖)
  have hScaled := mul_le_mul_of_nonneg_left hP (by positivity : 0≤132* |ε| *phase ρ^2)
  have hb : wienerNorm ρ 1 (fullCoefficients hρ ε g) ≤
      132* |ε| *phase ρ^2*wienerNorm ρ 1 (radialCoefficients hρ g)*wienerNorm ρ 2 (radialCoefficients hρ g) := hN.2
  have hpos := mul_nonneg (mul_nonneg (abs_nonneg ε) (sq_nonneg (phase ρ)))
    (mul_nonneg (norm_nonneg g) hRaw)
  exact ⟨hN.1,by nlinarith only [hb,hScaled,hpos]⟩

theorem full_difference {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : low g=0) (hhl : low h=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) h m‖)) :
    Summable (fun m => weight ρ 1 m*‖(fullCoefficients hρ ε g-fullCoefficients hρ ε h) m‖) ∧
      wienerNorm ρ 1 (fullCoefficients hρ ε g-fullCoefficients hρ ε h) ≤
        65536* |ε| *phase ρ^2*((‖g‖+‖h‖)*wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
          (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖) := by
  have hG1 := radial_first_order hρ g hg
  have hH1 := radial_first_order hρ h hh
  have hG2 := radial_second_order hρ g hg hgl hg2
  have hH2 := radial_second_order hρ h hh hhl hh2
  have hD1 := radial_difference_first_order hρ g h hg hh
  have hD2 := radial_difference_second_order hρ g h hg hh hgl hhl hg2 hh2
  have hN := AreaNormalRemainderDifference.weighted_difference hρ hG2.1 hH2.1 hG1.2.2 hH1.2.2 ε
  have hNN := RegularLogRemainderDifference.wienerNorm_nonneg
  have hS1 : wienerNorm ρ 1 (radialCoefficients hρ g)+wienerNorm ρ 1 (radialCoefficients hρ h) ≤
      (9/4:ℝ)*(‖g‖+‖h‖) := (add_le_add hG1.2.1 hH1.2.1).trans_eq (by ring)
  have hS2 : wienerNorm ρ 2 (radialCoefficients hρ g)+wienerNorm ρ 2 (radialCoefficients hρ h) ≤
      (33/8:ℝ)*(wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h)) :=
    (add_le_add hG2.2 hH2.2).trans_eq (by ring)
  have hP1 := mul_le_mul hS1 hD2.2 (hNN ρ 2 _) (by positivity : 0≤(9/4:ℝ)*(‖g‖+‖h‖))
  have hR := add_nonneg (hNN ρ 2 (coefficients (weight ρ 1) g)) (hNN ρ 2 (coefficients (weight ρ 1) h))
  have hP2 := mul_le_mul hS2 hD1.2 (hNN ρ 1 _) (mul_nonneg (by norm_num : (0:ℝ)≤33/8) hR)
  have hnum := tame_numeric (add_nonneg (norm_nonneg g) (norm_nonneg h)) hR (norm_nonneg (g-h))
    (hNN ρ 2 (coefficients (weight ρ 1) (g-h))) (by linarith only [hg,hh])
  have hArg := (add_le_add hP1 hP2).trans hnum
  have hScale := mul_le_mul_of_nonneg_left hArg (by positivity : 0≤2048* |ε| *phase ρ^2)
  have hb : wienerNorm ρ 1 (fullCoefficients hρ ε g-fullCoefficients hρ ε h) ≤
      2048* |ε| *phase ρ^2*((wienerNorm ρ 1 (radialCoefficients hρ g)+wienerNorm ρ 1 (radialCoefficients hρ h))*
        wienerNorm ρ 2 (radialCoefficients hρ g-radialCoefficients hρ h)+
          (wienerNorm ρ 2 (radialCoefficients hρ g)+wienerNorm ρ 2 (radialCoefficients hρ h))*
            wienerNorm ρ 1 (radialCoefficients hρ g-radialCoefficients hρ h)) := hN.2
  refine ⟨hN.1,?_⟩
  exact (hb.trans hScale).trans_eq (by ring)

theorem reduced_bound {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖)) :
    Summable (fun m => weight ρ 1 m*‖reducedCoefficients hρ ε g m‖) ∧
      wienerNorm ρ 1 (reducedCoefficients hρ ε g) ≤
        2048* |ε| *phase ρ^2*‖g‖*wienerNorm ρ 2 (coefficients (weight ρ 1) g) := by
  have hB := full_bound hρ ε g hg hgl hg2
  have hM := high_weighted ρ 1 hB.1
  exact ⟨hM.1,hM.2.trans hB.2⟩

theorem reduced_difference {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64) (hgl : low g=0) (hhl : low h=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hh2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) h m‖)) :
    Summable (fun m => weight ρ 1 m*‖(reducedCoefficients hρ ε g-reducedCoefficients hρ ε h) m‖) ∧
      wienerNorm ρ 1 (reducedCoefficients hρ ε g-reducedCoefficients hρ ε h) ≤
        65536* |ε| *phase ρ^2*((‖g‖+‖h‖)*wienerNorm ρ 2 (coefficients (weight ρ 1) (g-h))+
          (wienerNorm ρ 2 (coefficients (weight ρ 1) g)+wienerNorm ρ 2 (coefficients (weight ρ 1) h))*‖g-h‖) := by
  have hB := full_difference hρ ε g h hg hh hgl hhl hg2 hh2
  have hM := high_weighted ρ 1 hB.1
  rw [highCoefficients_sub] at hM
  exact ⟨hM.1,hM.2.trans hB.2⟩


theorem reduced_eq_actual_high {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖)) :
    coefficients (weight ρ 1)
      (high (ofCoefficients (weight_pos ρ 1) (fullCoefficients hρ ε g) (full_bound hρ ε g hg hgl hg2).1))=
        reducedCoefficients hρ ε g := actual_high ρ 1 _

theorem reduced_low_zero {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (m : ℤ) (hm : m∈lowSet) :
    reducedCoefficients hρ ε g m=0 := by
  exact indicator_of_notMem (by simpa only [mem_compl_iff,not_not] using hm) _

theorem full_actual_value {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hr : WienerReality.reality g=g) (θ : ℝ) :
    profile (radialCoefficients hρ g) θ * inner ℝ
      (RadialNormalProjection.normal (profile (radialCoefficients hρ g) θ)
        (deriv (profile (radialCoefficients hρ g)) θ) (Euler.kernelCircle 1 θ))
      (Euler.canonicalVelocity ((RadialDomain.domain (profile (radialCoefficients hρ g))).indicator (fun _ => ε/Real.pi))
        (RadialDomain.contour (profile (radialCoefficients hρ g)) θ))-
      (angular (diagonal ε (areaCoefficients hρ g)) θ).re=(angular (fullCoefficients hρ ε g) θ).re := by
  rw [areaCoefficients_eq]
  exact AreaNormalRemainder.actual_normal_velocity hρ (radial_second_order hρ g hg hgl hg2).1
    (radial_first_order hρ g hg).2.2 (radial_reality hρ g hg hr) ε θ


theorem convolution_reality {F G : ℤ → ℂ} (hF : Summable (fun m => ‖F m‖))
    (hG : Summable (fun m => ‖G m‖)) (hFr : ∀ m, F (-m)=star (F m)) (hGr : ∀ m, G (-m)=star (G m)) (m : ℤ) :
    WienerConvolution.convolution F G (-m)=star (WienerConvolution.convolution F G m) := by
  have hrF : WienerReality.coefficientReflection F=F := by funext n; simp only [WienerReality.coefficientReflection,hFr,star_star]
  have hrG : WienerReality.coefficientReflection G=G := by funext n; simp only [WienerReality.coefficientReflection,hGr,star_star]
  have hh := WienerReality.coefficientReflection_convolution hF hG
  rw [hrF,hrG] at hh
  have hm := congrFun hh (-m)
  simpa only [WienerReality.coefficientReflection,neg_neg] using hm.symm

theorem boundedPart_reality (ε : ℝ) {F : ℤ → ℂ} (hF : ∀ m, F (-m)=star (F m)) (m : ℤ) :
    AreaLinearCommutator.boundedPart ε F (-m)=star (AreaLinearCommutator.boundedPart ε F m) := by
  simp [AreaLinearCommutator.boundedPart,Int.sign_neg,hF]

theorem commutator_reality {ρ : ℝ} (hρ : 0≤ρ) {F : ℤ → ℂ}
    (hF : Summable (fun m => weight ρ 1 m*‖F m‖)) (hFr : ∀ m, F (-m)=star (F m)) (ε : ℝ) (m : ℤ) :
    AreaLinearCommutator.commutator ε F (-m)=star (AreaLinearCommutator.commutator ε F m) := by
  have hFn := (CircularLogSeriesVelocity.summability_of_weighted hρ hF).1
  have hB := AreaLinearCommutator.boundedPart_weighted ρ 1 ε hF
  have hBn := (CircularLogSeriesVelocity.summability_of_weighted hρ hB.1).1
  have hC := convolution_reality hFn hBn hFr (boundedPart_reality ε hFr) m
  have hFF := convolution_reality hFn hFn hFr hFr
  rw [AreaLinearCommutator.commutator_eq_bounded hρ hF ε]
  simp only [AreaLinearCommutator.boundedCommutator,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    hC,boundedPart_reality ε hFF,star_sub,star_mul]
  norm_num
  ring

theorem full_reality {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hr : WienerReality.reality g=g) (m : ℤ) :
    fullCoefficients hρ ε g (-m)=star (fullCoefficients hρ ε g m) := by
  have hR1 := radial_first_order hρ g hg
  have hR2 := radial_second_order hρ g hg hgl hg2
  have hRr := radial_reality hρ g hg hr
  have hRn := (CircularLogSeriesVelocity.summability_of_weighted hρ hR1.1).1
  have hN := RadialNormalRemainder.weighted_bound hρ hR2.1 hR1.2.2 ε
  have hNn := (CircularLogSeriesVelocity.summability_of_weighted hρ hN.1).1
  have hNr := RadialNormalRemainderReality.coefficients_reality hρ hR2.1 hR1.2.2 hRr ε
  have hC := convolution_reality hRn hNn hRr hNr m
  have hB := commutator_reality hρ hR1.1 hRr ε m
  simp only [fullCoefficients,AreaNormalRemainder.coefficients,Pi.add_apply,hNr,hC,hB,star_add]

theorem reduced_reality {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (g : E) (hg : ‖g‖≤1/64) (hgl : low g=0)
    (hg2 : Summable (fun m => weight ρ 2 m*‖coefficients (weight ρ 1) g m‖))
    (hr : WienerReality.reality g=g) (m : ℤ) :
    reducedCoefficients hρ ε g (-m)=star (reducedCoefficients hρ ε g m) := by
  have he : -m∈lowSetᶜ ↔ m∈lowSetᶜ := by
    rw [mem_high_iff,mem_high_iff]
    simp only [Int.cast_neg,abs_neg]
  by_cases hm : m∈lowSetᶜ
  · have hnm := he.mpr hm
    simpa only [reducedCoefficients,highCoefficients,indicator_of_mem hm,indicator_of_mem hnm] using
      full_reality hρ ε g hg hgl hg2 hr m
  · have hnm : -m∉lowSetᶜ := fun h => hm (he.mp h)
    simp only [reducedCoefficients,highCoefficients,indicator_of_notMem hm,indicator_of_notMem hnm,star_zero]

end EulerLean.Patch.ChartAreaNormalRemainder
