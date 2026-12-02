import EulerLean.Patch.MaterialReceiverExpandingEquation
import EulerLean.Scales.ReceiverComparisonMargins

/-! The four physical comparison terms in (5.20) and their integrated
cost on a common receiver interval, printed pp. 52–57. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialReceiverComparisonBound
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField HierarchyNormalizedRemoteSplit
open FullChartSmooth SourceNormalizationJetsC1 CanonicalSpatialRescaling CorrectedEnergyStatic
open SourceQuadraticShapeDifference HierarchyQuietSelectedLowerCoordinateC1 WeightedWienerSpace
open SelectedFineTriangularWeightedRemainderHelper MaterialReceiverExpandingEquation
open scoped Topology ENNReal

private theorem expanding_le (z : SourceShapeProjection.Shape) : |z.2.1| ≤ ‖z‖ :=
  (norm_fst_le z.2).trans (norm_snd_le z)

private theorem reference_feedback {b : ℝ} {p q : FullChartSmooth.Parameters}
    (hb : |SourceSaddleRateDifference.coefficientA p.1 q.1|+
      |SourceSaddleRateDifference.coefficientU p.1 q.1|+|SourceSaddleRateDifference.coefficientV p.1 q.1| ≤ b) :
    |q.1.2.1*(SourceSaddleRateDifference.coefficientV p.1 q.1*(p.1.2.2-q.1.2.2)+
      SourceSaddleRateDifference.coefficientA p.1 q.1*(p.1.1-q.1.1))| ≤ b*|q.1.2.1| *‖p-q‖ := by
  let BA := SourceSaddleRateDifference.coefficientA p.1 q.1
  let BV := SourceSaddleRateDifference.coefficientV p.1 q.1
  have hA : |p.1.1-q.1.1| ≤ ‖p-q‖ := (norm_fst_le (p-q).1).trans (norm_fst_le (p-q))
  have hV : |p.1.2.2-q.1.2.2| ≤ ‖p-q‖ := (norm_snd_le (p-q).1.2).trans ((norm_snd_le (p-q).1).trans (norm_fst_le (p-q)))
  have hCol : |BV|+|BA| ≤ b := by
    dsimp only [BV,BA]; linarith only [hb,abs_nonneg (SourceSaddleRateDifference.coefficientU p.1 q.1)]
  rw [abs_mul]
  calc
    _ ≤ |q.1.2.1| *(|BV*(p.1.2.2-q.1.2.2)|+|BA*(p.1.1-q.1.1)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |q.1.2.1| *((|BV|+|BA|)*‖p-q‖) := by
      rw [abs_mul,abs_mul,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hV (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hA (abs_nonneg _))) (abs_nonneg _)
    _ ≤ |q.1.2.1| *(b*‖p-q‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCol (norm_nonneg _)) (abs_nonneg _)
    _ = _ := by ring

/-- The actual four comparison terms satisfy the pointwise estimate
(5.20), with uniform constants independent of receiver, cutoff, stage
length, or the two transported histories. -/
theorem exists_bound {Cf Cq Cshape Cevt Cy Cv B : ℝ} (hf : 0 ≤ Cf) (hcq : 0 ≤ Cq)
    (hshape : 0 ≤ Cshape) (hevt : 0 ≤ Cevt) (hy : 0 ≤ Cy) (hv : 0 ≤ Cv) :
    ∃ K ≥ (1:ℝ), ∀ (q L κ Λ te s : ℝ) (k N : ℕ) (Ω : Fin 2 → ℝ → Plane → ℝ)
      (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ)
      (G : Fin k → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let t := time te (tau q L k) s
    let φ := Φ (Fin.last k)
    let p := fun h => actualParameters q L (μ h) k (φ h) t
    let w := ReferenceBox.width q L k
    let α := positionRatio q L k
    let age := t/tau q L k
    let E := ‖p 1-p 0‖+coordinateMaximum q L κ Λ μ k Φ G t
    let X := ‖α⁻¹ • ((p 1).2.2-(p 0).2.2)‖
    0 ≤ t → (∀ h, (p h).1 ∈ smallSaddleBox) → |(p 0).1.2.1| ≤ |B| *w →
    (∀ h, (∑ i : Fin 4, variance (μ h k i t)) ≤ 8*Cv*(a q L k)^2) →
    FineWeightedRemainderData Cf Cq Cshape Cevt Cy q L κ Λ t k N Ω μ Φ G →
    |comparison q L te k Ω μ φ s| ≤ K*(w*(1+age)*E+α^2*(Cevt*α^2*age*X+X^2)+(eta q L k)^2) := by
  obtain ⟨b,hb,hCol⟩ := SourceSaddleRateDifference.exists_bound
  let Kx := b*|B|+2*Cq*Cevt+Cshape*(32+135168*(5+4*Cy))
  let Ky := 2*Cq
  let Kv := 135168*(Cf*‖CenteredChart.axesCLM‖)*Cv
  let K := 1+Kx+Ky+Kv
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hx₀ : 0 ≤ Kx := by dsimp only [Kx]; positivity
  have hy₀ : 0 ≤ Ky := by dsimp only [Ky]; positivity
  have hv₀ : 0 ≤ Kv := by dsimp only [Kv]; positivity
  refine ⟨K,by dsimp only [K]; linarith only [hx₀,hy₀,hv₀],?_⟩
  intro q L κ Λ te s k N Ω μ Φ G
  dsimp only
  let t := time te (tau q L k) s
  let φ := Φ (Fin.last k)
  let p := fun h => actualParameters q L (μ h) k (φ h) t
  let α := positionRatio q L k
  let A := tau q L k*(Scales.h L)^beta q
  let w := ReferenceBox.width q L k
  let age := t/tau q L k
  let Ef := ‖p 1-p 0‖
  let El := coordinateMaximum q L κ Λ μ k Φ G t
  let ξ := ‖α⁻¹ • ((p 1).2.2-(p 0).2.2)‖
  let E := w*(1+age)*(Ef+El)
  let Y := α^2*(Cevt*α^2*age*ξ+ξ^2)
  let η := eta q L k
  let V := HierarchyNthSourceGradientClock.varianceFactor q L k (fun i => μ 0 k i t) (fun i => μ 1 k i t)
  let Q := coordinateError (p 1)-coordinateError (p 0)
  let lp := fun h => nativeProjection q L t k (μ h) (φ h) (lower q L k strength (μ h))
  let Z := lp 1-lp 0
  let P := patchAt q L t k (Ω 1) (μ 1) (φ 1)-patchAt q L t k (Ω 0) (μ 0) (φ 0)
  let D := (p 0).1.2.1*(SourceSaddleRateDifference.coefficientV (p 1).1 (p 0).1*((p 1).1.2.2-(p 0).1.2.2)+
    SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*((p 1).1.1-(p 0).1.1))
  intro ht hBox hQuiet hVar hFine
  have hA : 0 ≤ A := mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)
  have hAw : A ≤ w := le_add_of_nonneg_right (sq_nonneg η)
  have hw : 0 ≤ w := hA.trans hAw
  have hAge : 0 ≤ age := div_nonneg ht (tau_pos q L k).le
  have hef : 0 ≤ Ef := norm_nonneg _
  have hel : 0 ≤ El := by unfold El coordinateMaximum; positivity
  have hξ : 0 ≤ ξ := norm_nonneg _
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hEf : w*Ef ≤ E := by
    calc
      _ = w*1*Ef := by ring
      _ ≤ w*(1+age)*(Ef+El) := mul_le_mul (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hAge) hw)
        (le_add_of_nonneg_right hel) hef (by positivity)
  have hXf : A*age*Ef ≤ E := mul_le_mul (mul_le_mul hAw (le_add_of_nonneg_left zero_le_one) hAge hw)
    (le_add_of_nonneg_right hel) hef (by positivity)
  have hAf : A*Ef ≤ E := (mul_le_mul_of_nonneg_right hAw hef).trans hEf
  have hAl : A*El ≤ E := by
    calc
      _ = A*1*El := by ring
      _ ≤ w*(1+age)*(Ef+El) := mul_le_mul (mul_le_mul hAw (le_add_of_nonneg_right hAge) zero_le_one hw)
        (le_add_of_nonneg_left hef) hel (by positivity)
  have hD : |D| ≤ b*|B| *E := by
    apply (reference_feedback (hCol (p 1).1 (hBox 1) (p 0).1 (hBox 0)).2.1).trans
    calc
      _ ≤ b*(|B| *w)*Ef := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQuiet hb₀) hef
      _ = (b*|B|)*(w*Ef) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEf (mul_nonneg hb₀ (abs_nonneg _))
  have hQ : ‖Q‖ ≤ 2*Cq*(Y+Cevt*A*age*Ef) := hFine.2.1
  have hZ : ‖Z‖ ≤ Cshape*(32*A*Ef+135168*A*(5+4*Cy)*El) := hFine.2.2.1
  have hP : ‖P‖ ≤ 8448*(Cf*‖CenteredChart.axesCLM‖)*η^2*V := hFine.2.2.2.1
  have hV : V ≤ 16*Cv := by
    unfold V HierarchyNthSourceGradientClock.varianceFactor
    apply (div_le_iff₀ (sq_pos_of_pos (a_pos q L k))).mpr
    nlinarith only [hVar 0,hVar 1]
  have hQ' : |Q.2.1| ≤ Ky*Y+2*Cq*Cevt*E := by
    apply ((expanding_le Q).trans hQ).trans
    dsimp only [Ky]; nlinarith only [mul_le_mul_of_nonneg_left hXf (by positivity : 0 ≤ 2*Cq*Cevt)]
  have hZ' : |Z.2.1| ≤ Cshape*(32+135168*(5+4*Cy))*E := by
    apply ((expanding_le Z).trans hZ).trans
    nlinarith only [mul_le_mul_of_nonneg_left hAf (by positivity : 0 ≤ 32*Cshape),
      mul_le_mul_of_nonneg_left hAl (by positivity : 0 ≤ 135168*Cshape*(5+4*Cy))]
  have hP' : |P.2.1| ≤ Kv*η^2 := by
    apply ((expanding_le P).trans hP).trans
    dsimp only [Kv]
    nlinarith only [mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 8448*(Cf*‖CenteredChart.axesCLM‖)*η^2)]
  change |D+Q.2.1+Z.2.1+P.2.1| ≤ K*(E+Y+η^2)
  have hSum := (abs_add_le (D+Q.2.1+Z.2.1) P.2.1).trans
    (add_le_add ((abs_add_le (D+Q.2.1) Z.2.1).trans (add_le_add ((abs_add_le D Q.2.1).trans (add_le_add hD hQ')) hZ')) hP')
  apply hSum.trans
  calc
    _ = Kx*E+Ky*Y+Kv*η^2 := by dsimp only [Kx]; ring
    _ ≤ K*E+K*Y+K*η^2 := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hy₀,hv₀]) hE)
        (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hx₀,hv₀]) hY))
        (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hx₀,hy₀]) (sq_nonneg _))
    _ = _ := by ring

private theorem weighted_point {K C w p₂ age E ξ v m T H R : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hw : 0 ≤ w) (hp : 0 ≤ p₂) (hp₁ : p₂ ≤ 1) (hAge : 0 ≤ age)
    (hT : 1+age ≤ T) (hξ : 0 ≤ ξ) (hξ₁ : ξ ≤ 1) (hv : 0 ≤ v) (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (hE : m*E ≤ H) (hX : m*ξ ≤ H)
    (hR : R ≤ K*(w*(1+age)*E+p₂*(C*p₂*age*ξ+ξ^2)+v)) :
    m*R ≤ K*((w+p₂)*(1+C)*T*H+v) := by
  have hH : 0 ≤ H := (mul_nonneg hm hξ).trans hX
  have hT₁ : 1 ≤ T := (le_add_of_nonneg_right hAge).trans hT
  have hT₀ : 0 ≤ T := zero_le_one.trans hT₁
  have hXX : m*ξ^2 ≤ H := (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hξ₁ hξ] : ξ^2 ≤ ξ) hm).trans hX
  have hOne : C*p₂ ≤ C := mul_le_of_le_one_right hC hp₁
  have hEA : (1+age)*(m*E) ≤ T*H := (mul_le_mul_of_nonneg_left hE (by positivity)).trans
    (mul_le_mul_of_nonneg_right hT hH)
  have hXA : C*p₂*age*(m*ξ) ≤ C*T*H := (mul_le_mul_of_nonneg_left hX (by positivity)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hOne ((le_add_of_nonneg_left zero_le_one).trans hT) hAge hC) hH)
  have hM := mul_le_mul_of_nonneg_left hR hm
  calc
    _ ≤ m*(K*(w*(1+age)*E+p₂*(C*p₂*age*ξ+ξ^2)+v)) := hM
    _ = K*(w*((1+age)*(m*E))+p₂*(C*p₂*age*(m*ξ)+m*ξ^2)+m*v) := by ring
    _ ≤ K*(w*(T*H)+p₂*(C*T*H+H)+v) := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hEA hw) (mul_le_mul_of_nonneg_left (add_le_add hXA hXX) hp))
      (mul_le_of_le_one_left hv hm₁)) hK
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      have ht : H ≤ T*H := le_mul_of_one_le_left hH hT₁
      nlinarith only [mul_le_mul_of_nonneg_left ht hp,mul_nonneg (mul_nonneg (mul_nonneg hw hC) hT₀) hH]

open CurrentWeightedDifferenceIntegral
open ActualReceiverCenteredPaths HierarchyQuietSelectedCommonProjectionsC1 HierarchyQuietSelectedCommonLowerJetsC1

/-- The original jet gives L¹ of the full scalar error. Subtracting the
actual integrable inner error gives L¹ of the comparison term itself. -/
theorem comparison_integrable {q L T te S θ K a₀ C₀ : ℝ} {k N : ℕ} (hk : k ≤ N)
    (hT : 0 ≤ T) (hte : 0 ≤ te) (hS : 0 ≤ S) (hEnd : te+tau q L k*S ≤ T)
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {Φ : Fin (k+1) → Fin 2 → ℝ → ℝ} (hRows : ChartRows q L T k μ (Φ (Fin.last k)))
    (hClosed : ClosedParameterData q L T k μ Φ) (hJets : ActualParameterJetsData q L T k N Ω μ Φ)
    (u : ℝ → VortexState) (ha₀ : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (φQ : ℝ → ℝ) (hi : IntegrableOn (ActualReceiverInnerForcing.inner q L te N k μ (Φ (Fin.last k)) u θ φQ) (Icc 0 S)) :
    IntegrableOn (comparison q L te k Ω μ (Φ (Fin.last k))) (Icc 0 S) := by
  have hr := (MaterialReceiverExpandingEquation.full_remainder (θ:=θ) hk hT hte hS hEnd hRows hClosed hJets u ha₀ hSource φQ).2.2.2.2.1
  exact (hr.sub hi).congr (Filter.Eventually.of_forall (fun s => add_sub_cancel_right _ _))

/-- Integration of (5.20) on the same material receiver clock gives the
comparison part of (5.22). The two bounds from (5.24), the provisional
unit impulse bound and the true variance caps are kept explicit. A single
scale works for every prefix, label and cutoff at the fixed constants. -/
theorem on_schedule {q Cf Cq Cshape Cevt Cy Cv B Ccmp Cs tol : ℝ} (hq : 3 ≤ q)
    (hf : 0 ≤ Cf) (hcq : 0 ≤ Cq) (hshape : 0 ≤ Cshape) (hevt : 0 ≤ Cevt) (hy : 0 ≤ Cy)
    (hv : 0 ≤ Cv) (hcmp : 0 ≤ Ccmp) (hCs : 0 ≤ Cs) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ (k N : ℕ) (κ Λ te S EU : ℝ) (Ω : Fin 2 → ℝ → Plane → ℝ)
      (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (Φ : Fin (k+1) → Fin 2 → ℝ → ℝ)
      (G : Fin k → Fin 4 → Fin 2 → ℝ → Space ℤ),
    let τ := tau q L k
    let w := ReferenceBox.width q L k
    let α := positionRatio q L k
    let ε := epsilon q L k
    let η := eta q L k
    let t := time te τ
    let φ := Φ (Fin.last k)
    let p := fun h s => actualParameters q L (μ h) k (φ h) (t s)
    let E := fun s => ‖p 1 s-p 0 s‖+coordinateMaximum q L κ Λ μ k Φ G (t s)
    let X := fun s => ‖α⁻¹ • ((p 1 s).2.2-(p 0 s).2.2)‖
    let rate := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
    let R := comparison q L te k Ω μ φ
    0 ≤ te → te/τ ≤ 1 → 0 ≤ S → S ≤ Cs*(1+ell q L k) → 0 ≤ EU →
    IntegrableOn rate (Icc 0 S) → (∀ s ∈ Icc (0:ℝ) S, 0 ≤ rate s) → IntegrableOn R (Icc 0 S) →
    (∀ s ∈ Ioo (0:ℝ) S, (∀ h, (p h s).1 ∈ smallSaddleBox) ∧ |(p 0 s).1.2.1| ≤ |B| *w ∧
      (∀ h, (∑ i : Fin 4, variance (μ h k i (t s))) ≤ 8*Cv*(a q L k)^2) ∧
      FineWeightedRemainderData Cf Cq Cshape Cevt Cy q L κ Λ (t s) k N Ω μ Φ G ∧ X s ≤ 1 ∧
      weight rate s*E s ≤ Ccmp*(ε+η^2)*(1+EU) ∧ weight rate s*X s ≤ Ccmp*(ε+η^2)*(1+EU)) →
    IntegrableOn (fun s => weight rate s*|R s|) (Icc 0 S) ∧
    ∀ U ∈ Icc (0:ℝ) S, (∫ s in 0..U, weight rate s*|R s|)/ε ≤ tol*(1+EU) := by
  obtain ⟨K,hK,hBound⟩ := exists_bound (B:=B) hf hcq hshape hevt hy hv
  let D := K*(2*Ccmp*(1+Cevt)+1)*(2+Cs)^2
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hD : 0 < D := by dsimp only [D]; positivity
  filter_upwards [eventually_ge_atTop (Real.log 8),ReceiverComparisonMargins.comparison hq (div_pos htol hD) 2,
      variance_polynomial_uniformly_small hq 0 zero_lt_one] with L hL hPay hVar
  intro k N κ Λ te S EU Ω μ Φ G
  dsimp only
  let τ := tau q L k
  let w := ReferenceBox.width q L k
  let α := positionRatio q L k
  let ε := epsilon q L k
  let η := eta q L k
  let t := time te τ
  let φ := Φ (Fin.last k)
  let p := fun h s => actualParameters q L (μ h) k (φ h) (t s)
  let E := fun s => ‖p 1 s-p 0 s‖+coordinateMaximum q L κ Λ μ k Φ G (t s)
  let X := fun s => ‖α⁻¹ • ((p 1 s).2.2-(p 0 s).2.2)‖
  let rate := OriginalReceiverSignedPrefix.rate q L te k (μ 1) (μ 0)
  let R := comparison q L te k Ω μ φ
  let V := w+α^2+η^2/ε
  let T := (2+Cs)*(1+ell q L k)
  intro hte hAge₀ hS hSched hEU ha ha₀ hR hData
  have hτ : 0 < τ := tau_pos q L k
  have hε : 0 < ε := epsilon_pos (L_pos_of_log_eight_le hL) q k
  have hη : η^2 ≤ ε := by
    have hh := (hVar k).le
    simpa only [pow_zero,one_mul,div_le_iff₀ hε,one_mul,η,ε] using hh
  have hEll := ell_nonneg hq hL k
  have hST : 2+S ≤ T := by dsimp only [T]; nlinarith only [hSched,hEll]
  have hT : 1 ≤ T := by linarith only [hS,hST]
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hEU₁ : 1 ≤ 1+EU := le_add_of_nonneg_right hEU
  have hw : 0 ≤ w := add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hα₁ : α^2 ≤ 1 := pow_le_one₀ (positionRatio_pos q L k).le ((positionRatio_le_one_eighth hq hL k).trans (by norm_num))
  have hV : 0 ≤ V := add_nonneg (add_nonneg hw (sq_nonneg _)) (div_nonneg (sq_nonneg _) hε.le)
  have hWC : ContinuousOn (weight rate) (Icc (0:ℝ) S) := (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have hAbs : IntegrableOn (fun s => |R s|) (Icc 0 S) := hR.abs
  have hWI : IntegrableOn (fun s => weight rate s*|R s|) (Icc 0 S) := hAbs.continuousOn_mul hWC isCompact_Icc
  let F := K*(2*Ccmp*(1+Cevt)+1)*T*V*(1+EU)*ε
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hPoint (s : ℝ) (hs : s ∈ Ioo (0:ℝ) S) : weight rate s*|R s| ≤ F := by
    obtain ⟨hb,hqv,hvv,hfine,hx,hE,hX⟩ := hData s hs
    have hTime : t s/τ=te/τ+s := by dsimp only [t,time]; field_simp
    have ht : 0 ≤ t s := add_nonneg hte (mul_nonneg hτ.le hs.1.le)
    have hAge : 1+t s/τ ≤ T := by rw [hTime]; linarith only [hAge₀,hs.2.le,hST]
    have hm₀ : 0 ≤ weight rate s := (Real.exp_pos _).le
    have hm : weight rate s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (intervalIntegral.integral_nonneg hs.1.le (fun v hv => ha₀ v ⟨hv.1,hv.2.trans hs.2.le⟩)))
    have hRB := hBound q L κ Λ te s k N Ω μ Φ G ht hb hqv hvv hfine
    have hMajor := weighted_point hK₀ hevt hw (sq_nonneg α) hα₁ (div_nonneg ht hτ.le) hAge
      (show 0 ≤ X s from norm_nonneg _) hx (sq_nonneg η) hm₀ hm hE hX hRB
    have hH : Ccmp*(ε+η^2)*(1+EU) ≤ 2*Ccmp*ε*(1+EU) := by
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη hcmp) (zero_le_one.trans hEU₁)]
    have hbase : w+α^2 ≤ V := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hε.le)
    have hvr : η^2/ε ≤ V := le_add_of_nonneg_left (add_nonneg hw (sq_nonneg _))
    have hvarT : η^2 ≤ T*V*(1+EU)*ε := by
      rw [←div_le_iff₀ hε]
      exact hvr.trans ((le_mul_of_one_le_left hV hT).trans (le_mul_of_one_le_right (mul_nonneg hT₀ hV) hEU₁))
    apply hMajor.trans
    calc
      _ ≤ K*((V*(1+Cevt)*T)*(2*Ccmp*ε*(1+EU))+T*V*(1+EU)*ε) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbase (by positivity)) hT₀) hH
          (by positivity) (by positivity)) hvarT) hK₀
      _ = F := by dsimp only [F]; ring
  refine ⟨hWI,?_⟩
  intro U hU
  have hsub : Icc (0:ℝ) U ⊆ Icc 0 S := Icc_subset_Icc le_rfl hU.2
  have hAE : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Icc 0 U)), weight rate s*|R s| ≤ F := by
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact (ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo).mono (fun s hs => hPoint s ⟨hs.1,hs.2.trans_le hU.2⟩)
  have hInt := intervalIntegral.integral_mono_ae_restrict hU.1 ((intervalIntegrable_iff_integrableOn_Icc_of_le hU.1).mpr (hWI.mono_set hsub))
    (intervalIntegrable_const (c:=F)) hAE
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hInt
  have hP := (le_div_iff₀ hD).mp (hPay k)
  apply (div_le_iff₀ hε).mpr
  calc
    _ ≤ U*F := hInt
    _ ≤ T*F := mul_le_mul_of_nonneg_right (by linarith only [hU.2,hST]) hF
    _ = ((1+ell q L k)^2*V*D)*(1+EU)*ε := by dsimp only [F,T,D]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (zero_le_one.trans hEU₁)) hε.le

end EulerLean.Patch.MaterialReceiverComparisonBound
