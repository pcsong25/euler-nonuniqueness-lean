/-
Actual finite Fourier exterior field, source PDF85-86.
Both tested normal rows are genuinely Haar integrable BEFORE subtracting
their Fourier integrals. The proved physical center/graph normal estimate
then bounds every actual coefficient. A finite weighted sum gives an honest
N-dependent joint Lipschitz bound for the already defined exteriorField.
The physical core-time centroid component retains its actual extra eta.
No assigned forcing array, mean/normal Lipschitz estimate, prescribed center,
time regularity, Galerkin solution or cutoff-uniform estimate is assumed.
-/
import EulerLean.Patch.RadialNormalGraphLipschitz
import EulerLean.Patch.WienerCoupledGalerkin

noncomputable section
namespace EulerLean.Patch.WienerExteriorGalerkinLipschitz
open Set MeasureTheory Metric Euler RadialExteriorOperator WienerCoupledGalerkin CircularMultiplier
open WienerFiniteHighBand WeightedWienerSpace FourierReconstruction FourierRadialConstraints
private local instance twoPiPositive : Fact (0<2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "𝕋" => AddCircle (2*Real.pi)
local notation "Haar" => (AddCircle.haarAddCircle:Measure 𝕋)
local notation "E" => Space ℤ

def bandWeight (ρ : ℝ) (N : ℕ) : ℝ := ∑ m∈band N,weight ρ 1 m

theorem bandWeight_nonneg (ρ : ℝ) (N : ℕ) : 0≤bandWeight ρ N :=
  Finset.sum_nonneg (fun m _ => (weight_pos ρ 1 m).le)

theorem fourier_difference_bound {F G : 𝕋 → ℂ} (hF : Integrable F Haar) (hG : Integrable G Haar)
    {D : ℝ} (hD : ∀ θ,‖F θ-G θ‖≤D) (m : ℤ) :
    ‖fourierCoeff F m-fourierCoeff G m‖≤D := by
  simp only [fourierCoeff]
  rw [← integral_sub (hF.fourier_smul (-m)) (hG.fourier_smul (-m))]
  have hb (θ : 𝕋) : ‖fourier (-m) θ • F θ-fourier (-m) θ • G θ‖≤D := by
    rw [← smul_sub,norm_smul]
    simpa only [fourier_apply,Circle.norm_coe,one_mul] using hD θ
  simpa using norm_integral_le_of_norm_le_const (μ := Haar) (Filter.Eventually.of_forall hb)

theorem finite_norm_difference {ρ : ℝ} (hρ : 0≤ρ) (η : ℝ) (V : Plane → Plane)
    (N : ℕ) (b c : Plane) (g h : E) {D : ℝ}
    (hD : ∀ m,‖fourierCoeff (fun θ:𝕋 => (areaNormal η V b (graph hρ N g) θ:ℂ)) m-
      fourierCoeff (fun θ:𝕋 => (areaNormal η V c (graph hρ N h) θ:ℂ)) m‖≤D) :
    ‖exteriorField hρ η V N b g-exteriorField hρ η V N c h‖≤bandWeight ρ N*D := by
  rw [norm_eq_weighted_sum (weight_pos ρ 1),WienerTimeFourierLimit.coefficients_sub,
    coefficients_exteriorField,coefficients_exteriorField]
  have hz (m : ℤ) (hm : m∉band N) : weight ρ 1 m*
      ‖(exteriorCoefficients hρ η V N b g-exteriorCoefficients hρ η V N c h) m‖=0 := by
    simp only [Pi.sub_apply,exteriorCoefficients,truncate,indicator_of_notMem hm,sub_self,norm_zero,mul_zero]
  rw [tsum_eq_sum hz]
  calc
    _ ≤ ∑ m∈band N,weight ρ 1 m*D := by
      apply Finset.sum_le_sum
      intro m hm
      simp only [Pi.sub_apply,exteriorCoefficients,truncate,indicator_of_mem hm]
      exact mul_le_mul_of_nonneg_left (hD m) (weight_pos ρ 1 m).le
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem exterior_difference {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖exteriorField hρ η V N b g-exteriorField hρ η V N c h‖≤
      bandWeight ρ N*(192*A*(η*‖b-c‖+η^2*‖g-h‖)) := by
  have hpg := (norm_projection_le N g).trans hg
  have hph := (norm_projection_le N h).trans hh
  have hprg : WienerReality.reality (projection N g)=projection N g := by rw [projection_reflection,hgr]
  have hprh : WienerReality.reality (projection N h)=projection N h := by rw [projection_reflection,hhr]
  have hd (θ : 𝕋) := RadialNormalGraphLipschitz.chart_areaNormal_difference hρ (projection N g)
    (projection N h) hpg hph (projection_low N g) (projection_low N h) hprg hprh
    hS hconv hV hdiv hcurl hR hballb hballc hA hη hηR θ
  have hA0 : 0≤A := (norm_nonneg (fderiv ℝ V b)).trans (hA b (hballb (mem_closedBall_self hR.le)))
  have hp : ‖projection N g-projection N h‖≤‖g-h‖ := by
    rw [← map_sub]
    exact norm_projection_le N (g-h)
  have hb (θ : 𝕋) : ‖(areaNormal η V b (graph hρ N g) θ:ℂ)-
      (areaNormal η V c (graph hρ N h) θ:ℂ)‖≤192*A*(η*‖b-c‖+η^2*‖g-h‖) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (hd θ).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hp (sq_nonneg η))) (by positivity))
  have hfg := graph_data hρ N g hg
  have hfh := graph_data hρ N h hh
  have hiG := integrable_areaNormal hfg.1 hfg.2.2 hV.continuousOn hballb hη hηR
  have hiH := integrable_areaNormal hfh.1 hfh.2.2 hV.continuousOn hballc hη hηR
  exact finite_norm_difference hρ η V N b c g h (fourier_difference_bound hiG hiH hb)

theorem centroid_difference {ρ : ℝ} (hρ : 0≤ρ) (N : ℕ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖η • mean η V b (graph hρ N g)-η • mean η V c (graph hρ N h)‖≤
      A*η^2*‖b-c‖+48*A*η^3*‖g-h‖ := by
  have hpg := (norm_projection_le N g).trans hg
  have hph := (norm_projection_le N h).trans hh
  have hprg : WienerReality.reality (projection N g)=projection N g := by rw [projection_reflection,hgr]
  have hprh : WienerReality.reality (projection N h)=projection N h := by rw [projection_reflection,hhr]
  have hm := RadialMeanGraphLipschitz.chart_joint_difference hρ (projection N g) (projection N h)
    hpg hph (projection_low N g) (projection_low N h) hprg hprh
    hS hconv hV hdiv hcurl hR hballb hballc hA hη hηR
  have hA0 : 0≤A := (norm_nonneg (fderiv ℝ V b)).trans (hA b (hballb (mem_closedBall_self hR.le)))
  have hp : ‖projection N g-projection N h‖≤‖g-h‖ := by
    rw [← map_sub]
    exact norm_projection_le N (g-h)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hη.le]
  calc
    _ ≤ η*(η*A*‖b-c‖+48*A*η^2*‖projection N g-projection N h‖) :=
      mul_le_mul_of_nonneg_left hm hη.le
    _ ≤ η*(η*A*‖b-c‖+48*A*η^2*‖g-h‖) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))) hη.le
    _ = _ := by ring

theorem shape_difference {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (g h : E)
    (hg : ‖g‖≤1/64) (hh : ‖h‖≤1/64)
    (hgr : WienerReality.reality g=g) (hhr : WienerReality.reality h=h)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : Plane → Plane} (hV : DifferentiableOn ℝ V S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ V x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ V x)=0)
    {b c : Plane} {R A η : ℝ} (hR : 0<R) (hballb : closedBall b R⊆S) (hballc : closedBall c R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ V x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖shapeField hρ η ε V N b g-shapeField hρ η ε V N c h‖≤
      WienerSelfGalerkin.lipschitzConstant ρ ε N*‖g-h‖+
        bandWeight ρ N*(192*A*(η*‖b-c‖+η^2*‖g-h‖)) := by
  have hs := WienerSelfGalerkin.norm_selfField_sub_le hρ ε N g h hg hh
  have he := exterior_difference hρ N g h hg hh hgr hhr hS hconv hV hdiv hcurl
    hR hballb hballc hA hη hηR
  have hsplit : shapeField hρ η ε V N b g-shapeField hρ η ε V N c h=
      (WienerSelfGalerkin.selfField hρ ε N g-WienerSelfGalerkin.selfField hρ ε N h)+
        (exteriorField hρ η V N b g-exteriorField hρ η V N c h) := by
    dsimp only [shapeField]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hs he)

def jointConstant (ρ ε A η : ℝ) (N : ℕ) : ℝ :=
  (A*η^2+48*A*η^3)+(WienerSelfGalerkin.lipschitzConstant ρ ε N+
    bandWeight ρ N*(192*A*(η+η^2)))

theorem jointConstant_nonneg (ρ ε : ℝ) {A η : ℝ} (hA : 0≤A) (hη : 0≤η) (N : ℕ) :
    0≤jointConstant ρ ε A η N := by
  have hb := bandWeight_nonneg ρ N
  have hs := WienerSelfGalerkin.lipschitzConstant_nonneg ρ ε N
  unfold jointConstant
  positivity

theorem field_difference {ρ : ℝ} (hρ : 0≤ρ) (ε : ℝ) (N : ℕ) (a d : State N)
    (ha : ‖(a.2:E)‖≤1/64) (hd : ‖(d.2:E)‖≤1/64)
    (har : WienerReality.reality (a.2:E)=(a.2:E)) (hdr : WienerReality.reality (d.2:E)=(d.2:E))
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S) {V : ℝ → Plane → Plane} {ζ : ℝ}
    {R A η : ℝ} (hV : DifferentiableOn ℝ (V (η^2*ζ)) S)
    (hdiv : ∀ x∈S,PlanarDivCurl.divergenceMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hcurl : ∀ x∈S,PlanarConvection.curlMap (fderiv ℝ (V (η^2*ζ)) x)=0)
    (hR : 0<R) (hballa : closedBall a.1 R⊆S) (hballd : closedBall d.1 R⊆S)
    (hA : ∀ x∈S,‖fderiv ℝ (V (η^2*ζ)) x‖≤A) (hη : 0<η) (hηR : η≤R/4) :
    ‖field hρ η ε V N ζ a-field hρ η ε V N ζ d‖≤jointConstant ρ ε A η N*‖a-d‖ := by
  let Cb := A*η^2+48*A*η^3
  let Cs := WienerSelfGalerkin.lipschitzConstant ρ ε N+bandWeight ρ N*(192*A*(η+η^2))
  have hA0 : 0≤A := (norm_nonneg (fderiv ℝ (V (η^2*ζ)) a.1)).trans
    (hA a.1 (hballa (mem_closedBall_self hR.le)))
  have hCb : 0≤Cb := by dsimp only [Cb]; positivity
  have hCs : 0≤Cs := by
    have hb := bandWeight_nonneg ρ N
    have hs := WienerSelfGalerkin.lipschitzConstant_nonneg ρ ε N
    dsimp only [Cs]
    positivity
  have hdb : ‖a.1-d.1‖≤‖a-d‖ := norm_fst_le (a-d)
  have hdg : ‖(a.2:E)-(d.2:E)‖≤‖a-d‖ := norm_snd_le (a-d)
  have hc := centroid_difference hρ N (a.2:E) (d.2:E) ha hd har hdr
    hS hconv hV hdiv hcurl hR hballa hballd hA hη hηR
  have hs := shape_difference hρ ε N (a.2:E) (d.2:E) ha hd har hdr
    hS hconv hV hdiv hcurl hR hballa hballd hA hη hηR
  have hcb : ‖η • mean η (V (η^2*ζ)) a.1 (graph hρ N a.2)-
      η • mean η (V (η^2*ζ)) d.1 (graph hρ N d.2)‖≤Cb*‖a-d‖ := by
    exact hc.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hdb (by positivity))
      (mul_le_mul_of_nonneg_left hdg (by positivity))).trans_eq (by dsimp only [Cb]; ring))
  have hsb : ‖shapeField hρ η ε (V (η^2*ζ)) N a.1 a.2-
      shapeField hρ η ε (V (η^2*ζ)) N d.1 d.2‖≤Cs*‖a-d‖ := by
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left hdg (WienerSelfGalerkin.lipschitzConstant_nonneg ρ ε N))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hdb hη.le) (mul_le_mul_of_nonneg_left hdg (sq_nonneg η)))
          (by positivity : 0≤192*A)) (bandWeight_nonneg ρ N))
    exact hs.trans (hh.trans_eq (by dsimp only [Cs]; ring))
  change max _ _≤_
  apply max_le
  · exact hcb.trans (by
      change Cb*‖a-d‖≤(Cb+Cs)*‖a-d‖
      nlinarith only [mul_nonneg hCs (norm_nonneg (a-d))])
  · exact hsb.trans (by
      change Cs*‖a-d‖≤(Cb+Cs)*‖a-d‖
      nlinarith only [mul_nonneg hCb (norm_nonneg (a-d))])

end EulerLean.Patch.WienerExteriorGalerkinLipschitz
