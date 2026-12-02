import EulerLean.Patch.PairVariance
import EulerLean.Patch.ClusterEnergy
import EulerLean.Vortex.SignedMoment

/-!
# Exact actual patch complex covariance and the signed four-tag moment

Source PDF18,43--44,48. Actual Top membership, AE probability data and a
finite carrier give all first/square/variance weighted integrability before
centering and integral algebra. Unit mass derives the zero centered first
moment. The complex square moment equals the actual centroid square plus
the actual centered complex covariance; its covariance norm is bounded by
the ORIGINAL scalar variance. No covariance identity or cap is assumed.

The whole signed source is literally Gamma*(+,+,-,-). Genuine component
row integrability precedes the signed finite integral split. The actual
moment equals its centroid moment PLUS all four signed complex covariances,
and its error is at most abs(Gamma) times the sum of actual variances.
Every covariance is retained; no radial symmetry, new disk, chart, zero
current impulse, pair geometry, phase, transport law or growth oracle is
inserted. This static lemma supplies the patch correction used in the
grouped neutral-pair moment argument; it does not prove temporal growth.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceComplexCovariance
open Set Filter MeasureTheory CorrectedEnergyStatic Vortex.ConfigurationField
open scoped ENNReal

theorem component {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐx∂(volume:Measure Plane),0≤μ x) (hmass:(∫x:Plane,μ x)=1)
    {d:Plane} {R:ℝ} (hs:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall d R→μ x=0) (b:Plane) :
    Integrable (fun x:Plane=>μ x • (x-b)^2) volume ∧
    Integrable (fun x:Plane=>μ x • (x-center μ)^2) volume ∧
    Integrable (fun x:Plane=>μ x*‖x-center μ‖^2) volume ∧
    (∫x:Plane,μ x • (x-b)^2)=(center μ-b)^2+(∫x:Plane,μ x • (x-center μ)^2) ∧
    ‖∫x:Plane,μ x • (x-center μ)^2‖≤variance μ := by
  have hB : Integrable (fun x:Plane=>μ x • (x-b)^2) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs ((continuous_id.sub continuous_const).pow 2).continuousOn
  have hC : Integrable (fun x:Plane=>μ x • (x-center μ)^2) volume :=
    CenteredDensityEstimate.integrable_weighted hTop hs ((continuous_id.sub continuous_const).pow 2).continuousOn
  obtain ⟨hμ,hV,hVar⟩:=PairVariance.integrable_centered_moments hTop hs (center μ)
  have hz : (∫x:Plane,μ x • (x-center μ))=0 := by
    simpa only [CorrectedEnergyStatic.center] using CenteredDensityEstimate.first_moment_centroid hTop hs hmass
  have hL : Integrable (fun x:Plane=>(2:Plane)*(center μ-b)*(μ x • (x-center μ))) volume:=hV.const_mul _
  have hK : Integrable (fun x:Plane=>μ x • (center μ-b)^2) volume:=hμ.smul_const _
  have hSum : Integrable (fun x:Plane=>μ x • (x-center μ)^2+
      (2:Plane)*(center μ-b)*(μ x • (x-center μ))) volume := hC.add hL
  have hEq : (∫x:Plane,μ x • (x-b)^2)=(center μ-b)^2+(∫x:Plane,μ x • (x-center μ)^2) := by
    calc
      _=∫x:Plane,(μ x • (x-center μ)^2+(2:Plane)*(center μ-b)*(μ x • (x-center μ)))+
          μ x • (center μ-b)^2 := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hp : (x-b)^2=(x-center μ)^2+(2:Plane)*(center μ-b)*(x-center μ)+(center μ-b)^2:=by ring
        rw [hp,smul_add,smul_add,mul_smul_comm]
      _=(∫x:Plane,μ x • (x-center μ)^2)+(2:Plane)*(center μ-b)*(∫x:Plane,μ x • (x-center μ))+
          (∫x:Plane,μ x) • (center μ-b)^2 := by
        rw [integral_add hSum hK,integral_add hC hL,integral_const_mul,integral_smul_const]
      _=_ := by rw [hz,hmass,mul_zero,add_zero,one_smul,add_comm]
  refine ⟨hB,hC,hVar,hEq,?_⟩
  apply norm_integral_le_of_norm_le hVar
  filter_upwards [hpos] with x hx
  rw [norm_smul,Real.norm_of_nonneg hx,norm_pow]

theorem four_tag {μ:Fin 4→Plane→ℝ} (hTop:∀i,MemLp (μ i) ⊤ volume)
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ i x) (hmass:∀i,(∫x:Plane,μ i x)=1)
    {d:Plane} {R:ℝ} (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall d R→μ i x=0)
    (Γ:ℝ) (b:Plane) :
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    (∀i,Integrable (fun x:Plane=>μ i x • (x-b)^2) volume ∧
      Integrable (fun x:Plane=>μ i x • (x-center (μ i))^2) volume ∧
      Integrable (fun x:Plane=>μ i x*‖x-center (μ i)‖^2) volume) ∧
    Integrable (fun x:Plane=>ω x • (x-b)^2) volume ∧
    (∫x:Plane,ω x • (x-b)^2)=
      (∑i:Fin 4,w i • (center (μ i)-b)^2)+
      (∑i:Fin 4,w i • (∫x:Plane,μ i x • (x-center (μ i))^2)) ∧
    ‖(∫x:Plane,ω x • (x-b)^2)-(∑i:Fin 4,w i • (center (μ i)-b)^2)‖≤
      |Γ| *(∑i:Fin 4,variance (μ i)) := by
  dsimp only
  let w:=fun i:Fin 4=>Γ*strength i
  let ω:=ClusterEnergy.vorticity w μ
  have hData (i:Fin 4):=component (hTop i) (hpos i) (hmass i) (hs i) b
  have hRows (i:Fin 4):Integrable (fun x:Plane=>w i • (μ i x • (x-b)^2)) volume:=
    (hData i).1.smul (w i)
  have hPoint (x:Plane) : ω x • (x-b)^2=∑i:Fin 4,w i • (μ i x • (x-b)^2) := by
    simp only [ω,ClusterEnergy.vorticity,Finset.sum_smul,smul_smul]
  have hWhole : Integrable (fun x:Plane=>ω x • (x-b)^2) volume :=
    (integrable_finsetSum Finset.univ (fun i _=>hRows i)).congr
      (Eventually.of_forall fun x=>(hPoint x).symm)
  have hEq : (∫x:Plane,ω x • (x-b)^2)=
      (∑i:Fin 4,w i • (center (μ i)-b)^2)+
      (∑i:Fin 4,w i • (∫x:Plane,μ i x • (x-center (μ i))^2)) := by
    calc
      _=∑i:Fin 4,w i • (∫x:Plane,μ i x • (x-b)^2) := by
        simp_rw [hPoint]
        rw [integral_finsetSum Finset.univ (fun i _=>hRows i)]
        simp only [integral_smul]
      _=_ := by
        simp_rw [(hData _).2.2.2.1,smul_add]
        exact Finset.sum_add_distrib
  refine ⟨fun i=>⟨(hData i).1,(hData i).2.1,(hData i).2.2.1⟩,hWhole,hEq,?_⟩
  rw [hEq,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  calc
    _≤∑i:Fin 4,|Γ| *variance (μ i) := by
      apply Finset.sum_le_sum
      intro i _
      have hAbs : |strength i|=1 := by fin_cases i <;> norm_num [strength]
      rw [norm_smul,Real.norm_eq_abs,show |w i|=|Γ| by simp only [w,abs_mul,hAbs,mul_one]]
      exact mul_le_mul_of_nonneg_left (hData i).2.2.2.2 (abs_nonneg Γ)
    _=_ := (Finset.mul_sum _ _ _).symm

end EulerLean.Patch.SourceComplexCovariance
