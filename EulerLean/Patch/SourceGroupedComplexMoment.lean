import EulerLean.Vortex.GeneralPairs
import EulerLean.Patch.SourceComplexCovariance

/-!
# Actual signed complex moments grouped into the two neutral pairs

Source PDF43--44,48. Existing GeneralPairs uses the literal pairs(0,2)
and(1,3), with their actual arithmetic midpoints m1,m2 and vectors d1,d2.
The signed centroid square moment is exactly
  2*Gamma*((m1-b)*d1+(m2-b)*d2).
The ACTUAL four-tag integral adds the complete original covariance pairs
Gamma*((C0-C2)+(C1-C3)), where each Ci is its genuine centered complex
square integral. The actual point-moment error is at most abs(Gamma)
times the sum of ALL four original variances. Genuine weighted rows from
SourceComplexCovariance precede the finite moment algebra and norm bound.

The quantitative conclusion is the exact grouped bound
abs(Gamma)*(2*norm(m1-b)*norm(d1)+2*norm(m2-b)*norm(d2)+sumVar).
Actual centroids and covariances are original integral definitions; no
moment, first-center, covariance, pair geometry or growth oracle occurs.
The common physical center b is arbitrary and Gamma may be any real.
No zero-current-impulse or covariance equality is assumed. This is a
static complex-moment estimate, not a tensor, time jet, outgoing-pair
comparison, Gamma*d^2+Gamma^2*t bound or full5.14 multipole assertion.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceGroupedComplexMoment
open Set Filter MeasureTheory Euler CorrectedEnergyStatic Vortex ConfigurationField
open scoped ENNReal

theorem point_pair_identity (y : Configuration) (Γ : ℝ) (b : Plane) :
    (∑i:Fin 4,(Γ*strength i) • (y i-b)^2)=(2*Γ:ℝ) •
      ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y+(GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y) := by
  simp only [Fin.sum_univ_four,show strength (0:Fin 4)=(1:ℝ) from rfl,
    show strength (1:Fin 4)=(1:ℝ) from rfl,show strength (2:Fin 4)=(-1:ℝ) from rfl,
    show strength (3:Fin 4)=(-1:ℝ) from rfl]
  norm_num [GeneralPairs.m₁,GeneralPairs.d₁,GeneralPairs.m₂,GeneralPairs.d₂,Complex.real_smul]
  ring

private theorem covariance_pair_identity (C : Fin 4→Plane) (Γ : ℝ) :
    (∑i:Fin 4,(Γ*strength i) • C i)=Γ • ((C 0-C 2)+(C 1-C 3)) := by
  simp only [Fin.sum_univ_four,show strength (0:Fin 4)=(1:ℝ) from rfl,
    show strength (1:Fin 4)=(1:ℝ) from rfl,show strength (2:Fin 4)=(-1:ℝ) from rfl,
    show strength (3:Fin 4)=(-1:ℝ) from rfl,Complex.real_smul]
  push_cast
  ring

private theorem point_pair_norm_le (y : Configuration) (Γ : ℝ) (b : Plane) :
    ‖∑i:Fin 4,(Γ*strength i) • (y i-b)^2‖≤|Γ| *
      (2*‖GeneralPairs.m₁ y-b‖*‖GeneralPairs.d₁ y‖+
        2*‖GeneralPairs.m₂ y-b‖*‖GeneralPairs.d₂ y‖) := by
  rw [point_pair_identity,norm_smul,Real.norm_eq_abs,abs_mul,show |(2:ℝ)|=2 by norm_num]
  calc
    _≤(2*|Γ|)*(‖(GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y‖+
        ‖(GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y‖):=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _=_:=by rw [norm_mul,norm_mul];ring

theorem four_tag {μ : Fin 4→Plane→ℝ} (hTop : ∀i,MemLp (μ i) ⊤ volume)
    (hpos : ∀i,∀ᵐ x ∂(volume : Measure Plane),0≤μ i x) (hmass : ∀i,(∫x:Plane,μ i x)=1)
    {d : Plane} {R : ℝ}
    (hs : ∀i,∀ᵐ x ∂(volume : Measure Plane),x∉Metric.closedBall d R→μ i x=0) (Γ : ℝ) (b : Plane) :
    let w:=fun i:Fin 4=>Γ*strength i
    let ω:=ClusterEnergy.vorticity w μ
    let y:=fun i=>center (μ i)
    let C:=fun i=>∫x:Plane,μ i x • (x-center (μ i))^2
    let P:=(2*Γ:ℝ) • ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y+
      (GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y)
    (∀i,Integrable (fun x:Plane=>μ i x • (x-b)^2) volume ∧
      Integrable (fun x:Plane=>μ i x • (x-center (μ i))^2) volume ∧
      Integrable (fun x:Plane=>μ i x*‖x-center (μ i)‖^2) volume) ∧
    Integrable (fun x:Plane=>ω x • (x-b)^2) volume ∧
    (∫x:Plane,ω x • (x-b)^2)=P+Γ • ((C 0-C 2)+(C 1-C 3)) ∧
    ‖(∫x:Plane,ω x • (x-b)^2)-P‖≤|Γ| *(∑i:Fin 4,variance (μ i)) ∧
    ‖∫x:Plane,ω x • (x-b)^2‖≤|Γ| *
      (2*‖GeneralPairs.m₁ y-b‖*‖GeneralPairs.d₁ y‖+
        2*‖GeneralPairs.m₂ y-b‖*‖GeneralPairs.d₂ y‖+(∑i:Fin 4,variance (μ i))) := by
  dsimp only
  let w:=fun i:Fin 4=>Γ*strength i
  let ω:=ClusterEnergy.vorticity w μ
  let y:=fun i=>center (μ i)
  let C:=fun i=>∫x:Plane,μ i x • (x-center (μ i))^2
  let P:=(2*Γ:ℝ) • ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y+
    (GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y)
  let M:=∫x:Plane,ω x • (x-b)^2
  have hData:=SourceComplexCovariance.four_tag hTop hpos hmass hs Γ b
  have hEq : M=P+Γ • ((C 0-C 2)+(C 1-C 3)) := by
    dsimp only [M,ω,w]
    rw [hData.2.2.1,point_pair_identity,covariance_pair_identity]
  have hErr : ‖M-P‖≤|Γ| *(∑i:Fin 4,variance (μ i)) := by
    change ‖M-(2*Γ:ℝ) • ((GeneralPairs.m₁ y-b)*GeneralPairs.d₁ y+
      (GeneralPairs.m₂ y-b)*GeneralPairs.d₂ y)‖≤_
    rw [←point_pair_identity]
    exact hData.2.2.2
  have hP : ‖P‖≤|Γ| *
      (2*‖GeneralPairs.m₁ y-b‖*‖GeneralPairs.d₁ y‖+
        2*‖GeneralPairs.m₂ y-b‖*‖GeneralPairs.d₂ y‖) := by
    simpa only [point_pair_identity] using point_pair_norm_le y Γ b
  refine ⟨hData.1,hData.2.1,hEq,hErr,?_⟩
  calc
    ‖M‖=‖(M-P)+P‖:=by rw [sub_add_cancel]
    _≤‖M-P‖+‖P‖:=norm_add_le _ _
    _≤|Γ| *(∑i:Fin 4,variance (μ i))+|Γ| *
        (2*‖GeneralPairs.m₁ y-b‖*‖GeneralPairs.d₁ y‖+
          2*‖GeneralPairs.m₂ y-b‖*‖GeneralPairs.d₂ y‖):=add_le_add hErr hP
    _=_:=by ring

end EulerLean.Patch.SourceGroupedComplexMoment
