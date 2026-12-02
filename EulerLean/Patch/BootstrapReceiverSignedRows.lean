import EulerLean.Patch.BootstrapReceiverTriangularBounds
import EulerLean.Patch.BootstrapTriangularIntegrals
import EulerLean.Patch.BootstrapImpulsePrice

/-! The actual three signed companion derivatives in (5.21) and the manuscript's
scaled fine maximum in its pointwise estimates. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapReceiverSignedRows
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapRegimeComparison Definition41
open SourceNormalizationJetsC1 HierarchyQuietSelectedLowerCoordinateC1 ReceiverFineWeightedIntegral
open BootstrapReceiverEquation BootstrapTriangularIntegrals BootstrapReceiverTriangularResidual ReceiverFineResidualPrice

def Jets {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (n:ℕ) (te s:ℝ) (Φ:Phases n) : Prop :=
  let μ:=canonicalTags h
  let Ω:=fun b=>(h.evolution b).vorticity
  let d:=actualDifference q L te n μ Φ
  HasDerivAt (fun z=>(d z).1.1) (actionForce q L te n N Ω μ Φ s) s ∧
    HasDerivAt (fun z=>(d z).1.2.2)
      (stableCoefficient q L te n μ Φ s*(d s).1.2.2+stableForce q L te n N Ω μ Φ s) s ∧
    HasDerivAt (fun z=>(d z).2.1) (phaseForce q L te n N Ω μ Φ s) s

theorem jets {q L te S s θ Ccol:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq} {r:Reference} {Φ:Phases n}
    (eqn:Equation h r n te S θ Φ) (rows:Coordinates h Ccol n te S Φ) (hs:s∈Ioo (0:ℝ) S) : Jets h n te s Φ := by
  let μ:=canonicalTags h
  let Ω:=fun b=>(h.evolution b).vorticity
  let p:=fun b=>actualParameters q L (μ b) n (Φ (Fin.last n) b) (time te (tau q L n) s)
  let d:=actualDifference q L te n μ Φ
  let b:=stableCoefficient q L te n μ Φ
  let V:=fun z=>(d z).1.2.2
  have tri:=(eqn.2.2.2.2.2 s hs).2
  refine ⟨tri.2.1,?_,(rows.2.1 s hs).2.2.1⟩
  have hv:=tri.2.2.2
  change HasDerivAt V (b s*V s-(p 0).1.2.2*
    (SourceSaddleRateDifference.coefficientU (p 1).1 (p 0).1*(d s).1.2.1+
      SourceSaddleRateDifference.coefficientA (p 1).1 (p 0).1*(d s).1.1)+
    (shapeTerms q L (time te (tau q L n) s) n N Ω μ Φ).1.2.2) s at hv
  convert hv using 1
  dsimp only [stableForce,p,d]
  ring

def Printed {q L:ℝ} {N:ℕ} {hq:1<q} (h:Pair q L N hq) (B:BootstrapRegimeComparison.Constants)
    (Mc Mr:ℝ) (n:ℕ) (Φ:Phases n) (G:Graphs n) (te s:ℝ) : Prop :=
  let τ:=tau q L n
  let t:=time te τ s
  let μ:=canonicalTags h
  let Ω:=fun b=>(h.evolution b).vorticity
  let d:=actualDifference q L te n μ Φ s
  let x:=positionRatio q L n
  let age:=te/τ+s
  let E:=BootstrapImpulsePrice.fineMaximum x d
  let El:=coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t
  let P:=BootstrapTriangularPrice.feedback (ReferenceBox.width q L n) x BootstrapQuietOffsetGrowth.coefficient
    age ‖x⁻¹ • d.2.2‖ E El (eta q L n)
  |MaterialReceiverExpandingEquation.comparison q L te n Ω μ (Φ (Fin.last n)) s|≤Mc*P ∧
    |stableForce q L te n N Ω μ Φ s|+|actionForce q L te n N Ω μ Φ s|+
      |(phaseTerms q L t n N Ω μ Φ).1|≤Mr*(P+epsilon q L n*(1+age)^4)

theorem printed {q L te s Mc Mr:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    {B:BootstrapRegimeComparison.Constants} {Φ:Phases n} {G:Graphs n} (h3:3≤q) (hL:Real.log 8≤L)
    (ht:0≤time te (tau q L n) s) (hMc:0≤Mc) (hMr:0≤Mr)
    (hcmp:BootstrapPhysicalComparison.Estimate h B Mc n Φ G te s)
    (haux:BootstrapReceiverTriangularBounds.Auxiliary h B Mr n Φ G te s) :
    Printed h B Mc Mr n Φ G te s := by
  let τ:=tau q L n
  let t:=time te τ s
  let x:=positionRatio q L n
  let d:=actualDifference q L te n (canonicalTags h) Φ s
  let w:=ReferenceBox.width q L n
  have hτ:0<τ:=tau_pos q L n
  have heq:t/τ=te/τ+s:=by dsimp only [t,time];field_simp
  have hw:0≤w:=add_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  have hF:=BootstrapImpulsePrice.norm_le_fine (positionRatio_pos q L n)
    ((positionRatio_le_one_eighth h3 hL n).trans (by norm_num)) d
  let F:=fun z=>BootstrapTriangularPrice.feedback w x BootstrapQuietOffsetGrowth.coefficient (t/τ)
    ‖x⁻¹ • d.2.2‖ z (coordinateMaximum q L B.κ B.Λ (tags h) n Φ G t) (eta q L n)
  have hMono:F ‖d‖≤F (BootstrapImpulsePrice.fineMaximum x d):=by
    dsimp only [F,BootstrapTriangularPrice.feedback]
    gcongr
  have h1:=(hcmp.trans (mul_le_mul_of_nonneg_left hMono hMc))
  have h2:=(haux.trans (mul_le_mul_of_nonneg_left
    (add_le_add hMono (le_rfl:epsilon q L n*(1+t/τ)^4≤_)) hMr))
  dsimp only [Printed]
  rw [←heq]
  exact ⟨h1,h2⟩

end EulerLean.Patch.BootstrapReceiverSignedRows
