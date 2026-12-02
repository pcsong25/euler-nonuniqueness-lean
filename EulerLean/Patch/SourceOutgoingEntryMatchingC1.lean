import EulerLean.Patch.SourceNormalizedCentroidC1
import EulerLean.Patch.SourceNormalizationExteriorC1
import EulerLean.Patch.CanonicalClusterExteriorReferenceC1
import EulerLean.Vortex.SourceRigidResidual
import EulerLean.Vortex.SourceOutgoingEntryError

/-!
# Actual outgoing entry matching from the original transported densities

Source PDF23--24,41,60--61. The outgoing clock starts at the actual
queried physical time tout=tin+tau*sout of the SAME original transport.
Genuine physical and normalized first moments precede centroid scaling.
The outgoing zero density is exactly the incoming queried density; no
initial patch, clock age or physical phase is reset. The actual exterior
reference is anchored at the unsigned arithmetic mean at tout.

Consequently the centered incoming configuration is the actual outgoing
configuration translated by d^-1*c_ext(tout). The static factors4/2
convert its genuine full-configuration discrepancy into the two summed
outgoing errors. No reference orbit is selected, no future geometry or
matching smallness is assumed or concluded, and full tout/tau is retained.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SourceOutgoingEntryMatchingC1
open Set MeasureTheory Euler TransportMoment Vortex ConfigurationField GeneralPairs
open SourceNormalizationJetsC1
open scoped ENNReal

theorem entry_at_time {T d τ S tin sout : ℝ}
    (hT:0<T) (hd:0<d) (hτ:0<τ) (hS:0≤S) (htin:0≤tin)
    (hEnd:tin+τ*S≤T) (hsout:sout∈Icc (0:ℝ) S)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let tout:=time tin τ sout
    let νin:=SourceNormalizationExteriorC1.components tin τ d μ
    let νout:=SourceNormalizationExteriorC1.components tout τ d μ
    let yin:Configuration:=fun i=>centroid (νin i) sout
    let yout:Configuration:=fun i=>centroid (νout i) 0
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tout
    (∀i,Integrable (fun x:Plane=>μ i tout x • x) volume ∧
      Integrable (fun x:Plane=>νin i sout x • x) volume ∧
      Integrable (fun x:Plane=>νout i 0 x • x) volume ∧
      νout i 0=νin i sout ∧ yout i=yin i ∧ yout i=d⁻¹ • centroid (μ i) tout) ∧
    c tout=SourceMeanCenter.center μ tout ∧
    d⁻¹ • c tout=SourceRigidResidual.mean yin ∧
    tout/τ=tin/τ+sout ∧
    ∀ (z:Configuration) (ε:ℝ), ‖(fun i=>yin i-SourceRigidResidual.mean yin)-z‖≤ε →
      0≤ε ∧ (‖d₁ yout-d₁ z‖+‖d₂ yout-d₂ z‖≤4*ε) ∧
        ‖m₁ yout-d⁻¹ • c tout-m₁ z‖+‖m₂ yout-d⁻¹ • c tout-m₂ z‖≤2*ε := by
  dsimp only
  let tout:=time tin τ sout
  let νin:=SourceNormalizationExteriorC1.components tin τ d μ
  let νout:=SourceNormalizationExteriorC1.components tout τ d μ
  let yin:Configuration:=fun i=>centroid (νin i) sout
  let yout:Configuration:=fun i=>centroid (νout i) 0
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tout
  have hTout:tout∈Icc (0:ℝ) T:=by
    dsimp only [tout,time]
    exact ⟨add_nonneg htin (mul_nonneg hτ.le hsout.1),
      by linarith only [mul_le_mul_of_nonneg_left hsout.2 hτ.le,hEnd]⟩
  have hMoments (i:Fin 4):
      Integrable (fun x:Plane=>μ i tout x • x) volume ∧
      Integrable (fun x:Plane=>νin i sout x • x) volume ∧
      yin i=d⁻¹ • centroid (μ i) tout:=
    (SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd hflow
      hΩtr hΩ1 hΩTop (htr i) (h1 i) (hTop i) (hc i) (hμ i)).2.2.1 sout hsout
  have hDensity (i:Fin 4):νout i 0=νin i sout:=by
    simp only [νout,νin,SourceNormalizationExteriorC1.components,time,mul_zero,add_zero,tout]
  have hCentroid:yout=yin:=by
    funext i
    change (∫x:Plane,νout i 0 x • x)=(∫x:Plane,νin i sout x • x)
    rw [hDensity]
  have hExterior:=CanonicalClusterExteriorReferenceC1.source_data hT hflow
    hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ hTout
  have hAnchor:c tout=SourceMeanCenter.center μ tout:=hExterior.2.2.2.2.1
  have hScaleMean:SourceMeanCenter.center νin sout=d⁻¹ • SourceMeanCenter.center μ tout:=by
    change (Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,yin i=
      d⁻¹ • ((Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,centroid (μ i) tout)
    simp_rw [(hMoments _).2.2]
    rw [←Finset.smul_sum,smul_smul,smul_smul,mul_comm]
  have hMean:SourceMeanCenter.center νin sout=SourceRigidResidual.mean yin:=by
    change (Fintype.card (Fin 4):ℝ)⁻¹ • ∑i,yin i=SourceRigidResidual.mean yin
    norm_num only [Fintype.card_fin]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      SourceRigidResidual.mean,Vortex.centroid,Complex.real_smul]
    change ((1/4:ℝ):Plane)*(yin 0+(yin 1+(yin 2+yin 3)))=
      (yin 0+yin 1+yin 2+yin 3)/4
    push_cast
    ring
  have hCentered:d⁻¹ • c tout=SourceRigidResidual.mean yin:=by
    rw [hAnchor,←hScaleMean,hMean]
  refine ⟨?_,hAnchor,hCentered,?_,?_⟩
  · intro i
    refine ⟨(hMoments i).1,(hMoments i).2.1,?_,hDensity i,congrFun hCentroid i,?_⟩
    · change Integrable (fun x:Plane=>νout i 0 x • x) volume
      rw [hDensity];exact (hMoments i).2.1
    · exact (congrFun hCentroid i).trans (hMoments i).2.2
  · dsimp only [tout,time]
    rw [add_div,mul_div_cancel_left₀ _ hτ.ne']
  · intro z ε hClose
    have hCloseOut:‖(fun i=>yout i-d⁻¹ • c tout)-z‖≤ε:=by
      rw [hCentroid,hCentered]
      exact hClose
    exact SourceOutgoingEntryError.bounds hCloseOut

end EulerLean.Patch.SourceOutgoingEntryMatchingC1
