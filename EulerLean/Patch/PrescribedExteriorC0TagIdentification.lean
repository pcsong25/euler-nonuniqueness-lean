import EulerLean.Patch.PrescribedExteriorC0TagTransport
import EulerLean.Patch.IntervalPrescribedPatchC0Uniqueness
import EulerLean.Patch.PrescribedTagIdentification

/-!
# Actual original-tag identification in one closed-C0 compact exterior

The ORIGINAL unsigned nonnegative tag mu and ANY actual candidate muA
have the SAME initial tag. The physical signed vorticity is literally
epsilon*Gamma*mu; no circulation factor or probability normalization is
discarded. Unit-mass initial tags are included without renormalization.

Original current nonnegativity is derived by MP transport and genuine
measurable-modification reverse Fubini. Agreement only where mu>0 then
gives the true active agreement needed by the C0 localization theorem,
which CONSTRUCTS an auxiliary RLF transporting SAME mu and signed mu.
Candidate signed transport and joint ASM are derived by multiplication.
The actual interval C0 energy/CZ/Osgood theorem identifies the signed
densities at EVERY closed time. Nonzero epsilon*Gamma gives the ORIGINAL
unsigned tag equality, including the source epsilon^2=1, Gamma>0 case.

Only actual source scalar/flow/initial/AE data and honest actual candidate
flow/unsigned transport are inputs. No original auxiliary transport,
current norm/support/energy/primitive/uniqueness certificate, time jet,
global original-field congruence or joint time infinity is assumed.
Construction of the candidate and common matching Pe remains separate.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorC0TagIdentification

open Set Filter MeasureTheory Euler PrescribedExteriorTagTransport
open scoped Topology

section Compare
variable {T ε Γ : ℝ} (hT : 0<T)
variable {u X Y : ℝ → Plane → Plane}
variable (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
variable {μ μA : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ}
variable (htransport : Flow.ExactTransportOn T μ μ₀ X)
variable (h1 : MemLp μ₀ 1 volume) (hTop : MemLp μ₀ ⊤ volume) (hc : HasCompactSupport μ₀)
variable (hpos : ∀ᵐa∂(volume : Measure Plane),0≤μ₀ a)
variable (hμ : AEMeasurable (Function.uncurry μ)
  (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
variable {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
variable (hs : ∀t∈Icc (0 : ℝ) T,∀x∉K,Pe (t,x)=0)
variable (hPe : ∀t∈Icc (0 : ℝ) T,ContDiff ℝ (⊤ : ℕ∞) (fun x => Pe (t,x)))
variable (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => Pe (p.1,x)) p.2)
  (Icc (0 : ℝ) T ×ˢ univ))
variable (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2)
  (Icc (0 : ℝ) T ×ˢ univ))
variable (hfield : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
  0<μ p.1 p.2 → u p.1 p.2=canonicalVelocity (density (ε*Γ) μ p.1) p.2+
    StreamTestDerivatives.streamTest Pe p)
variable {XA YA : ℝ → Plane → Plane}
variable (hflowA : Flow.IsInvertibleRegularLagrangianFlowOn T
  (PrescribedPatchWeakTransport.drift (density (ε*Γ) μA) (StreamTestDerivatives.streamTest Pe)) XA YA)
variable (htransportA : Flow.ExactTransportOn T μA μ₀ XA)
variable (hμA : AEMeasurable (Function.uncurry μA)
  (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))

include hT hflow htransport h1 hTop hc hpos hμ hK hs hPe hG hH hfield hflowA htransportA hμA

theorem scaled_eq_of_candidate : ∀t∈Icc (0 : ℝ) T,
    density (ε*Γ) μ t=ᵐ[volume]density (ε*Γ) μA t ∧
      canonicalVelocity (density (ε*Γ) μ t)=canonicalVelocity (density (ε*Γ) μA t) := by
  have hposμ := PrescribedTagIdentification.nonneg_spacetime hflow htransport h1 hpos hμ
  have hf : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)),
      μ p.1 p.2≠0 → u p.1 p.2=canonicalVelocity (density (ε*Γ) μ p.1) p.2+
        StreamTestDerivatives.streamTest Pe p := by
    filter_upwards [hfield,hposμ] with p hp hn
    intro hne
    exact hp (lt_of_le_of_ne hn (Ne.symm hne))
  obtain ⟨Z,Q,haux,_,htr,_⟩ := PrescribedExteriorC0TagTransport.exists_auxiliary hT (ε*Γ)
    hflow htransport h1 hTop hpos hμ hK hs hPe hH hf
  have htrA : Flow.ExactTransportOn T (density (ε*Γ) μA) ((ε*Γ) • μ₀) XA := by
    intro t ht
    filter_upwards [htransportA t ht] with a ha
    change (ε*Γ)*μA t (XA t a)=(ε*Γ)*μ₀ a
    rw [ha]
  have hJ : AEStronglyMeasurable (Function.uncurry (density (ε*Γ) μ))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    hμ.aestronglyMeasurable.const_smul (ε*Γ)
  have hJA : AEStronglyMeasurable (Function.uncurry (density (ε*Γ) μA))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)) :=
    hμA.aestronglyMeasurable.const_smul (ε*Γ)
  exact IntervalPrescribedPatchC0Uniqueness.density_eq_of_flows hT.le hK hs hPe hG hH
    haux hflowA htr htrA (h1.const_smul (ε*Γ)) (hTop.const_smul (ε*Γ))
    (hc.smul_left (f := fun _ => ε*Γ)) hJ hJA

theorem eq_of_candidate (hscale : ε*Γ≠0) : ∀t∈Icc (0 : ℝ) T,
    μ t=ᵐ[volume]μA t ∧ canonicalVelocity (μ t)=canonicalVelocity (μA t) := by
  have hEq := scaled_eq_of_candidate hT hflow htransport h1 hTop hc hpos hμ hK hs hPe hG hH
    hfield hflowA htransportA hμA
  intro t ht
  have he : μ t=ᵐ[volume]μA t := by
    filter_upwards [(hEq t ht).1] with x hx
    exact mul_left_cancel₀ hscale hx
  refine ⟨he,?_⟩
  funext x
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

/-- The actual source sign and positive circulation imply genuine nonzero cancellation. -/
theorem eq_of_signed_candidate (hε : ε^2=1) (hΓ : 0<Γ) : ∀t∈Icc (0 : ℝ) T,
    μ t=ᵐ[volume]μA t ∧ canonicalVelocity (μ t)=canonicalVelocity (μA t) := by
  have hε0 : ε≠0 := by
    intro hz
    rw [hz] at hε
    norm_num at hε
  exact eq_of_candidate hT hflow htransport h1 hTop hc hpos hμ hK hs hPe hG hH
    hfield hflowA htransportA hμA (mul_ne_zero hε0 hΓ.ne')

end Compare
end EulerLean.Patch.PrescribedExteriorC0TagIdentification
