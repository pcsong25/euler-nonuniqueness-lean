import EulerLean.Patch.WienerPhysicalPatchTransportC0
import EulerLean.Patch.PrescribedExteriorC0TagIdentification
import EulerLean.Patch.InitialClusterEnergy
import EulerLean.Euler.IntervalFlowRestriction

/-!
# The ORIGINAL transported disk is an actually constructed local analytic patch

One prescribed scalar Pe is fixed before the local contour is constructed.
Only its closed spatial data, an honest local harmonicity/gradient/ball
region, and the original RLF/active-tag data enter. The physical producer
selects g/c ONCE at the actual strength epsilon*Gamma and constructs its
unsigned/signed transport on the SAME candidate maps. Original maps,
transport, product measurability and active agreement restrict to the
returned physical eta-squared interval without rescaling or reselection.

Literal initial-disk L1/top, compact support and positivity are derived.
The genuine C0 prescribed-patch theorem then identifies the ORIGINAL tag
at EVERY closed time. Actual weighted integrability precedes transferring
the selected candidate's first moment to the original tag. No candidate,
normal equation, candidate transport/flow, current norm, moment or graph is an input.
This is local initial-disk identification (source PDF pp.82--87), not a
uniform continuation or complete Lemma3.4/main-theorem producer. The common
matching exterior and local source geometry are still explicit inputs.
-/

noncomputable section
namespace EulerLean.Patch.PrescribedExteriorC0LocalTagGraph
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exists_local_graph {T₀ ε Γ : ℝ} (hT₀ : 0<T₀) (hε : ε^2=1) (hΓ : 0<Γ)
    {η : ℝ} (hη : 0<η) {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T₀ u X Y)
    {μ : ℝ → Plane → ℝ}
    (htransport : Flow.ExactTransportOn T₀ μ (fun x => DiskDensity.density η (x-b)) X)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T₀)).prod (volume : Measure Plane)))
    {Pe : ℝ × Plane → ℝ} {K : Set Plane} (hK : IsCompact K)
    (hs : ∀τ∈Icc (0:ℝ) T₀,∀x∉K,Pe (τ,x)=0)
    (hPe : ∀τ∈Icc (0:ℝ) T₀,ContDiff ℝ (⊤:ℕ∞) (fun x => Pe (τ,x)))
    (hG : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fun x => Pe (p.1,x)) p.2)
      (Icc (0:ℝ) T₀ ×ˢ univ))
    (hH : ContinuousOn (fun p : ℝ × Plane => fderiv ℝ (fderiv ℝ (fun x => Pe (p.1,x))) p.2)
      (Icc (0:ℝ) T₀ ×ˢ univ))
    (hfield : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 T₀)).prod (volume : Measure Plane)),
      μ p.1 p.2≠0 → u p.1 p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε*Γ) μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p)
    {S : Set Plane} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hCurl : ∀t∈Icc (0:ℝ) T₀,∀x∈S,
      PlanarConvection.curlMap (fderiv ℝ (fun y => StreamTestDerivatives.streamTest Pe (t,y)) x)=0)
    {r R A : ℝ} (hr : 0<r) (hR : 0<R) (hA0 : 0≤A)
    (hBalls : ∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA : ∀t∈Icc (0:ℝ) T₀,∀x∈S,
      ‖fderiv ℝ (fun y => StreamTestDerivatives.streamTest Pe (t,y)) x‖≤A)
    (hηR : η≤R/4) :
    ∃T>0,η^2*T≤T₀ ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => CircularMultiplier.weight (1/256) 2 m*
          ‖coefficients (CircularMultiplier.weight (1/256) 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c
        (η • WienerCoreIntervalField.mean (by norm_num : 0≤(1/256:ℝ)) η Pe g c t) t) ∧
      let μA := WienerPhysicalDensityFlow.density (by norm_num : 0≤(1/256:ℝ)) 1 η g c
      let ωA := WienerPhysicalDensityFlow.density (by norm_num : 0≤(1/256:ℝ)) (ε*Γ) η g c
      let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest Pe)
      let XA := IntervalContinuousFlow.forward (η^2*T) uA
      let YA := IntervalContinuousFlow.inverse (η^2*T) uA
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) uA XA YA ∧
        Flow.ExactTransportOn (η^2*T) μA (fun x => DiskDensity.density η (x-b)) XA ∧
        Flow.ExactTransportOn (η^2*T) ωA (fun x => (ε*Γ)*DiskDensity.density η (x-b)) XA ∧
        AEStronglyMeasurable (Function.uncurry μA)
          (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ωA)
          (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
        ∀τ∈Icc (0:ℝ) (η^2*T),μ τ=ᵐ[volume]μA τ ∧
          canonicalVelocity (μ τ)=canonicalVelocity (μA τ) ∧
          Integrable (fun x : Plane => μ τ x • x) volume ∧
          (∫x : Plane,μ τ x • x)=c (τ/η^2) := by
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,hCD,hFlowA,hTrA,hTrSigned,hμA,hωA,hMoment⟩ :=
    WienerPhysicalPatchTransportC0.exists_local_evolution (ε*Γ) hT₀ hK hs hPe hG hH
      hS hconv hCurl hr hR hA0 hBalls hA hη hηR
  let μA := WienerPhysicalDensityFlow.density (by norm_num : 0≤(1/256:ℝ)) 1 η g c
  let ωA := WienerPhysicalDensityFlow.density (by norm_num : 0≤(1/256:ℝ)) (ε*Γ) η g c
  let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest Pe)
  let XA := IntervalContinuousFlow.forward (η^2*T) uA
  let YA := IntervalContinuousFlow.inverse (η^2*T) uA
  have hSigned : PrescribedExteriorTagTransport.density (ε*Γ) μA=ωA := by
    funext τ x
    simp only [PrescribedExteriorTagTransport.density,μA,ωA,WienerPhysicalDensityFlow.density,one_mul]
  have hFlowSigned : Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T)
      (PrescribedPatchWeakTransport.drift (PrescribedExteriorTagTransport.density (ε*Γ) μA)
        (StreamTestDerivatives.streamTest Pe)) XA YA := by
    rw [hSigned]
    exact hFlowA
  have hPhysical : 0<η^2*T := mul_pos (sq_pos_of_pos hη) hT
  have hSub : Icc (0:ℝ) (η^2*T)⊆Icc (0:ℝ) T₀ := Icc_subset_Icc le_rfl hTP
  have hMeasure : (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane))≤
      (((volume : Measure ℝ).restrict (Icc 0 T₀)).prod (volume : Measure Plane)) :=
    Measure.prod_mono (Measure.restrict_mono hSub le_rfl) le_rfl
  have hField : ∀ᵐp∂(((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)),
      0<μ p.1 p.2 → u p.1 p.2=
        canonicalVelocity (PrescribedExteriorTagTransport.density (ε*Γ) μ p.1) p.2+
          StreamTestDerivatives.streamTest Pe p := by
    filter_upwards [hfield.filter_mono (ae_mono hMeasure)] with p hp
    exact fun ha => hp (ne_of_gt ha)
  have hEq := PrescribedExteriorC0TagIdentification.eq_of_signed_candidate hPhysical
    (hflow.restrict hPhysical.le hTP) (htransport.restrict hTP)
    (InitialClusterEnergy.memLp_translatedDensity η b 1)
    (InitialClusterEnergy.memLp_translatedDensity η b ⊤)
    (InitialClusterEnergy.hasCompactSupport_translatedDensity hη b)
    (Eventually.of_forall (fun x => DiskDensity.density_nonneg η (x-b)))
    (hμ.mono_measure hMeasure) hK (fun t ht => hs t (hSub ht)) (fun t ht => hPe t (hSub ht))
    (hG.mono (fun p hp => ⟨hSub hp.1,hp.2⟩)) (hH.mono (fun p hp => ⟨hSub hp.1,hp.2⟩))
    hField hFlowSigned hTrA hμA.aemeasurable hε hΓ
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,hCD,hFlowA,hTrA,hTrSigned,hμA,hωA,?_⟩
  intro τ hτ
  have he := hEq τ hτ
  have hm := hMoment τ hτ
  have hRows : (fun x : Plane => μ τ x • x)=ᵐ[volume]fun x => μA τ x • x :=
    he.1.mono (fun x hx => congrArg (fun z : ℝ => z • x) hx)
  exact ⟨he.1,he.2,hm.1.congr hRows.symm,(integral_congr_ae hRows).trans hm.2⟩

end EulerLean.Patch.PrescribedExteriorC0LocalTagGraph
