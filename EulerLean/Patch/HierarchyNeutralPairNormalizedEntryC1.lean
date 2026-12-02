import EulerLean.Scales.Hierarchy
import EulerLean.Patch.SourceInheritedInitialConcentration
import EulerLean.Patch.SourceNormalizationExteriorC1

/-!
# Actual unsigned normalized entry data on the original hierarchy clock

Source PDF23,25,80--81. Original translated-disk traces and SAME exact
transport derive current memberships/probability/height. The honest
entry macrocarrier gives genuine first, variance and log integrability
BEFORE actual centroid/variance/deficit scaling and the inherited bound.
The physical allowance is Var+d^2*D, not Var+D. No moment24 premise is
needed for this variance-only leaf. The actual entry can have nonzero D.

The fixed e retains the original unsigned tags. Its sign agreement is
kept by later pair consumers, not inferred here. The literal nu0 agrees
with source150; that theorem already supplies the SAME restarted maps.
Full preceding age is tin/tau. No new flow, current norm, center, P,
energy law, future variance cap, support or nonexit is supplied/claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNeutralPairNormalizedEntryC1
open Set Filter MeasureTheory Euler CanonicalSpatialRescaling CorrectedEnergyStatic
open SourceNormalizationJetsC1 LogEnergyIntegrability
open scoped ENNReal Topology

theorem source_data {T q L δ Cinit : ℝ} {n : ℕ}
    (P : Finset (Fin 4)) (e : Fin 2 ≃ P)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (μ : Fin 4 → ℝ → Plane → ℝ) (μ₀ : Fin 4 → Plane → ℝ)
    (htr : ∀ i : Fin 2, Flow.ExactTransportOn T (μ (e i)) (μ₀ (e i)) X)
    (b₀ : Fin 2 → Plane)
    (hDisk : ∀ i, μ₀ (e i) =ᵐ[volume]
      fun x => DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (tin : ℝ) (htin : tin ∈ Icc (0 : ℝ) T) (z : Plane)
    (hCarrier : ∀ i : Fin 2, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (z+(Scales.R L n : Plane)) (δ*Scales.R L n) → μ (e i) tin x=0)
    (hBudget : ∀ i : Fin 2,
      variance (μ (e i) tin)+(Scales.d q L n)^2*deficit (Scales.a q L n) (μ (e i) tin) ≤
        Cinit*(Scales.a q L n)^2) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i : Fin 2 => μ (e i))
    let ν₀:=fun i : Fin 2 => density d 1 (μ (e i) tin)
    let K:=fun _ : Fin 2 => Metric.closedBall (d⁻¹ • (z+(Scales.R L n : Plane)))
      ((δ*Scales.R L n)/d)
    let spre:=tin/τ
    0≤spre ∧ (∀ s : ℝ, spre+s=time tin τ s/τ) ∧
      (∀ i, ν i 0=ν₀ i) ∧ (∀ i, IsCompact (K i)) ∧
      ∀ i : Fin 2,
        MemLp (ν₀ i) 1 volume ∧ MemLp (ν₀ i) ⊤ volume ∧
        (∀ᵐ y ∂(volume : Measure Plane), 0≤ν₀ i y) ∧
        (∀ᵐ y ∂(volume : Measure Plane), ν₀ i y≤(Real.pi*η^2)⁻¹) ∧
        (∫ y : Plane, ν₀ i y)=1 ∧
        (∀ᵐ y ∂(volume : Measure Plane), y∉K i →ν₀ i y=0) ∧
        Integrable (fun x : Plane => μ (e i) tin x • x) volume ∧
        Integrable (fun y : Plane => ν₀ i y • y) volume ∧
        center (ν₀ i)=d⁻¹ • center (μ (e i) tin) ∧
        Integrable (fun x : Plane => μ (e i) tin x*‖x-center (μ (e i) tin)‖^2) volume ∧
        Integrable (fun y : Plane => ν₀ i y*‖y-center (ν₀ i)‖^2) volume ∧
        variance (ν₀ i)=(d⁻¹)^2*variance (μ (e i) tin) ∧
        Integrable (fun p : Plane×Plane =>
          logKernel (p.1-p.2)*μ (e i) tin p.1*μ (e i) tin p.2) (volume.prod volume) ∧
        Integrable (fun p : Plane×Plane =>
          logKernel (p.1-p.2)*ν₀ i p.1*ν₀ i p.2) (volume.prod volume) ∧
        deficit η (ν₀ i)=deficit (Scales.a q L n) (μ (e i) tin) ∧
        0≤variance (μ (e i) tin) ∧ 0≤variance (ν₀ i) ∧
        variance (ν₀ i)+deficit η (ν₀ i)≤Cinit*η^2 := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let a:=Scales.a q L n
  let ν₀:=fun i : Fin 2 => density d 1 (μ (e i) tin)
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have ha : 0<a:=Scales.a_pos q L n
  have hCore : a/d=η:=by
    dsimp only [a,d,η,Scales.a]
    exact mul_div_cancel_left₀ _ hd.ne'
  refine ⟨div_nonneg htin.1 hτ.le,?_,?_,fun _=>isCompact_closedBall _ _,?_⟩
  · intro s
    rw [time,add_div,mul_div_cancel_left₀ s hτ.ne']
  · intro i
    funext y
    simp only [SourceNormalizationExteriorC1.components,time,mul_zero,add_zero]
  · intro i
    have hPhysical:=SourceNormalizedDiskRearrangement.properties_at (d:=1) (by norm_num) ha
      hflow (htr i) (hDisk i) tin htin
    have hOne : density 1 1 (μ (e i) tin)=μ (e i) tin:=by
      funext x
      simp only [density,one_pow,div_one,one_smul,one_mul]
    rw [hOne] at hPhysical
    have hNormal:=SourceNormalizedDiskRearrangement.properties_at hd ha hflow (htr i) (hDisk i) tin htin
    rw [hCore] at hNormal
    obtain ⟨hFP,hFN,hCenter,hVP,hVN,hVE,hVP0,hVN0⟩ :=
      SourceProbabilityMoments.centered_moment hd (hPhysical.1 ⊤) (hCarrier i) hPhysical.2.1 2
    change variance (ν₀ i)=(d⁻¹)^2*variance (μ (e i) tin) at hVE
    obtain ⟨hLP,hLN,_,_,hDE⟩:=SourceLogEnergyScaling.deficit_dilation hd ha
      (hPhysical.1 1) (hPhysical.1 ⊤) hPhysical.2.2.2 (hCarrier i)
    rw [hCore] at hDE
    have hInitial : variance (ν₀ i)+deficit η (ν₀ i)≤Cinit*η^2:=by
      rw [hVE,hDE]
      calc
        _=(d⁻¹)^2*(variance (μ (e i) tin)+d^2*deficit a (μ (e i) tin)):=by field_simp [hd.ne']
        _≤(d⁻¹)^2*(Cinit*a^2):=mul_le_mul_of_nonneg_left (hBudget i) (sq_nonneg _)
        _=Cinit*(a/d)^2:=by field_simp
        _=Cinit*η^2:=by rw [hCore]
    exact ⟨hNormal.1 1,hNormal.1 ⊤,hNormal.2.1,hNormal.2.2.1,hNormal.2.2.2,
      SourceProbabilityMoments.carrier hd (hCarrier i),hFP,hFN,hCenter,hVP,hVN,hVE,hLP,hLN,hDE,hVP0,hVN0,hInitial⟩

end EulerLean.Patch.HierarchyNeutralPairNormalizedEntryC1
