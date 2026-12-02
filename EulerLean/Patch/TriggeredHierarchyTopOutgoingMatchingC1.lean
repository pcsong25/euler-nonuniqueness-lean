import EulerLean.Patch.TriggeredHierarchyTopInitialDataC1
import EulerLean.Patch.SourceOutgoingEntryMatchingC1
import EulerLean.Vortex.SourceArcCenteredReference

/-!
# Exact outgoing matching of the actual top disks at physical zero

Printed23,41--42,69. The SAME original triggered history supplies its
genuine exterior mean anchor at zero. Its actual initial normalized
configuration matches the GIVEN fixed rotated reference exactly. Hence
both summed outgoing errors vanish and E=eta_N² is legitimate HERE.
No later arc-matching error, quiet top chart or future nonexit is asserted.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopOutgoingMatchingC1
open Set Filter MeasureTheory Euler Vortex CorrectedEnergyStatic ConfigurationField
open SourceNormalizationJetsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal Topology

theorem at_zero {q L B:ℝ} {N:ℕ} {hq:1<q} (p:Parameters q L B N) (uOut:ℝ→VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) e) (ψ:ℝ) :
    let Ω:=(e ψ).vorticity
    let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ N i
    let d:=Scales.d q L N
    let τ:=Scales.tau q L N
    let η:=Scales.eta q L N
    let ν:=SourceNormalizationExteriorC1.components 0 τ d μ
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) μ 0
    let z:=SourceArcCenteredReference.reference (Circle.exp ψ) uOut
    let Ev0:=‖GeneralPairs.d₁ (y 0)-GeneralPairs.d₁ (z 0)‖+
      ‖GeneralPairs.d₂ (y 0)-GeneralPairs.d₂ (z 0)‖
    let Em0:=‖GeneralPairs.m₁ (y 0)-d⁻¹ •c 0-GeneralPairs.m₁ (z 0)‖+
      ‖GeneralPairs.m₂ (y 0)-d⁻¹ •c 0-GeneralPairs.m₂ (z 0)‖
    (∀i,Integrable (fun x:Plane=>μ i 0 x • x) volume ∧
      Integrable (fun y:Plane=>ν i 0 y • y) volume ∧
      y 0 i=d⁻¹ •(Scales.R L N:Plane)+z 0 i) ∧
    c 0=SourceMeanCenter.center μ 0 ∧ c 0=(Scales.R L N:Plane) ∧
    Ev0=0 ∧ Em0=0 ∧ (0≤η^2 ∧ Ev0≤η^2 ∧ Em0≤η^2) := by
  dsimp only
  let Ω:=(e ψ).vorticity
  let μ:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ N i
  let μ0:=fun i:Fin 4=>TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (uOut 0) ψ N i
  let d:=Scales.d q L N
  let τ:=Scales.tau q L N
  let η:=Scales.eta q L N
  let ν:=SourceNormalizationExteriorC1.components 0 τ d μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) μ 0
  let z:=SourceArcCenteredReference.reference (Circle.exp ψ) uOut
  let Ev0:=‖GeneralPairs.d₁ (y 0)-GeneralPairs.d₁ (z 0)‖+
    ‖GeneralPairs.d₂ (y 0)-GeneralPairs.d₂ (z 0)‖
  let Em0:=‖GeneralPairs.m₁ (y 0)-d⁻¹ •c 0-GeneralPairs.m₁ (z 0)‖+
    ‖GeneralPairs.m₂ (y 0)-d⁻¹ •c 0-GeneralPairs.m₂ (z 0)‖
  have hd:0<d:=Scales.d_pos q L N
  have hτ:0<τ:=Scales.tau_pos q L N
  obtain ⟨hRows,_hMeanP,hMeanN,hCentered⟩:=TriggeredHierarchyTopInitialDataC1.properties p (uOut 0) he ψ
  have hDensity0 (i:Fin 4):ν i 0=CanonicalSpatialRescaling.density d 1 (μ i 0):=by
    simp only [ν,SourceNormalizationExteriorC1.components,time,mul_zero,add_zero]
  have hNormI (i:Fin 4):Integrable (fun x:Plane=>ν i 0 x •x) volume:=by
    rw [hDensity0]
    exact (hRows i).2.1
  have hY0 (i:Fin 4):y 0 i=d⁻¹ •(Scales.R L N:Plane)+z 0 i:=by
    change center (ν i 0)=
      d⁻¹ •(Scales.R L N:Plane)+rotation (Circle.exp ψ) (centralState (uOut 0).1 (uOut 0).2 i)
    rw [hDensity0]
    exact (hRows i).2.2.2.2.2.1
  have hMean0:SourceRigidResidual.mean (y 0)=d⁻¹ •(Scales.R L N:Plane):=by
    change SourceRigidResidual.mean (fun i=>center (ν i 0))=_
    simp_rw [hDensity0]
    exact hMeanN
  have hCentered0:(fun i=>y 0 i-SourceRigidResidual.mean (y 0))=z 0:=by
    change (fun i=>center (ν i 0)-SourceRigidResidual.mean (fun j=>center (ν j 0)))=
      fun i=>rotation (Circle.exp ψ) (centralState (uOut 0).1 (uOut 0).2 i)
    simp_rw [hDensity0]
    exact hCentered
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,_hPart,htr,hTag,_hBeyond⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (uOut 0) he ψ
  have hEntry:=SourceOutgoingEntryMatchingC1.entry_at_time (T:=1) (d:=d) (τ:=τ)
    (S:=0) (tin:=0) (sout:=0) (by norm_num) hd hτ le_rfl le_rfl (by simp)
    ⟨le_rfl,le_rfl⟩ hflow hΩtr hΩ1 hΩTop (Scales.Gamma q L N) μ μ0
    (fun i=>htr N i) (fun i=>(hTag N (Nat.le_refl N) i).1)
    (fun i=>(hTag N (Nat.le_refl N) i).2.1)
    (fun i=>(hTag N (Nat.le_refl N) i).2.2.2.2.1)
    (fun i=>(hTag N (Nat.le_refl N) i).2.2.2.2.2)
  dsimp only at hEntry
  simp only [time,mul_zero,add_zero] at hEntry
  obtain ⟨_hMom,hAnchor,hScaleMean,_hAge,hConvert⟩:=hEntry
  change c 0=SourceMeanCenter.center μ 0 at hAnchor
  change d⁻¹ •c 0=SourceRigidResidual.mean (y 0) at hScaleMean
  have hAnchorR:c 0=(Scales.R L N:Plane):=by
    have hh:=congrArg (fun b:Plane=>d •b) (hScaleMean.trans hMean0)
    simpa only [smul_smul,mul_inv_cancel₀ hd.ne',one_smul] using hh
  have hClose:‖(fun i=>y 0 i-SourceRigidResidual.mean (y 0))-z 0‖≤(0:ℝ):=by
    rw [hCentered0,sub_self,norm_zero]
  have hErrors:=hConvert (z 0) 0 hClose
  have hEvLe:Ev0≤0:=by simpa only [mul_zero] using hErrors.2.1
  have hEmLe:Em0≤0:=by simpa only [mul_zero] using hErrors.2.2
  have hEv:Ev0=0:=le_antisymm hEvLe (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hEm:Em0=0:=le_antisymm hEmLe (add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨fun i=>⟨(hRows i).1,hNormI i,hY0 i⟩,hAnchor,hAnchorR,hEv,hEm,?_⟩
  change 0≤η^2 ∧ Ev0≤η^2 ∧ Em0≤η^2
  rw [hEv,hEm]
  exact ⟨sq_nonneg _,sq_nonneg _,sq_nonneg _⟩

end EulerLean.Patch.TriggeredHierarchyTopOutgoingMatchingC1
