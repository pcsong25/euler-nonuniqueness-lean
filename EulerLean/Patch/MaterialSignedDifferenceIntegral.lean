import EulerLean.Patch.MaterialSignedFirstContact

/-! The backward exponential ratio and integrated expanding discrepancy
on each original stopped endpoint, equation (6.15) on printed p. 70. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MaterialSignedDifferenceIntegral
open Set MeasureTheory Euler Vortex Scales ReceiverShootingPhaseInterval CurrentWeightedDifferenceIntegral
open ReceiverFineWeightedIntegral MaterialReceiverSectionPhase SelectedMaterialSignedGrowth WeightedWienerSpace
open scoped ENNReal Topology

/-- Use the improved signed constants on the actual effective weight.
At any current endpoint past entrance its terminal level alone prices
the expanding part of the rotation defect. -/
theorem on_prefix {q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar : ℝ} {N n : ℕ}
    {Ω : Fin 2 → ℝ → Plane → ℝ} {μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ}
    {u : ℝ → VortexState} {φQ : ℝ → ℝ} {Φ : Fin (n+1) → Fin 2 → ℝ → ℝ}
    {G : Fin n → Fin 4 → Fin 2 → ℝ → Space ℤ}
    (hε : 0 < epsilon q L n) (hEnt : 0 ≤ ent) (hζ : ζ ≤ mStar/(32*Cz)) (htol : tol ≤ mStar/(32*(1+Cboot)))
    (hAngle : ∃ x ∈ Icc psiMinus psiPlus, ∃ m : ℤ, relative (μ 1) n te θ φQ=x+(m:ℝ)*Real.pi)
    (hPrefix : Prefix q L Λ te U θ ζ tol Cz Mr ent A Cboot hStar N n Ω μ u φQ Φ G) :
    let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
    ∀ s ∈ Icc ent U, D s ≤ hStar →
      (∀ v ∈ Icc ent s, 0 < D v ∧ D v ≤ (CW/cw)*Real.exp (-(lambda/2)*(s-v))*D s) ∧
      IntegrableOn (fun v=>|D v|) (Icc ent s) ∧ (∫ v in ent..s,|D v|) ≤ 2*CW*hStar/(cw*lambda) := by
  let D := MaterialReceiverExpandingEquation.difference q L te n μ (Φ (Fin.last n))
  let aR := OriginalReceiverSignedPrefix.rate q L te n (μ 1) (μ 0)
  have hcw := coefficient_constants.1
  have hCW : 0 < CW := by norm_num [CW]
  have hSigned := ((hPrefix.2.2.2.2.2.2.2.2.2.2.2 hζ htol).2.2.2 hAngle)
  dsimp only
  intro s hs hTerminal
  have hSub : Icc (0:ℝ) s ⊆ Icc 0 U := Icc_subset_Icc le_rfl hs.2
  have hRate := (ae_restrict_mem (μ:=(volume:Measure ℝ)) (measurableSet_Ioo (a:=ent) (b:=s))).mono
    (fun v hv=>(hPrefix.2.2.2.1 v ⟨hEnt.trans hv.1.le,hv.2.le.trans hs.2⟩).1)
  have hCont : ContinuousOn D (Icc ent s) := hPrefix.1.continuousOn.mono
    ((Icc_subset_Icc hEnt hs.2).trans Icc_subset_uIcc)
  have hBounds (v : ℝ) (hv : v ∈ Icc ent s) :
      ((2*cw)/2)*epsilon q L n ≤ weight aR v*D v ∧ weight aR v*D v ≤ 2*(CW/2)*epsilon q L n := by
    obtain ⟨hlo,hhi⟩ := hSigned v ⟨hv.1,hv.2.trans hs.2⟩
    rw [show (2*cw)/2=cw by ring,show 2*(CW/2)=CW by ring]
    exact ⟨hlo.le,hhi.le⟩
  obtain ⟨_,hPos,hBack,hI,hCost⟩ := CurrentWeightedDifferenceIntegral.bounds hEnt hs.1 lambda_pos
    (show 0 < 2*cw by positivity) (half_pos hCW) hε (hPrefix.2.2.1.mono_set hSub) hRate hCont hBounds hTerminal
  have hCoef : 4*(CW/2)/(2*cw)=CW/cw := by field_simp; ring
  refine ⟨fun v hv=>⟨hPos v hv,by simpa only [hCoef] using hBack v hv s ⟨hs.1,le_rfl⟩ hv.2⟩,hI,?_⟩
  apply hCost.trans_eq
  field_simp
  ring

end EulerLean.Patch.MaterialSignedDifferenceIntegral
