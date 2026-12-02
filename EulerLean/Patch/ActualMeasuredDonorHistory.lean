import EulerLean.Patch.ActualMeasuredScatteringDirection
import EulerLean.Patch.OriginalDonorHistoryWindow

/-! The actual auxiliary direction is inserted into the existing donor's
entire physical history. Only its direction and cumulative allowance change. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualMeasuredDonorHistory
open Set MeasureTheory Euler Vortex Scales
open OriginalDonorHistoryWindow MatchedTriggeredOutgoingImpulse
open scoped Topology

def actualDonor (K θRef θActual:ℝ) (v:Donor) : Donor :=
  {v with ζ:=v.ζ+12*(K+1)*‖(Circle.exp θRef:Plane)-(Circle.exp θActual:Plane)‖, rotation:=Circle.exp θActual}

/-- The old donor and every original past/future test are retained.
There is no new stage, reference path, potential, or physical clock choice. -/
theorem of_history {q L δ rn ap K Ccover a C₀ θRef θActual:ℝ} {N m:ℕ}
    {u:ℝ→VortexState} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {μ₀:ℕ→Fin 4→Plane→ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (v:Donor) (hCg:1≤v.Cgrowth) (hRot:v.rotation=Circle.exp θRef)
    (hOld:History q L δ rn ap K Ccover N m v Ω μ μ₀ u) :
    History q L δ rn ap K Ccover N m v Ω μ μ₀ u ∧
      History q L δ rn ap K Ccover N m (actualDonor K θRef θActual v) Ω μ μ₀ u := by
  refine ⟨hOld,?_⟩
  obtain ⟨hta,hsout,hRp,hGeo,hCover,hPast,hTests⟩:=hOld
  refine ⟨hta,hsout,hRp,hGeo,hCover,hPast,?_⟩
  intro H hH hH1 hMacro hOther
  have h:=hTests H hH hH1 hMacro hOther
  refine ⟨h.1,h.2.1,?_⟩
  intro hte
  have hPacket:=h.2.2 hte
  have hS:0≤(H-exitTime q L m v)/tau q L (m+1):=
    div_nonneg (sub_nonneg.mpr hte.le) (tau_pos q L (m+1)).le
  have hStage:=ActualMeasuredScatteringDirection.rerotate_outgoing ha hK hS hCg hSource
    v.rotation (Circle.exp θActual) hPacket.1
  rw [hRot] at hStage
  have hE:(v.ζ+(eta q L (m+1))^2)+12*(K+1)*‖(Circle.exp θRef:Plane)-(Circle.exp θActual:Plane)‖=
      (v.ζ+12*(K+1)*‖(Circle.exp θRef:Plane)-(Circle.exp θActual:Plane)‖)+(eta q L (m+1))^2 := by ring
  rw [hE] at hStage
  exact ⟨hStage,hPacket.2⟩

/-- The smaller fixed original admission pays the cumulative direction
correction. The actual error remains nonnegative and uses the same constants
and exact ta/sout as the original History. -/
theorem of_paid_history {q L δ rn ap K Ccover a C₀ θRef θActual discrepancy target:ℝ} {N m:ℕ}
    {u:ℝ→VortexState} {Ω:ℝ→Plane→ℝ} {μ:ℕ→Fin 4→ℝ→Plane→ℝ} {μ₀:ℕ→Fin 4→Plane→ℝ}
    (ha:a<0) (hK:1024≤K)
    (hSource:TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u)
    (v:Donor) (hCg:1≤v.Cgrowth) (hRot:v.rotation=Circle.exp θRef) (hζ:0≤v.ζ)
    (hOld:History q L δ rn ap K Ccover N m v Ω μ μ₀ u)
    (hError:4*discrepancy≤v.ζ+(eta q L (m+1))^2)
    (hDirection:‖(Circle.exp θRef:Plane)-(Circle.exp θActual:Plane)‖≤144*discrepancy)
    (hTarget:v.ζ+(eta q L (m+1))^2≤target/(1+432*(K+1))) :
    History q L δ rn ap K Ccover N m v Ω μ μ₀ u ∧
    0≤(actualDonor K θRef θActual v).ζ ∧
    (actualDonor K θRef θActual v).ζ+(eta q L (m+1))^2≤target ∧
    History q L δ rn ap K Ccover N m (actualDonor K θRef θActual v) Ω μ μ₀ u := by
  refine ⟨hOld,add_nonneg hζ (mul_nonneg (by linarith only [hK]) (norm_nonneg _)),?_,
    (of_history ha hK hSource v hCg hRot hOld).2⟩
  have h:=ActualMeasuredScatteringDirection.paid_target (by linarith : 1≤K) hError hDirection hTarget
  change (v.ζ+12*(K+1)*‖(Circle.exp θRef:Plane)-(Circle.exp θActual:Plane)‖)+(eta q L (m+1))^2≤target
  linarith only [h]

end EulerLean.Patch.ActualMeasuredDonorHistory
