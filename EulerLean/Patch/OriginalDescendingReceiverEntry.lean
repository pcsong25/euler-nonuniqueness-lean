import EulerLean.Patch.OriginalDonorHistoryConstruction

/-! The ordinary measured arc gives the exact geometric entry for the
next lower receiver, including the earlier expanding-coordinate bound. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDescendingReceiverEntry
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic ClusterCorrectedTransport
open OriginalDonorHistoryWindow OriginalFirstCompactArc OriginalActivatedGeometryContinuation
open OriginalMaterialDonorQuery MaterialGeometricFirstExit MaterialCombinedGeometricStop
open SourceNormalizationJetsC1

def Entry (q L δ rn ap C hStar te : ℝ) (N k : ℕ) (Ω : Fin 2→ℝ→Plane→ℝ)
    (μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ) : Prop :=
  let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω 1 t))
  let Z := TransportedCanonicalReference.reference 1 (Ω 1)
  let ρ := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (fun _ z=>Z z+(R L j:Plane))
  let core := fun j=>SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j))
  (∀ t∈Icc (0:ℝ) te,region q L δ rn C k (Ω 1) (μ 1) μ₀ Weak t) ∧
    region q L δ rn C k (Ω 1) (μ 1) μ₀ Strict te ∧
    (∀ t∈Icc (0:ℝ) te,Higher (·≤·) q L ap k N (μ 1) core t) ∧
    Higher (·<·) q L ap k N (μ 1) core te ∧
    (∀ t∈Icc (0:ℝ) te,∀ j≤N,ρ j t≤δ*R L j) ∧
    ∀ t∈Icc (0:ℝ) te,|physicalDifference q L k μ t|≤hStar/2

theorem at_measured {q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
    Rp Cp Cg target ta sout Cs : ℝ} {N k : ℕ} {uRef u : ℝ→VortexState} {Q : Circle}
    {Ω : Fin 2→ℝ→Plane→ℝ} {μ : Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ} {μ₀ : ℕ→Fin 4→Plane→ℝ}
    (hδ : 0≤δ) (hta : 0<ta) (hk : k<N) (hs : 0≤sout) (hsT : sout≤Tplus)
    (hSchedule : time ta (tau q L (k+1)) Tplus≤Cs*OriginalSectionSchedule.duration q L (k+1) N)
    (hArc : ArcData q L δ rn ap c C Cfr hStar sEnt Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K
      Rp Cp Cg target ta N k Ω μ μ₀ uRef u Q) :
    let te := time ta (tau q L (k+1)) sout
    0<te ∧ te≤Cs*OriginalSectionSchedule.duration q L (k+1) N ∧ Entry q L δ rn ap C hStar te N k Ω μ μ₀ := by
  have hτ := tau_pos q L (k+1)
  let te := time ta (tau q L (k+1)) sout
  let H := time ta (tau q L (k+1)) Tplus
  have htae : ta≤te := le_add_of_nonneg_right (mul_nonneg hτ.le hs)
  have heH : te≤H := add_le_add_right (mul_le_mul_of_nonneg_left hsT hτ.le) _
  have hsub : Icc (0:ℝ) te⊆Icc (0:ℝ) H := Icc_subset_Icc_right heH
  obtain ⟨hW,hI,hU,hV,hM,hDorm,_⟩ := hArc
  exact ⟨hta.trans_le htae,heH.trans hSchedule,(fun t ht=>hW t (hsub ht)),hI te ⟨hta.le.trans htae,heH⟩,
    (fun t ht=>hU t (hsub ht)),hV te ⟨htae,heH⟩,
    (fun t ht j hj=>(hM t (hsub ht) j hj).le.trans (half_le_self (mul_nonneg hδ (R_pos L j).le))),
    fun t ht=>(hDorm ⟨k,Nat.lt_succ_of_le hk.le⟩ le_rfl).2 t (hsub ht)⟩

end EulerLean.Patch.OriginalDescendingReceiverEntry
