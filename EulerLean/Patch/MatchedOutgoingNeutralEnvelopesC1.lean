import EulerLean.Patch.MatchedOutgoingPhysicalGradient
import EulerLean.Patch.TriggeredHierarchyOutgoingQueryGroupedCostC1
import EulerLean.Patch.TriggeredHierarchyInitialNeutralEnvelopesC1
import EulerLean.Patch.HierarchyQuietSelectedNeutralUpperC1

/-! Pages 43--44. Actual outgoing sections supply neutral cost and original-age
impulse envelopes, with common constants fixed before donor indices and times.
This does not assert that different donor sections cover one common time. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MatchedOutgoingNeutralEnvelopes
open Set MeasureTheory Euler CorrectedEnergyStatic Vortex
open SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper HierarchyQuietSelectedNeutralUpperC1
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

def costCoefficient (Cgeometry K : ℝ) : ℝ :=
  max (14*K+64) (fullAgeConstant Cgeometry K)

def impulseCoefficient (Cgeometry K : ℝ) : ℝ :=
  256*Real.exp 64*costCoefficient Cgeometry K

theorem coefficients {Cgeometry K : ℝ} (hK : 16 ≤ K) :
    0 ≤ costCoefficient Cgeometry K ∧ 0 ≤ impulseCoefficient Cgeometry K ∧
    14*K+64 ≤ costCoefficient Cgeometry K ∧
    fullAgeConstant Cgeometry K ≤ costCoefficient Cgeometry K := by
  have h0 : 0 ≤ costCoefficient Cgeometry K :=
    (by linarith : 0 ≤ 14*K+64).trans (le_max_left _ _)
  exact ⟨h0,mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) h0,
    le_max_left _ _,le_max_right _ _⟩

/-- Every closed outgoing query has the actual grouped-cost and impulse bounds
at its absolute physical time. Genuine original tags supply all moment integrals.
The only core-radius comparison used is the explicit static bound `Rpair ≤ 2`. -/
theorem outgoing_at_time
    {q L B T δ Tplus Cgeometry rn ap Rpair Cpair Cgrow K E ta sout S : ℝ}
    {N k : ℕ} {hq : 1 < q} (hnN : k+1 ≤ N) (hT1 : T ≤ 1)
    (hK : 16 ≤ K) (hR : Rpair ≤ 2) (hta : 0 ≤ ta) (hsout : 0 ≤ sout)
    (hEnd : time ta (Scales.tau q L (k+1)) sout+Scales.tau q L (k+1)*S ≤ T)
    (p : Parameters q L B N) (v0 : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq (TriggeredHierarchyInitialData.initial q L B p v0 ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v0 e) (ψ : ℝ)
    (u : ℝ → VortexState) (rot : Circle)
    (hOut : OutgoingStageData q L T (time ta (Scales.tau q L (k+1)) sout)
      S rn ap Rpair Cpair Cgrow K E N (k+1) (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ) u rot)
    (hFull : FullAgeImpulseData T q L δ Tplus Cgeometry K ta sout S N k
      (e ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ)) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
    let j := k+1
    let d := Scales.d q L j
    let Γ := Scales.Gamma q L j
    let τ := Scales.tau q L j
    let te := time ta τ sout
    ∀ v ∈ Icc (0:ℝ) S, let t := time te τ v
      t ∈ Icc (0:ℝ) 1 ∧
      (∀ i, Integrable (fun x : Plane => μ j i t x • x) volume ∧
        Integrable (fun x : Plane => μ j i t x*‖x-center (μ j i t)‖^2) volume) ∧
      0 ≤ groupedCost μ j t ∧
      groupedCost μ j t ≤ costCoefficient Cgeometry K*(d^2+Γ*t) ∧
      ‖impulse q L μ j t‖ ≤ impulseCoefficient Cgeometry K*Scales.h L^Scales.beta q*
        Scales.R L k^(Scales.nu q-3)*(Γ*d^2*t+Γ^2*t^2) := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
  let j := k+1
  let d := Scales.d q L j
  let Γ := Scales.Gamma q L j
  let τ := Scales.tau q L j
  let te := time ta τ sout
  have hd : 0 < d := Scales.d_pos q L j
  have hτ : 0 < τ := Scales.tau_pos q L j
  have hΓ : 0 < Γ := Scales.Gamma_pos q L j
  have hte : 0 ≤ te := add_nonneg hta (mul_nonneg hτ.le hsout)
  obtain ⟨P02,B02,P13,B13,h02,h13,hBounds,hMd,hMdS,hMom,hReg,hEvAC,hEmAC,hPos,hGrowth,hGeom,hRate⟩ := hOut
  intro v hv
  let t := time te τ v
  have ht : t ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hte (mul_nonneg hτ.le hv.1),
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hv.2 hτ.le)).trans hEnd).trans hT1⟩
  have hCore (i : Fin 4) : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (center (μ j i t)) d → μ j i t x=0 := by
    have hh := ((hBounds v hv).2 i).2.2.2.2.2.2
    filter_upwards [hh] with x hx
    exact fun hxout => hx (fun hi => hxout
      (Metric.closedBall_subset_closedBall (by nlinarith only [hR,hd]) hi))
  have hPairs : let y := fun i : Fin 4 => center (CanonicalSpatialRescaling.density d 1 (μ j i t))
      ‖GeneralPairs.d₁ y‖ ≤ 2 ∧ ‖GeneralPairs.d₂ y‖ ≤ 2 :=
    ⟨(hGeom v hv).2.1.2.le,(hGeom v hv).2.2.1.2.le⟩
  have hvtime : v ≤ t/τ := by
    apply (le_div_iff₀ hτ).2
    change v*τ ≤ te+τ*v
    nlinarith only [hte]
  have hQ : let y := fun i : Fin 4 => center (CanonicalSpatialRescaling.density d 1 (μ j i t))
      ‖GeneralPairs.q y‖ ≤ 7*(K+t/τ) :=
    (hGeom v hv).2.2.2.2.1.le.trans (by linarith only [hvtime])
  obtain ⟨hRows,hPairsPhysical,hMids,hVariance,hCost⟩ :=
    TriggeredHierarchyOutgoingQueryGroupedCostC1.at_time p v0 he ψ t ht j hnN hCore hPairs hQ
  have hB0 : 0 ≤ groupedCost μ j t := by
    exact add_nonneg (add_nonneg
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))))
      (Finset.sum_nonneg fun i _ => (hRows i).2.2.2.2.1)
  obtain ⟨hCB0,hCI0,hCBinit,hCBfull⟩ := coefficients (Cgeometry:=Cgeometry) hK
  have hA : 14*K+12 ≤ costCoefficient Cgeometry K :=
    (by linarith : 14*K+12 ≤ 14*K+64).trans hCBinit
  have hB : 14 ≤ costCoefficient Cgeometry K :=
    (by linarith : 14 ≤ 14*K+64).trans hCBinit
  have hBcost : groupedCost μ j t ≤ costCoefficient Cgeometry K*(d^2+Γ*t) := by
    exact hCost.trans ((add_le_add (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
      (by nlinarith only [mul_nonneg hΓ.le ht.1,hB] : 14*Γ*t ≤ costCoefficient Cgeometry K*(Γ*t))).trans_eq (by ring))
  have hF : 0 ≤ Γ*d^2*t+Γ^2*t^2 :=
    add_nonneg (mul_nonneg (mul_nonneg hΓ.le (sq_nonneg _)) ht.1)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hPow : 0 ≤ Scales.h L^Scales.beta q := Real.rpow_nonneg (Scales.h_pos L).le _
  have hRad : 0 ≤ Scales.R L k^(Scales.nu q-3) := Real.rpow_nonneg (Scales.R_pos L k).le _
  have hI := hFull.2.2.2 v hv
  have hImpulse : ‖impulse q L μ j t‖ ≤ impulseCoefficient Cgeometry K*Scales.h L^Scales.beta q*
      Scales.R L k^(Scales.nu q-3)*(Γ*d^2*t+Γ^2*t^2) := by
    refine hI.trans ?_
    calc
      _ ≤ costCoefficient Cgeometry K*Real.exp 64*
          (256*Scales.h L^Scales.beta q*Scales.R L k^(Scales.nu q-3))*(Γ*d^2*t+Γ^2*t^2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCBfull (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg (by norm_num) hPow) hRad)) hF
      _ = _ := by dsimp only [impulseCoefficient]; ring
  exact ⟨ht,fun i => ⟨(hRows i).1,(hRows i).2.2.2.1⟩,hB0,hBcost,hImpulse⟩

/-- The genuine initial envelope uses the same constants. Index zero keeps its
original cost row; the impulse row here requires `1 ≤ j`, with no fictitious
previous radius at the top index. The entire original packet is retained first. -/
theorem initial_at_time {q L K Cgeometry H : ℝ} {N : ℕ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (hK : 16 ≤ K)
    (hInitial : TriggeredHierarchyInitialNeutralEnvelopesC1.InitialEnvelopes q L K N μ H)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) H) {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    TriggeredHierarchyInitialNeutralEnvelopesC1.InitialEnvelopes q L K N μ H ∧
    ((∀ i, Integrable (fun x : Plane => μ j i t x • x) volume ∧
      Integrable (fun x : Plane => μ j i t x*‖x-center (μ j i t)‖^2) volume) ∧
    0 ≤ groupedCost μ j t ∧
    groupedCost μ j t ≤ costCoefficient Cgeometry K*((Scales.d q L j)^2+Scales.Gamma q L j*t) ∧
    ‖impulse q L μ j t‖ ≤ impulseCoefficient Cgeometry K*Scales.h L^Scales.beta q*
      Scales.R L (j-1)^(Scales.nu q-3)*
      (Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2)) := by
  refine ⟨hInitial,?_⟩
  obtain ⟨_,_,hCost,hImpulse⟩ := hInitial
  obtain ⟨hRows,hNonneg,hBound⟩ := hCost t ht j hjN
  obtain ⟨hCB0,hCI0,hCBinit,hCBfull⟩ := coefficients (Cgeometry:=Cgeometry) hK
  have hΓ : 0 ≤ Scales.Gamma q L j := (Scales.Gamma_pos q L j).le
  have hCostFactor : 0 ≤ (Scales.d q L j)^2+Scales.Gamma q L j*t :=
    add_nonneg (sq_nonneg _) (mul_nonneg hΓ ht.1)
  have hCI : 256*Real.exp 64*(14*K+64) ≤ impulseCoefficient Cgeometry K :=
    mul_le_mul_of_nonneg_left hCBinit (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have hPow : 0 ≤ Scales.h L^Scales.beta q := Real.rpow_nonneg (Scales.h_pos L).le _
  have hRad : 0 ≤ Scales.R L (j-1)^(Scales.nu q-3) :=
    Real.rpow_nonneg (Scales.R_pos L (j-1)).le _
  have hF : 0 ≤ Scales.Gamma q L j*(Scales.d q L j)^2*t+(Scales.Gamma q L j)^2*t^2 :=
    add_nonneg (mul_nonneg (mul_nonneg hΓ (sq_nonneg _)) ht.1)
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact ⟨hRows,hNonneg,hBound.trans (mul_le_mul_of_nonneg_right hCBinit hCostFactor),
    ((hImpulse j hj1 hjN).2.2 t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCI hPow) hRad) hF)⟩

end EulerLean.Patch.MatchedOutgoingNeutralEnvelopes
