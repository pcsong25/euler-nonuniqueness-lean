import EulerLean.Patch.OriginalJointPositiveCrossing
import EulerLean.Patch.HierarchyQuietSelectedInitialMeanC1

/-! The top input angle of page 69 is the original physical rotation
translated by the quiet initial phase and π/4. The adjacent initial line
is the positive real axis for every original solution. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalTopReceiverEntry
open Set MeasureTheory Euler Vortex Scales CorrectedEnergyStatic
open HierarchyQuietSelectedTriggeredInitializationC1 HierarchyQuietSelectedInitialMeanC1
open QuietHierarchyEulerParameterFamily (Parameters)
open MaterialGeometricFirstExit OriginalMaterialDonorQuery MaterialReceiverSectionPhase OriginalReceiverStoppedCharts

/-- One quiet lift, fixed before the original angle, identifies the
printed initial phase throughout the entire original parameter line. -/
theorem at_physical_zero {q L B δ rn CQ : ℝ} {N : ℕ} {hq₀ : 1<q}
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ : QuietData q L B δ rn CQ N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hMatch : LowerMatchingData q L B N p u eQ eT) (hMean : InitialMeanData q L B N p u eT)
    (hL : Real.log 8≤L) (hWidth : ∀ j : ℕ,B*ReferenceBox.width q L j<1/16) (k : Fin (N+1)) (hk : (k:ℕ)<N) :
    ∃ φ : ℝ → ℝ, QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φ ∧
    ∀ x : ℝ,
      let ψ := x-φ 0-Real.pi/4
      let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
      let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let Ω := (eT ψ).vorticity
      line μ k 0=(↑(R L k-R L ((k:ℕ)+1)) : Plane) ∧ 0<R L k-R L ((k:ℕ)+1) ∧
      relative μ k 0 ψ φ=x ∧ region q L δ rn CQ k Ω μ μ₀ Strict 0 ∧
      (∀ t ∈ Icc (0:ℝ) 0,region q L δ rn CQ k Ω μ μ₀ Weak t) := by
  obtain ⟨φ,hφ⟩ := quiet_lift hQ hWidth k
  refine ⟨φ,hφ,?_⟩
  intro x
  let ψ := x-φ 0-Real.pi/4
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  have hCenter (j : ℕ) (hj : j≤N) : SourceMeanCenter.mean (fun i => TransportMoment.centroid (μ j i)) 0=(R L j:Plane) := by
    calc
      _ = SourceRigidResidual.mean (fun i => center (μ j i 0)) := by
        simp only [SourceMeanCenter.mean,TransportMoment.centroid,CorrectedEnergyStatic.center,SourceRigidResidual.mean,Vortex.centroid,
          Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
        exact inv_mul_eq_div _ _
      _ = _ := (hMean ψ ⟨j,Nat.lt_succ_of_le hj⟩).2.2.2.1
  have hLine : line μ k 0=(↑(R L k-R L ((k:ℕ)+1)):Plane) := by
    simp only [line,hCenter k hk.le,hCenter ((k:ℕ)+1) hk,Complex.ofReal_sub]
  have hGap : 0<R L k-R L ((k:ℕ)+1) := by
    have hRatio := (div_lt_iff₀ (R_pos L k)).mp (radialRatio_lt_one (L_pos_of_log_eight_le hL) k)
    simpa only [one_mul,sub_pos] using hRatio
  have hArg : Complex.arg (line μ k 0)=0 := hLine ▸ Complex.arg_ofReal_of_nonneg hGap.le
  have hI := entry_at_physical_zero hk p u eQ eT hQ hTag hMatch ψ
  refine ⟨hLine,hGap,?_,hI,?_⟩
  · change ψ+φ 0+Real.pi/4-2*Complex.arg (line μ k 0)=x
    rw [hArg]
    dsimp only [ψ]
    ring
  · intro t ht
    obtain rfl : t=0 := le_antisymm ht.2 ht.1
    intro j
    obtain ⟨hc,hm,hv,ha⟩ := hI j
    exact ⟨hc.le,hm.le,hv.le,interior_subset ha⟩

end EulerLean.Patch.OriginalTopReceiverEntry
