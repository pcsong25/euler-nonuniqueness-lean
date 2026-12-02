import EulerLean.Patch.OriginalLowerShortClockConcentration
import EulerLean.Patch.MaterialCombinedGeometricStop

/-! The strict prior sublevel for an inactive receiver. Its entire earlier
history is short on its own clock, up to the last finer physical section.
This is the prior-time condition for continuity of a first positive hit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDormantReceiverDifference
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1
open ClusterCorrectedTransport OriginalLowerShortClockConcentration HierarchySourceCurrentWeightedDefectC1
open HierarchyQuietSelectedTriggeredInitializationC1 MaterialCombinedGeometricStop
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped Topology

theorem eventually_below {q B δ rn C hStar Csched : ℝ} (hq : 3≤q) (hδ : 0<δ) (hδmax : δ≤1/64)
    (hrn : 0<rn) (hrn₁ : rn≤1/16) (hC : 1≤C) (hh : 0<hStar) (hCs : 0≤Csched) :
    ∀ᶠ L : ℝ in atTop,∀ {ε η T : ℝ} {N m : ℕ} {hq₀ : 1<q},
    ∀ (degrees : Finset ℕ), QuietNumericalData q L B ε δ rn η (2*C) degrees →
    ∀ (p : Parameters q L B N) (u : ℝ→VortexState)
      (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
      (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)),
    QuietData q L B δ rn C N eQ p → TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT →
    LowerMatchingData q L B N p u eQ eT → ∀ (ψ:ℝ) (j:Fin (N+1)),(j:ℕ)<m → m≤N → 0<T → T≤1 →
    T≤Csched*(∑ k∈Finset.Icc m N,tau q L k*(1+ell q L k)) →
    let Ω := (eT ψ).vorticity
    let μ := fun b : Fin 2=>if b=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F := IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z := TransportedCanonicalReference.reference 1 Ω
    (∀ t∈Icc (0:ℝ) T,∀ k≤N,SourceSupportRadiusContinuity.rawRadius (μ₀ k) F (fun _ z=>Z z+(R L k:Plane)) t≤δ*R L k) →
    (∀ t∈Icc (0:ℝ) T,axes q L j (μ 1) t∈SourceQuietChartClosure.sourceBox) →
    (∀ t∈Icc (0:ℝ) T,SourceSupportRadiusContinuity.rawRadius (μ₀ j) F (centers (μ 1 j)) t≤d q L j*(rn/2)) →
    (∀ t∈Icc (0:ℝ) T,(∑ i:Fin 4,CorrectedEnergyStatic.variance (μ 1 j i t))≤8*C*(a q L j)^2) →
    ∀ t∈Icc (0:ℝ) T,|physicalDifference q L j μ t|≤hStar/2 := by
  filter_upwards [eventually_early_margin (B:=B) (C:=C) hq (half_pos hh) zero_lt_one hCs] with L hPrice
  intro ε η T N m hq₀ degrees hNum p u eQ eT hQ he hMatch ψ j hj hm hT hT₁ hSchedule
  dsimp only
  intro hM hB hCore hVar t ht
  let τ := tau q L j
  have hτ : 0<τ := tau_pos q L j
  have hNat : t/τ∈Icc (0:ℝ) (T/τ) := ⟨div_nonneg ht.1 hτ.le,div_le_div_of_nonneg_right ht.2 hτ.le⟩
  have hI := (unstable_increment hq hδ hδmax hrn hrn₁ hC hT hT₁ degrees hNum hQ he hMatch ψ j
    (hj.trans_le hm) hM hB hCore hVar (t/τ) hNat).2
  dsimp only [time] at hI
  rw [zero_add,mul_div_cancel₀ _ hτ.ne'] at hI
  obtain ⟨_,hW,hPay⟩ := hPrice j m N hj t ht.1 (ht.2.trans hSchedule)
  have hV := abs_nonneg (HierarchySourceStableBoundC1.stableConstant (2*C))
  have hTerm := mul_le_of_le_one_right hV hW
  exact hI.trans ((add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hTerm) hNat.1) (le_refl _)).trans
    (hPay.trans (min_le_left _ _)))

end EulerLean.Patch.OriginalDormantReceiverDifference
