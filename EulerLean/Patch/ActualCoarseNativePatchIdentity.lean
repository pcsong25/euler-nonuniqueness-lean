import EulerLean.Patch.ActualCoarsePatchFeedback
import EulerLean.Patch.HierarchyNormalizedPatchRemainderC1

/-! Source49,53--54: genuine original centroid jets identify the native
patch residual with the already paid physical nonself averaging error.
All times below are original physical times. The native zero origin and
both tau_j/tau_n factors are retained. No geometry or desired centroid
law is assumed in the exact identity, and no endpoint jet is asserted. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActualCoarseNativePatchIdentity
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField Scales
open SourceNormalizationJetsC1 ClusterCorrectedTransport CorrectedEnergyStatic
open ActualCoarsePatchFeedback
open scoped ENNReal Topology

/-- The literal native centroid-jet residual used in ObservedFullData. -/
def nativeRemainder (q L : ℝ) (j : ℕ) (Ω : ℝ → Plane → ℝ)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (t : ℝ) (i : Fin 4) : Plane :=
  let τ := tau q L j
  let ν := SourceNormalizationExteriorC1.components 0 τ (d q L j) (μ j)
  let un := velocity 0 τ (d q L j) (fun t => canonicalVelocity (Ω t))
  deriv (centroid (ν i)) (t/τ)-PrescribedExteriorTransport.sourcePointVelocity strength
    (centers ν) (ClusterVarianceDynamics.exteriorField strength ν un) (t/τ) i

section Original
variable {q L H t : ℝ} {j N : ℕ}
variable (hH : 0 < H) (hj : j ≤ N)
variable {Ω : ℝ → Plane → ℝ} {Ω0 : Plane → ℝ} {X Y : ℝ → Plane → Plane}
variable (hflow : Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω t)) X Y)
variable (hΩtr : Flow.ExactTransportOn H Ω Ω0 X) (hΩ1 : MemLp Ω0 1 volume) (hΩTop : MemLp Ω0 ⊤ volume)
variable (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ0 : ℕ → Fin 4 → Plane → ℝ)
variable (htr : ∀ k ≤ N, ∀ i, Flow.ExactTransportOn H (μ k i) (μ0 k i) X)
variable (hInit : Ω0 =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ0)
variable (h1 : ∀ k ≤ N, ∀ i, MemLp (μ0 k i) 1 volume)
variable (hTop : ∀ k ≤ N, ∀ i, MemLp (μ0 k i) ⊤ volume)
variable (hc : ∀ i, HasCompactSupport (μ0 j i))
variable (hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ j i))
  (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
variable (ht : t ∈ Ioo (0:ℝ) H)
include hH hj hflow hΩtr hΩ1 hΩTop μ0 htr hInit h1 hTop hc hμ ht

/-- Current norm bounds and the true signed self-cancellation precede the
physical nonself average and its genuine interior centroid derivative. -/
theorem centroid_jet (i : Fin 4) :
    Integrable (fun x : Plane => μ j i t x •
      HierarchyVelocitySplitting.nonself q L N j i strength (fun k l => μ k l t) x) volume ∧
    HasDerivAt (centroid (μ j i))
      (∫ x : Plane, μ j i t x •
        HierarchyVelocitySplitting.nonself q L N j i strength (fun k l => μ k l t) x) t := by
  have htC := Ioo_subset_Icc_self ht
  have hcur1 (k : ℕ) (hk : k ≤ N) (l : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (h1 k hk l) t htC).1
  have hcurTop (k : ℕ) (hk : k ≤ N) (l : Fin 4) :=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (hTop k hk l) t htC).1
  have hSelf := HierarchyCentroidAverage.self_free_mean q L hj strength (fun k l => μ k l t) i hcur1 hcurTop
  have hCanon : canonicalVelocity (Ω t)=
      canonicalVelocity (HierarchyVelocitySplitting.density q L N strength (fun k l => μ k l t)) := by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L N strength hflow hΩtr hΩ1 hΩTop
      μ μ0 htr hInit h1 hTop t htC x).2.2.2.1
  have hJet := (CanonicalCentroidC1.centroid_c1 hH hflow hΩtr hΩ1 hΩTop (htr j hj i)
    (memLp_one_iff_integrable.mp (h1 j hj i)) (hc i) (hμ i)).2.2.2.1 t ht
  refine ⟨hSelf.2.2.2.1,?_⟩
  convert! hJet using 1
  rw [hCanon,hSelf.2.2.2.2]

/-- The normalization is proved for the actual derivative, then the
self-free jet identifies the full physical integral remainder. -/
theorem native_at :
    nativeRemainder q L j Ω μ t=(tau q L j/d q L j) • pointRemainder q L N j μ t := by
  have hτ := tau_pos q L j
  have hTime : time 0 (tau q L j) (t/tau q L j)=t := by
    rw [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hNorm := HierarchyNormalizedPatchRemainderC1.identity_at hH hj strength
    hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ (tin:=0) (s:=t/tau q L j) (by rwa [hTime])
  funext i
  have hEq := (hNorm.2 i).2.2.2.2.2.2.2.2
  simp only [hTime] at hEq
  change nativeRemainder q L j Ω μ t i=_ at hEq
  rw [hEq]
  have hJet := (centroid_jet hH hj hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ ht i).2
  rw [hJet.deriv]
  change _=(tau q L j/d q L j) •
    ((∫ x : Plane, μ j i t x • HierarchyVelocitySplitting.nonself q L N j i strength (fun k l => μ k l t) x)-
      (HierarchyExteriorFiniteGradient.field q L N j strength (fun k l => μ k l t) (center (μ j i t))+
        ∑ l ∈ Finset.univ.erase i, (Gamma q L j*strength l) • kernel (center (μ j i t)-center (μ j l t))))
  congr 1
  exact sub_sub _ _ _

/-- Both projections retain the original receiver/native clock ratio.
The Jacobian and angular covector act on the exact same four residuals. -/
theorem projected_at (n : ℕ) (p : FullChartSmooth.Parameters) :
    (tau q L n/tau q L j) • HierarchySourceShapeResidualC1.patch p
      (nativeRemainder q L j Ω μ t)=shapeCorrection q L N n j μ p t ∧
    (tau q L n/tau q L j) • HierarchySourcePhaseResidualC1.patch p
      (nativeRemainder q L j Ω μ t)=phaseCorrection q L N n j μ p t := by
  have hEq := native_at hH hj hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ ht
  have hCancel : (tau q L n/tau q L j)*(tau q L j/d q L j)=tau q L n/d q L j :=
    div_mul_div_cancel₀ (tau_pos q L j).ne'
  rw [hEq]
  constructor
  · simp only [HierarchySourceShapeResidualC1.patch,shapeCorrection,
      SourceShapePatchComparison.action,map_smul,smul_smul,hCancel]
  · simp only [HierarchySourcePhaseResidualC1.patch,phaseCorrection,map_smul,
      SourcePhaseProjection.angular_smul,smul_eq_mul]
    rw [←mul_assoc,hCancel]

end Original
section Pair
variable {q L H t : ℝ} {n N : ℕ} (j : Fin n)
variable (hH : 0 < H) (hnN : n ≤ N)
variable {Ω : Fin 2 → ℝ → Plane → ℝ} {Ω0 : Fin 2 → Plane → ℝ}
variable {X Y : Fin 2 → ℝ → Plane → Plane}
variable (hflow : ∀ h, Flow.IsInvertibleRegularLagrangianFlowOn H (fun t => canonicalVelocity (Ω h t)) (X h) (Y h))
variable (hΩtr : ∀ h, Flow.ExactTransportOn H (Ω h) (Ω0 h) (X h))
variable (hΩ1 : ∀ h, MemLp (Ω0 h) 1 volume) (hΩTop : ∀ h, MemLp (Ω0 h) ⊤ volume)
variable (μ : Fin 2 → ℕ → Fin 4 → ℝ → Plane → ℝ) (μ0 : Fin 2 → ℕ → Fin 4 → Plane → ℝ)
variable (htr : ∀ h k, k ≤ N → ∀ i, Flow.ExactTransportOn H (μ h k i) (μ0 h k i) (X h))
variable (hInit : ∀ h, Ω0 h =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 h))
variable (h1 : ∀ h k, k ≤ N → ∀ i, MemLp (μ0 h k i) 1 volume)
variable (hTop : ∀ h k, k ≤ N → ∀ i, MemLp (μ0 h k i) ⊤ volume)
variable (hc : ∀ h i, HasCompactSupport (μ0 h j i))
variable (hμ : ∀ h i, AEStronglyMeasurable (Function.uncurry (μ h j i))
  (((volume : Measure ℝ).restrict (Icc 0 H)).prod (volume : Measure Plane)))
variable (htH : t ∈ Ioo (0:ℝ) H)
include hH hnN hflow hΩtr hΩ1 hΩTop μ0 htr hInit h1 hTop hc hμ htH

/-- Both original histories use the same native index and receiver clock.
No comparison of phases, fields or averaging errors is an input. -/
theorem paired_at (p : Fin 2 → FullChartSmooth.Parameters) :
    (tau q L n/tau q L j) •
      (HierarchySourceShapeResidualC1.patch (p 1) (nativeRemainder q L j (Ω 1) (μ 1) t)-
       HierarchySourceShapeResidualC1.patch (p 0) (nativeRemainder q L j (Ω 0) (μ 0) t))=
      shapeCorrection q L N n j (μ 1) (p 1) t-shapeCorrection q L N n j (μ 0) (p 0) t ∧
    (tau q L n/tau q L j) •
      (HierarchySourcePhaseResidualC1.patch (p 1) (nativeRemainder q L j (Ω 1) (μ 1) t)-
       HierarchySourcePhaseResidualC1.patch (p 0) (nativeRemainder q L j (Ω 0) (μ 0) t))=
      phaseCorrection q L N n j (μ 1) (p 1) t-phaseCorrection q L N n j (μ 0) (p 0) t := by
  have hEach (h : Fin 2) := projected_at hH (j.isLt.le.trans hnN) (hflow h) (hΩtr h)
    (hΩ1 h) (hΩTop h) (μ h) (μ0 h) (htr h) (hInit h) (h1 h) (hTop h) (hc h) (hμ h) htH n (p h)
  simp only [smul_sub,(hEach 1).1,(hEach 0).1,(hEach 1).2,(hEach 0).2,and_self]

/-- The genuine physical payment now applies to the LITERAL native patch
rows in the coupled chart equation. All graph-clock/variance/geometry
packets are retained; the two moment tails remain literal for their
already proved quiet/activated original-history suppliers. -/
theorem paid_native {T κ Λ τStar Cy Cfine M C Caction Cphase Cv : ℝ}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hCy : 0 ≤ Cy) (hAction : 0 ≤ Caction) (hPhase : 0 ≤ Cphase)
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hFull : HierarchyQuietSelectedCoarseComparisonC1.PaidFullGradientCoordinateData
      q L T κ Λ τStar Cy Cfine (fun _ => N) μ n Φ G)
    (hShape : HierarchyQuietSelectedCommonProjectionsC1.CoarseShapePatchData
      q L T κ Λ (1/8) M C τStar Cy Caction (fun _ => N) strength μ n Φ G)
    (hPatch : HierarchyQuietSelectedCoarseComparisonC1.CoarsePhasePatchData
      q L T κ Λ (1/8) M C τStar Cy Cphase (fun _ => N) strength μ n Φ G)
    (ht : t ∈ Icc (0:ℝ) T) (hClock : ∀ k : Fin n, t/tau q L k ≤ τStar)
    (hEta : eta q L j ≤ 1)
    (hVar : ∀ h : Fin 2, (∑ i : Fin 4, variance (μ h n i t)) ≤ 8*Cv*(a q L n)^2) :
    let p := fun h => HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ h) j (Φ j.castSucc h) t
    let E := HierarchyQuietSelectedLowerCoordinateC1.coordinateMaximum q L κ Λ μ n Φ G t
    let F := ‖HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 1) n (Φ (Fin.last n) 1) t-
      HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ 0) n (Φ (Fin.last n) 0) t‖
    let B := ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 0)+
      ActivatedLargerObserverTailBounds.tailWeight q L t N n (μ 1)
    let price := fun Cp => feedbackCoefficient M C Cy Cp*(tau q L n/tau q L j+tau q L n*h L^beta q)*E+
      Cp*C*(256*Cfine*(positionRatio q L n)^3*F+90112*Cv*(eta q L n)^2+4*B)
    ‖(tau q L n/tau q L j) •
      (HierarchySourceShapeResidualC1.patch (p 1) (nativeRemainder q L j (Ω 1) (μ 1) t)-
       HierarchySourceShapeResidualC1.patch (p 0) (nativeRemainder q L j (Ω 0) (μ 0) t))‖ ≤ price Caction ∧
    |(tau q L n/tau q L j) •
      (HierarchySourcePhaseResidualC1.patch (p 1) (nativeRemainder q L j (Ω 1) (μ 1) t)-
       HierarchySourcePhaseResidualC1.patch (p 0) (nativeRemainder q L j (Ω 0) (μ 0) t))| ≤ price Cphase := by
  dsimp only
  have hIdent := paired_at j hH hnN hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hc hμ htH
    (fun h => HierarchyQuietSelectedLowerCoordinateC1.actualParameters q L (μ h) j (Φ j.castSucc h) t)
  rw [hIdent.1,hIdent.2]
  exact from_packets hM hC hCy hAction hPhase μ Φ G hFull hShape hPatch j t ht hClock hEta hVar

end Pair
end EulerLean.Patch.ActualCoarseNativePatchIdentity
