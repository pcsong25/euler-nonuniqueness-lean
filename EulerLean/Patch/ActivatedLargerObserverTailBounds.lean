import EulerLean.Patch.ActivatedDeepGradientTailsC1
import EulerLean.Patch.HierarchyUpperNeutralNormalizedC1
import EulerLean.Scales.HierarchyNeutralTailWeights
import EulerLean.Patch.HierarchyQuietSelectedLowerGraphSlopeC1

/-! Printed48, (5.14). Actual already activated donors supply the three
physical tail orders near EVERY larger observing configuration. Native
section clocks remain separate, and all impulse bounds use physical t.
This does not construct simultaneous material-section availability. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ActivatedLargerObserverTailBounds
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open SourceNormalizationJetsC1 HierarchyQuietSelectedNeutralUpperC1
open MatchedOutgoingNeutralEnvelopes ActivatedDeepGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

local instance : NormedAddCommGroup (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] Plane) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (Plane →L[ℝ] (Plane →L[ℝ] Plane)) := ContinuousLinearMap.toNormedSpace

/-- The literal physical forcing appearing in the existing coarse graph row. -/
def tailWeight (q L t : ℝ) (N n : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) : ℝ :=
  16*(tau q L n/(R L n)^3)*(∑ j ∈ Finset.Ico (n+1) (N+1), ‖impulse q L μ j t‖)+
    96*(tau q L n/(R L n)^4)*
      (∑ j ∈ Finset.Ico (n+1) (N+1), Gamma q L j*groupedCost μ j t)

/-- At any common covered time, true original tags and actual material
packets give the Gaussian forcing and all three field orders. The observer
may be any k≤n; n>0 is automatic whenever a strictly larger k<n is present.
The preceding local arc lengths and geometry constants stay donor-specific. -/
theorem at_time {q L B δ Cgeometry K a b t : ℝ} {N n k : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (hn : 1 ≤ n) (hkn : k ≤ n) (ha : 0 ≤ a) (hb : b ≤ 1)
    (p : Parameters q L B N) (v0 : VortexState)
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v0 ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v0 e) (ψ : ℝ)
    (hCover : ActivatedCoverage q L δ Cgeometry K a b N (n-1) (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ)) (ht : t ∈ Icc a b)
    (x : Plane)
    (hMacro : ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(R L j:Plane))
        (δ*R L j) → TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ j i t y=0)
    (hx : x ∈ Metric.closedBall (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(R L k:Plane))
      (2*δ*R L k)) :
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
    let U := HierarchyNormalizedRemoteSplit.upper q L N n strength μ t
    let ω := fun y : Plane => ∑ j ∈ Finset.Ico (n+1) (N+1),
      ClusterEnergy.vorticity (fun i => Gamma q L j*strength i) (fun i => μ j i t) y
    let CI := impulseCoefficient Cgeometry K
    let CB := costCoefficient Cgeometry K
    let s := t/tau q L n
    Integrable ω volume ∧ canonicalVelocity ω=U ∧
    Integrable (fun y : Plane => ω y • kernel (x-y)) volume ∧
    Integrable (fun y : Plane => ω y • KernelGradient.gradient (x-y)) volume ∧
    Integrable (fun y : Plane => ω y • KernelSecondOperator.secondOperator (x-y)) volume ∧
    HasFDerivAt U (fderiv ℝ U x) x ∧ HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x ∧
    tailWeight q L t N n μ ≤ epsilon q L n*(32*CI*(s+s^2)+192*CB*(1+s)) ∧
    (tau q L n/R L n)*‖U x‖ ≤ epsilon q L n*(8*CI*(s+s^2)+32*CB*(1+s)) ∧
    tau q L n*‖fderiv ℝ U x‖ ≤ epsilon q L n*(32*CI*(s+s^2)+192*CB*(1+s)) ∧
    (tau q L n*R L n)*‖fderiv ℝ (fderiv ℝ U) x‖ ≤
      epsilon q L n*(192*CI*(s+s^2)+1536*CB*(1+s)) := by
  dsimp only
  let μ := TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p v0 ψ
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have hRange : n-1+2=n+1 := by omega
  have hEnv := envelopes_at hK p v0 he ψ hCover ht
  obtain ⟨hCB,hCI,_,_⟩ := coefficients (Cgeometry:=Cgeometry) hK
  have hi := HierarchyNeutralTailWeights.impulse_bound hq hL hCI ht1.1 n N
    (fun j => ‖impulse q L μ j t‖) (fun j hj => (hEnv j (by simpa only [hRange] using hj)).2.2.2)
  have hc := HierarchyNeutralTailWeights.cost_bound hq hL hCB ht1.1 n N
    (fun j => groupedCost μ j t) (fun j hj => (hEnv j (by simpa only [hRange] using hj)).2.2.1)
  obtain ⟨hFlow,_,_,_,_,hTr,hInitial,_⟩ := TriggeredHierarchyFiniteTagDataC1.properties p v0 he ψ
  have hPhysical := HierarchyUpperNeutralNormalizedC1.bounds (q:=q) hL hδ hδmax hkn hFlow μ μ₀
    (fun j hj i => hTr j i) (fun j hj i => (hInitial j hj i).1)
    (fun j hj i => (hInitial j hj i).2.1) (fun j hj i => (hInitial j hj i).2.2.1)
    (fun j hj i => (hInitial j hj i).2.2.2.1) t ht1
    (TransportedCanonicalReference.reference 1 (e ψ).vorticity t) x hMacro hx
  obtain ⟨hSpatial,_,_,hV,hD,hH⟩ := hPhysical
  obtain ⟨_,hTail,_,hEq,hKer,hGrad,hHess,_,_,hFD,hHD,_,_⟩ := hSpatial
  refine ⟨hTail,hEq,hKer,hGrad,hHess,hFD.differentiableAt.hasFDerivAt,
    hHD.differentiableAt.hasFDerivAt,?_,?_,?_,?_⟩
  · change tailWeight q L t N n μ ≤ _
    unfold tailWeight
    nlinarith only [hi,hc]
  · have hh : (tau q L n/R L n)*‖HierarchyNormalizedRemoteSplit.upper q L N n strength μ t x‖ ≤
        4*(tau q L n/(R L n)^3)*(∑ j ∈ Finset.Ico (n+1) (N+1), ‖impulse q L μ j t‖)+
        16*(tau q L n/(R L n)^4)*(∑ j ∈ Finset.Ico (n+1) (N+1), Gamma q L j*groupedCost μ j t) := by
      simpa only [impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using hV
    nlinarith only [hi,hc,hh]
  · have hh : tau q L n*‖fderiv ℝ (HierarchyNormalizedRemoteSplit.upper q L N n strength μ t) x‖ ≤
        16*(tau q L n/(R L n)^3)*(∑ j ∈ Finset.Ico (n+1) (N+1), ‖impulse q L μ j t‖)+
        96*(tau q L n/(R L n)^4)*(∑ j ∈ Finset.Ico (n+1) (N+1), Gamma q L j*groupedCost μ j t) := by
      simpa only [impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using hD
    nlinarith only [hi,hc,hh]
  · have hh : (tau q L n*R L n)*‖fderiv ℝ (fderiv ℝ (HierarchyNormalizedRemoteSplit.upper q L N n strength μ t)) x‖ ≤
        96*(tau q L n/(R L n)^3)*(∑ j ∈ Finset.Ico (n+1) (N+1), ‖impulse q L μ j t‖)+
        768*(tau q L n/(R L n)^4)*(∑ j ∈ Finset.Ico (n+1) (N+1), Gamma q L j*groupedCost μ j t) := by
      simpa only [impulse,groupedCost,SourceRigidResidual.mean,mul_assoc] using hH
    nlinarith only [hi,hc,hh]

/-- The actual quiet supplier has no pair-growth age in its cost term.
Its signed impulse still uses the full original physical time. -/
theorem quiet_weight {q L t : ℝ} {N n : ℕ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (hN : NeutralData q L N μ) (ht : t ∈ Icc (0:ℝ) 1) :
    tailWeight q L t N n μ ≤ epsilon q L n*
      (32*impulseConstant*(t/tau q L n+(t/tau q L n)^2)+192*costConstant) := by
  have hCI : 0 ≤ impulseConstant := by dsimp only [impulseConstant]; positivity
  have hCB : 0 ≤ costConstant := by norm_num [costConstant]
  have hi := HierarchyNeutralTailWeights.impulse_bound hq hL hCI ht.1 n N
    (fun j => ‖impulse q L μ j t‖) (by
      intro j hj
      have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      exact ((hN j hjN).2 t ht).2.2.2 (by have h := (Finset.mem_Ico.mp hj).1; omega))
  have hc := HierarchyNeutralTailWeights.cost_bound (t:=0) hq hL hCB le_rfl n N
    (fun j => groupedCost μ j t) (by
      intro j hj
      have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2
      simpa only [mul_zero,add_zero] using ((hN j hjN).2 t ht).2.2.1)
  simp only [zero_div,add_zero] at hc
  unfold tailWeight
  nlinarith only [hi,hc]

/-- Insert the two genuine tail suppliers in the existing original-clock
graph comparison of the SAME quiet/triggered histories. Fine shape and
variance are deliberately retained, including the source's p_n cubed.
No desired gradient discrepancy or final triangular inequality is input. -/
theorem graph_at_time {q L B δ Cgeometry K a b t T κ Λ σObs τStar Cgraph Cy : ℝ}
    {N n : ℕ} {hq₀ : 1 < q}
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64)
    (hK : 16 ≤ K) (hn : 1 ≤ n) (ha : 0 ≤ a) (hb : b ≤ T) (hT1 : T ≤ 1)
    (hC : 0 ≤ Cgraph) (p : Parameters q L B N) (v0 : VortexState)
    (eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    {e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p v0 ψ)}
    (he : TriggeredHierarchyEulerParameterFamily.TagData p v0 e) (ψ : ℝ)
    (hQuiet : NeutralData q L N (QuietHierarchyInitialCarrier.tag eQ p))
    (Φ : Fin (n+1) → Fin 2 → ℝ → ℝ)
    (G : Fin n → Fin 4 → Fin 2 → ℝ → WeightedWienerSpace.Space ℤ)
    (hGraph : HierarchyQuietSelectedLowerGraphSlopeC1.GraphSlopeData q L T κ Λ σObs τStar Cgraph Cy
      (fun _ => N) (fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
        else TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ) n Φ G)
    (hNative : ∀ j : Fin n, t/tau q L j ≤ τStar)
    (hCover : ActivatedCoverage q L δ Cgeometry K a b N (n-1) (e ψ).vorticity
      (TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ)) (ht : t ∈ Icc a b)
    (hMacro : ∀ j ≤ N, ∀ i, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference 1 (e ψ).vorticity t+(R L j:Plane))
        (δ*R L j) → TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ j i t y=0) :
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p
      else TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ
    let ρ := fun h i => μ h n i t
    let s := t/tau q L n
    let Ecoord := HierarchyQuietSelectedLowerCoordinateC1.coordinateMaximum q L κ Λ μ n Φ G t
    ∀ (k : Fin n) (i : Fin 4),
      let τ := tau q L k
      let Hk := min (T/τ) τStar
      let modes := fun z => WeightedWienerSpace.coefficients (CircularMultiplier.weight (κ/4) 1)
        (G k i 0 (z/(eta q L k)^2)-G k i 1 (z/(eta q L k)^2))
      let Eki := fun u => WienerTerminalDini.terminalNorm κ Λ (κ/2) Hk 1 modes (u/τ)
      let coeff := (1+768/σObs^3+67584/σObs^4)*(tau q L n/τ)+22528*tau q L n*h L^beta q
      ∀ e > 0, ∀ᶠ z : ℝ in nhdsWithin 0 (Ioi 0),
        tau q L n*(Eki (t+z)-Eki t)/z ≤ Cgraph*
          (coeff*((5+4*Cy)*Ecoord)+
            16*(positionRatio q L n)^3*HierarchyNthSourceGradientClock.shapeDifference q L n (ρ 0) (ρ 1)+
            1408*(eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n (ρ 0) (ρ 1)+
            epsilon q L n*((32*impulseCoefficient Cgeometry K*(s+s^2)+192*costCoefficient Cgeometry K*(1+s))+
              (32*impulseConstant*(s+s^2)+192*costConstant)))+e := by
  dsimp only
  intro k i ε hε
  have htT : t ∈ Icc (0:ℝ) T := ⟨ha.trans ht.1,ht.2.trans hb⟩
  have ht1 : t ∈ Icc (0:ℝ) 1 := ⟨htT.1,htT.2.trans hT1⟩
  let Z := TransportedCanonicalReference.reference 1 (e ψ).vorticity t
  obtain ⟨_,_,_,_,_,_,_,hTrig,_,_,_⟩ := at_time hq hL hδ hδmax hK hn (k:=n) le_rfl ha
    (hb.trans hT1) p v0 he ψ hCover ht (Z+(R L n:Plane)) hMacro
      (Metric.mem_closedBall_self (mul_nonneg (mul_nonneg (by norm_num) hδ) (R_pos L n).le))
  have hQ := quiet_weight hq hL hQuiet ht1 (n:=n)
  have hRows := hGraph t htT hNative k i ε hε
  filter_upwards [hRows] with z hz
  apply hz.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ hC
  have hPair := add_le_add hQ hTrig
  change _ ≤ _ at hPair
  have hPay := add_le_add (le_refl
    (((1+768/σObs^3+67584/σObs^4)*(tau q L n/tau q L k)+22528*tau q L n*h L^beta q)*
      ((5+4*Cy)*HierarchyQuietSelectedLowerCoordinateC1.coordinateMaximum q L κ Λ
        (fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ)
        n Φ G t)+
      16*(positionRatio q L n)^3*HierarchyNthSourceGradientClock.shapeDifference q L n
        (fun i => QuietHierarchyInitialCarrier.tag eQ p n i t) (fun i => TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ n i t)+
      1408*(eta q L n)^2*HierarchyNthSourceGradientClock.varianceFactor q L n
        (fun i => QuietHierarchyInitialCarrier.tag eQ p n i t) (fun i => TriggeredHierarchyFiniteTagDataC1.tag p v0 e ψ n i t))) hPair
  simpa only [tailWeight,impulse,groupedCost,SourceRigidResidual.mean,Fin.isValue,ite_true,
    show (1:Fin 2) ≠ 0 by decide,ite_false,add_assoc] using hPay.trans_eq (by ring)

end EulerLean.Patch.ActivatedLargerObserverTailBounds
