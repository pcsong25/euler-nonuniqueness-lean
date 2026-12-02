import EulerLean.Patch.TriggeredHierarchyTopOutgoingPrefixC1
import EulerLean.Scales.TriggeredOutgoingInitialParameters

/-!
# Actual uniform top outgoing initialization after one fixed scale

Printed15,21--25,41--44,69. ONE pair factory supplies its constants before
K. ONE full selected source orbit then precedes Cstar and an ALL-later
scale threshold. Each later scale/cutoff/given quiet parameter constructs
ONE actual original Euler family before all real-angle prefix queries.
These are genuine positive-prefix initializations, not a quiet selection
or a prolonged nonexit/shooting theorem.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField
open QuietHierarchyEulerParameterFamily (Parameters)
open SignedMoment GeneralPairs KernelGradient RemoteGradient ReceiverCoefficient TriggeredHierarchyInitialData
open scoped ENNReal Topology

/-- The ENTIRE selected260 source witness, retained only as an OUTPUT. -/
def SelectedSourceData (K a C₀ : ℝ) (u : ℝ → VortexState) : Prop :=
      (∀ t∈Ioi a, u t∈EulerLean.Vortex.collisionFree ∧ HasDerivAt u (isolatedField (u t)) t) ∧
      Intrinsic.A (u 0).1 (u 0).2=1 ∧ ActualSaddle.V (u 0).1 (u 0).2=0 ∧
      0<ActualSaddle.U (u 0).1 (u 0).2 ∧ 0<Intrinsic.C (u 0).1 (u 0).2 ∧
      Intrinsic.R (u 0).1 (u 0).2=8*K^2 ∧ OutgoingAsymptotics.outDirection u=1 ∧
    (∀ σ γ : ℝ, 0 < σ → 0 < γ → ∀ ψ : ℝ,
      let r := σ ^ 2 / γ
      0 < r ∧
      (∑ i : Fin 4, γ * strength i) = 0 ∧
      IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi 0) ∧
      |(∫ s in Ioi 0, Real.exp (-lambda * s) * actualForcing u r ψ s) -
        SignedCoefficient.H ψ| ≤ C₀ * r ∧
      (∀ S ≥ 0, IntegrableOn (fun s => Real.exp (-lambda * s) * actualForcing u r ψ s) (Ioi S) ∧
        |∫ s in Ioi S, Real.exp (-lambda * s) * actualForcing u r ψ s| ≤
          C₀ * (1 + S + r) * Real.exp (-lambda * S)) ∧
      ∀ s ≥ 0,
        let y := sourcePositions u σ γ ψ s
        signedImpulse y = 0 ∧
        γ • secondMoment y = γ ^ 2 • actualMoment u r ψ s ∧
        ‖actualMoment u r ψ s - (2 * s) • modeTensor (rotation (Circle.exp ψ) 1)‖ ≤ C₀ * r ∧
        |actualForcing u r ψ s - SignedCoefficient.leadingForcing ψ s| ≤ C₀ * r ∧
        |actualForcing u r ψ s| ≤ C₀ * (s + r) ∧
        ∀ D > 0, (∀ i : Fin 4, ‖y i‖ ≤ D / 2) →
          γ • sourceGradient (D : Plane) y =
            thirdContraction (D : Plane) (γ • secondMoment y) + sourceRemainder (D : Plane) γ y ∧
          ‖sourceRemainder (D : Plane) γ y‖ ≤ C₀ * γ / D ^ 5 *
            (‖y 0‖ ^ 3 + ‖y 1‖ ^ 3 + ‖y 2‖ ^ 3 + ‖y 3‖ ^ 3) ∧
          ‖sourceRemainder (D : Plane) γ y‖ ≤ C₀ * γ / D ^ 5 *
            (‖d₁ y‖ * (‖m₁ y‖ + ‖d₁ y‖) ^ 2 + ‖d₂ y‖ * (‖m₂ y‖ + ‖d₂ y‖) ^ 2) ∧
          thirdContraction (D : Plane) (γ • secondMoment y) =
            (γ ^ 2 / D ^ 4) • B (actualMoment u r ψ s)) ∧
      ∀ (q L B : ℝ) (N : ℕ) (p : QuietHierarchyEulerParameterFamily.Parameters q L B N),
        Continuous (centers q L B p (u 0)) ∧
        (∃ R>0, ∀ ψ x, x∉Metric.closedBall (0 : Plane) R → initial q L B p (u 0) ψ x=0) ∧
        ∀ ψ : ℝ,
          (∀ (n : Fin (N+1)), (n : ℕ)<N → ∀ i : Fin 4,
            centers q L B p (u 0) ψ (n,i)=QuietHierarchyEulerParameterFamily.centers q L B p (n,i) ∧
            initialTag q L B p (u 0) ψ (n,i)=TranslatedDiskLp.density
              (QuietHierarchyEulerParameterFamily.radii q L (n,i))
              (QuietHierarchyEulerParameterFamily.centers q L B p (n,i))) ∧
          (∀ j : QuietHierarchyEulerParameterFamily.Indices N,
            Integrable (fun x : Plane => initialTag q L B p (u 0) ψ j x • x) volume ∧
            (∫ x : Plane, initialTag q L B p (u 0) ψ j x • x)=centers q L B p (u 0) ψ j) ∧
          (∀ n : Fin (N+1), signedImpulse (fun i => centers q L B p (u 0) ψ (n,i))=0 ∧
            (∑ i : Fin 4, (Scales.Gamma q L n*strength i) •
              ∫ x : Plane, initialTag q L B p (u 0) ψ (n,i) x • x)=0) ∧
          let zw := (CenteredChart.axesCLM (fun i => (Scales.d q L N)⁻¹ •
            centers q L B p (u 0) ψ (Fin.last N,i))).1
          Intrinsic.A zw.1 zw.2=1 ∧ ActualSaddle.V zw.1 zw.2=0 ∧
          0<ActualSaddle.U zw.1 zw.2 ∧ 0<Intrinsic.C zw.1 zw.2 ∧
          SourceSectionRadius.radius (fun i => centers q L B p (u 0) ψ (Fin.last N,i))=
            (Scales.d q L N)^2*(8*K^2)

/-- The ENTIRE171 family output and actual261 top result, only as OUTPUT. -/
def TopInitializationData (q L B rn ap Rpair Cpair Cstar K : ℝ) (N : ℕ)
    (p : Parameters q L B N) (u : ℝ → VortexState) {hq₁ : 1 < q}
    (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₁ (initial q L B p (u 0) ψ)) : Prop :=
  (∀ ψ, Theorem12EvolutionConclusions (e ψ)) ∧
  TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e ∧
  TriggeredHierarchyEulerParameterFamily.PartitionData p (u 0) e ∧
  TriggeredHierarchyEulerParameterFamily.FactoryData p (u 0) e ∧
  TriggeredHierarchyEulerParameterFamily.MomentData p (u 0) e ∧
  Continuous (fun z : ℝ×Icc (0 : ℝ) 1 =>
    TriggeredHierarchyEulerParameterFamily.normalizedCenters p (u 0) e z.1 z.2) ∧
  (∀ ψ (n : Fin (N+1)), (n : ℕ)<N → ∀ i : Fin 4,
    TriggeredHierarchyEulerParameterFamily.tag p (u 0) e ψ (n,i) 0=
      TranslatedDiskLp.density (QuietHierarchyEulerParameterFamily.radii q L (n,i))
        (QuietHierarchyEulerParameterFamily.centers q L B p (n,i))) ∧
  ∀ ψ : ℝ,
    let Ω := (e ψ).vorticity
    let μ := TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let ω := ClusterEnergy.vorticity (fun i => Scales.Gamma q L N*strength i) (fun i => μ N i 0)
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧ 0 < T/Scales.tau q L N ∧
      (∀ t∈Icc (0 : ℝ) T,
        TransportedCanonicalReference.reference T Ω t=TransportedCanonicalReference.reference 1 Ω t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      Integrable (fun x : Plane => ω x • x) volume ∧ (∫ x : Plane, ω x • x)=0 ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ)

theorem exists_constants {q rn ap δ : ℝ} (hq : 3 ≤ q) (hrn : 0 < rn) (hap : 0 < ap)
    (hapmax : ap ≤ 1/2) (hrnmax : rn ≤ ap/64) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (B Lbase : ℝ) :
    ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ (ap/2)/32 ∧
      ∃ δPair > 0, δPair ≤ 1 ∧ ∃ ηPair > 0, ηPair < 1 ∧ ηPair < Rpair ∧ ∃ Cpair ≥ 1,
      ∃ K : ℝ, 16 ≤ K ∧ ∃ a < 0, ∃ u : ℝ → VortexState, ∃ C₀ > 0,
        SelectedSourceData K a C₀ u ∧ ∃ Cstar ≥ 1, ∃ L₀ : ℝ, Lbase ≤ L₀ ∧ 0 ≤ L₀ ∧
        ∀ L : ℝ, L₀ ≤ L →
          (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧
          (∀ n : ℕ, B*Scales.ReferenceBox.width q L n < 1/16) ∧
          (∀ n : ℕ, 0 < Scales.eta q L n ∧ Scales.eta q L n < ηPair ∧
            Scales.eta q L n < rn ∧ Scales.eta q L n < 1) ∧
          (∀ n : ℕ, Scales.a q L n + max 2 ‖centralState (u 0).1 (u 0).2‖*Scales.d q L n ≤ δ*Scales.R L n/2) ∧
          136*Scales.h L^Scales.beta q < δ ∧
          Scales.OutgoingPairConcentrationCostSmall.cost q L ap (ap/2) K < δPair ∧
          ∀ n : ℕ, Cstar*((Scales.eta q L n)^2+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
          ∀ (N : ℕ) (p : Parameters q L B N),
            ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
                (initial q L B p (u 0) ψ),
              TopInitializationData q L B rn ap Rpair Cpair Cstar K N p u
                (hq₁:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e := by
  obtain ⟨Rpair,hRpair,hRrn,hRap,δPair,hδPair,hδPair1,ηPair,hηPair,hηPair1,hηRpair,Cpair,hCpair,hFactory⟩ :=
    TriggeredHierarchyTopOutgoingPrefixC1.exists_constants hrn hap hapmax hrnmax
  obtain ⟨K,hKmin,hNumerical⟩ := Scales.TriggeredOutgoingInitialParameters.exists_threshold
    hq hap (half_pos hap) hδPair hδ hηPair hrn B 16
  have hK : 16 ≤ K := (le_max_left 16 16).trans hKmin
  obtain ⟨a,ha,u,hu,hA,hV,hU,hC,hR,hDir,C₀,hC₀,hFull,hInitial⟩ :=
    TriggeredHierarchyInitialData.exists_source_family K hK
  obtain ⟨Cstar,hCstar,hGiven⟩ := hFactory K hK
  obtain ⟨L₀,hL₀,hL₀0,hLater⟩ := hNumerical K le_rfl (u 0) Cstar hCstar Lbase
  refine ⟨Rpair,hRpair,hRrn,hRap,δPair,hδPair,hδPair1,ηPair,hηPair,hηPair1,hηRpair,
    Cpair,hCpair,K,hK,a,ha,u,C₀,hC₀,⟨hu,hA,hV,hU,hC,hR,hDir,hFull,hInitial⟩,
    Cstar,hCstar,L₀,hL₀,hL₀0,?_⟩
  intro L hL
  have hNum := hLater L hL
  refine ⟨hNum,?_⟩
  intro N p
  obtain ⟨e,hE,he,hPart,hOriginalFactory,hMoment,hContinuous,hLower⟩ :=
    TriggeredHierarchyEulerParameterFamily.exists_family p (u 0) hq
  obtain ⟨hL8,hScale,hWidth,hEta,hMargin,hSmall,hCost,hGrowth⟩ := hNum
  have hComparison := hGiven hq hL8 hScale hδ hδmax hSmall hWidth
    (fun k _ => (hEta k).2.1) hCost.le (hGrowth N) ha u hu hA hV hU hC hR hDir p hMargin he
  exact ⟨e,hE,he,hPart,hOriginalFactory,hMoment,hContinuous,hLower,hComparison⟩

end EulerLean.Patch.TriggeredHierarchyTopInitializationUniformC1
