import EulerLean.Patch.OriginalOrdinaryArcOutgoing
import EulerLean.Patch.OriginalTopTestedEndpoint
import EulerLean.Scales.MixedTopOutgoingParameters

/-! A single section scale K for both the initially outgoing donor and
the later donors leaving the compact arc. Each path keeps its own proved
pair estimates. The support gap on a mixed later history is also paid
before the choice of any source orbit. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalDonorScaleChoice
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales
open CorrectedEnergyStatic SourceNormalizationJetsC1 MatchedTriggeredOutgoingImpulse
open TriggeredOutgoingFullAgeImpulseHelper TriggeredFixedArcEntryImpulseHelper
open QuietHierarchyEulerParameterFamily (Parameters)
open OriginalOrdinaryArcOutgoing (OrdinaryStages)
open scoped ENNReal Topology

/-- Fixed numerical ranges in the compact arc and pair estimates. -/
structure Admissible (q rn ap δ : ℝ) : Prop where
  exponent : 3 ≤ q
  radius_pos : 0 < rn
  separation_pos : 0 < ap
  separation_le : ap ≤ 1/2
  radius_le : rn ≤ ap/64
  macro_pos : 0 < δ
  macro_le : δ ≤ 1/64

variable {q rn ap δ : ℝ}

/-- A section parameter for the original top, the ordinary arc and the
reduced support gap of an older top in a mixed history. The ordinary
threshold also pays the actual isolated four-point section direction. -/
def minimum (B : ℝ) (h : Admissible q rn ap δ) : ℝ :=
  let ordinary := OriginalOrdinaryArcOutgoing.exists_threshold h.exponent h.radius_pos
    h.separation_pos h.separation_le h.radius_le h.macro_pos h.macro_le 1024
  let top := OriginalTopTestedEndpoint.exists_threshold h.exponent h.macro_pos h.macro_le
    h.radius_pos h.separation_pos h.separation_le h.radius_le B 16
  let mixed := MixedTopOutgoingParameters.exists_threshold h.exponent h.radius_pos h.separation_pos
    h.separation_le h.radius_le h.macro_pos B 16
  max (max ordinary.choose top.choose_spec.2.2.2.choose_spec.2.choose) mixed.choose

/-- The original compact-arc solver is available at this K for the
given outgoing orbit, with its own incoming reference and pair constants. -/
theorem ordinary_at (B : ℝ) (h : Admissible q rn ap δ) {K : ℝ}
    (hK : minimum B h ≤ K) :
    ∀ {a : ℝ}, a < 0 → ∀ uOut : ℝ → VortexState,
      (∀ t ∈ Ioi a, uOut t ∈ Vortex.collisionFree ∧ HasDerivAt uOut (isolatedField (uOut t)) t) →
      Intrinsic.A (uOut 0).1 (uOut 0).2 = 1 → ActualSaddle.V (uOut 0).1 (uOut 0).2 = 0 →
      0 < ActualSaddle.U (uOut 0).1 (uOut 0).2 → 0 < Intrinsic.C (uOut 0).1 (uOut 0).2 →
      Intrinsic.R (uOut 0).1 (uOut 0).2 = 8*K^2 → OutgoingAsymptotics.outDirection uOut = 1 →
      ∀ {hStar Cinit : ℝ}, 0 < hStar → hStar < 1/16 → 1 ≤ Cinit →
      ∃ ε > 0, ∃ uRef : ℝ → VortexState, FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
      ∃ Ta > 0, Intrinsic.R (uRef Ta).1 (uRef Ta).2 = 8*K^2 ∧
      ∃ Tplus > Ta, ∃ b > 0, b < Ta ∧ Ta+b < Tplus ∧ ∃ qSection : Circle,
        RotationNormalization.rotateState qSection (uOut 0) = uRef Ta ∧
        (∀ s ∈ Ioi (max a ((-ε)-Ta)), uRef (Ta+s) = RotationNormalization.rotateState qSection (uOut s)) ∧
      ∃ δarc > 0, ∃ cstar > 0, ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1, ∃ Ctime > 0, ∃ Cstate > 0,
      ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ ap/64 ∧ ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1,
      ∀ target > 0, ∃ threshold > 0, ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, 0 ≤ L₀ ∧
        ∀ L ≥ L₀, Scales.ScaleMarginsAt q L ∧
        (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
          (∀ n : ℕ, 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n)) ∧
        ∀ (N : ℕ) {B : ℝ} {hq₀ : 1 < q} (p : Parameters q L B N)
          (e : ∀ ψ : ℝ, LagrangianEulerEvolution q hq₀
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ)),
          TriggeredHierarchyEulerParameterFamily.TagData p (uOut 0) e → ∀ ψ : ℝ,
            OrdinaryStages q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              rn ap Rpair Cpair Cgrowth threshold target uRef uOut qSection N (e ψ).vorticity
              (TriggeredHierarchyFiniteTagDataC1.tag p (uOut 0) e ψ) := by
  let ordinary := OriginalOrdinaryArcOutgoing.exists_threshold h.exponent h.radius_pos
    h.separation_pos h.separation_le h.radius_le h.macro_pos h.macro_le 1024
  intro a ha
  exact ordinary.choose_spec.2 K ((le_max_left _ _).trans ((le_max_left _ _).trans hK)) ha

/-- The finest cluster has its own uniform pair constants at the same
K, before the given source, all later scales and all original families. -/
theorem top_at (B : ℝ) (h : Admissible q rn ap δ) {K : ℝ}
    (hK : minimum B h ≤ K) :
    ∃Rpair>0,Rpair<3*rn/4 ∧ Rpair≤ap/64 ∧ ∃Cpair≥1,
    ∃Cstar≥1,∀a<0,∀(u:ℝ→VortexState)(C₀:ℝ),
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ u→
      ∀Lbase:ℝ,∃L₀≥Lbase,∀L≥L₀,Real.log 8≤L ∧
      ∀{N:ℕ}{hq0:1<q}(p:Parameters q L B N)
        {e:∀ψ:ℝ,LagrangianEulerEvolution q hq0 (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)},
      TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e→∀ψ T:ℝ,0<T→T≤1→
      let Ω:=(e ψ).vorticity
      let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
      let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
      let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
      let Z:=TransportedCanonicalReference.reference 1 Ω
      let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (ClusterCorrectedTransport.centers (μ k))
      let macroRadius:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (fun _ t=>Z t+(Scales.R L k:Plane))
      let axes:=fun k t=>CenteredChart.axesCLM (fun j=>center (CanonicalSpatialRescaling.density (Scales.d q L k) 1 (μ k j t)))
      (∀t∈Icc (0:ℝ) T,∀k≤N,macroRadius k t≤δ*Scales.R L k)→
      (∀t∈Icc (0:ℝ) T,∀k<N,axes k t∈SourceQuietChartClosure.sourceBox ∧ core k t≤Scales.d q L k*(rn/2))→
      (∀t∈Icc (0:ℝ) T,
        TransportedCanonicalReference.reference T Ω t=Z t ∧
        CanonicalClusterExteriorReferenceC1.reference T Ω (Scales.Gamma q L N) (μ N) 0 t=
          CanonicalClusterExteriorReferenceC1.reference 1 Ω (Scales.Gamma q L N) (μ N) 0 t) ∧
      (let ω:=ClusterEnergy.vorticity (fun i=>Scales.Gamma q L N*strength i) (fun i=>μ N i 0);
        Integrable (fun x:Plane=>ω x •x) volume ∧ (∫x:Plane,ω x •x)=0) ∧
      TriggeredHierarchyTopOutgoingPrefixC1.ComparisonData q L rn ap Rpair Cpair Cstar K T N μ Ω u (Circle.exp ψ) ∧
      TriggeredHierarchyTopImprovementOnPrefixC1.StrictData q L δ ap Rpair Cstar K T N μ μ0 Ω ∧
      (∀t∈Icc (0:ℝ) T,∀i j:Fin 4,i≠j→(ap/2)*Scales.d q L N<‖center (μ N i t)-center (μ N j t)‖) ∧
      ∀ k:ℕ,N=k+1→∀ Cgeometry:ℝ,
        0<T/Scales.tau q L N ∧
        Cstar*((Scales.eta q L N)^2+HierarchyRemoteClockCapsC1.clockCap q L N*(T/Scales.tau q L N))≤1/8 ∧
        OutgoingStageData q L T 0 (T/Scales.tau q L N) rn ap Rpair Cpair Cstar K ((Scales.eta q L N)^2) N N Ω μ u (Circle.exp ψ) ∧
        FullAgeImpulseData T q L δ 0 Cgeometry K 0 0 (T/Scales.tau q L N) N k Ω μ := by
  let top := OriginalTopTestedEndpoint.exists_threshold h.exponent h.macro_pos h.macro_le
    h.radius_pos h.separation_pos h.separation_le h.radius_le B 16
  let pair := top.choose_spec.2.2.2
  let sectionChoice := pair.choose_spec.2
  exact ⟨top.choose,top.choose_spec.1,top.choose_spec.2.1,top.choose_spec.2.2.1,
    pair.choose,pair.choose_spec.1,sectionChoice.choose_spec.2 K ((le_max_right _ _).trans ((le_max_left _ _).trans hK))⟩

/-- The very same selected K pays the top pair factory at support gap
ap/4. The choice is made before the orbit, the scale and the cutoffs. -/
theorem mixed_threshold_le (B : ℝ) (h : Admissible q rn ap δ) {K : ℝ} (hK : minimum B h≤K) :
    (MixedTopOutgoingParameters.exists_threshold h.exponent h.radius_pos h.separation_pos
      h.separation_le h.radius_le h.macro_pos B 16).choose≤K :=
  (le_max_right _ _).trans hK

/-- The same section admits the true outgoing direction of nearby measured
configurations, defined by the auxiliary isolated four-point evolution. -/
theorem scattering_threshold_le (B : ℝ) (h : Admissible q rn ap δ) {K : ℝ} (hK : minimum B h≤K) :
    1024≤K := by
  let ordinary := OriginalOrdinaryArcOutgoing.exists_threshold h.exponent h.radius_pos
    h.separation_pos h.separation_le h.radius_le h.macro_pos h.macro_le 1024
  exact (le_max_right 16 1024).trans (ordinary.choose_spec.1.trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans hK)))

end EulerLean.Patch.OriginalDonorScaleChoice
