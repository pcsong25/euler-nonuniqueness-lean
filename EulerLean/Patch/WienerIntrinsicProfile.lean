import EulerLean.Patch.WienerPhysicalProfileIdentification
import EulerLean.Patch.MaterialCorrectedDynamics

/-!
# Intrinsic coefficients of the same physical material patch

Source PDF86--87. A positive-scale radial representation is genuine AE
equality with the original density, with the selected real/high/small
chart. Static density injectivity makes its physical coefficients
independent of the available radius and of the chosen representation.
Local continuous representations therefore give continuous intrinsic
coefficients and the actual first moment, without a global chart choice.

The positive forcing correction uses the SAME original density, exterior
and physical clock. A restart changes neither this coefficient array nor
its weighted norm at any prescribed global paper radius. No new energy
bound, analytic continuation, time jet or transport is asserted.
-/

noncomputable section
namespace EulerLean.Patch.WienerIntrinsicProfile
open Set Filter MeasureTheory Euler CircularMultiplier WeightedWienerSpace
open scoped Topology
local notation "E"=>Space ℤ

/-- Actual AE physical representation, including the honest chart guards. -/
def Represents (η:ℝ) (ν:Plane→ℝ) (ρ:ℝ) (b:Plane) (g:E):Prop:=
  ∃hρ:0≤ρ, ‖g‖≤1/64 ∧ WienerProjections.low g=0 ∧ WienerReality.reality g=g ∧
    ν=ᵐ[volume] TranslatedRadialDensityPath.density η b
      (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g))

/-- A selector only for physical modes; uniqueness below removes its choice. -/
def modes (η:ℝ) (ν:Plane→ℝ):ℤ→ℂ:=
  Classical.epsilon (fun f=>∃ρ b g, Represents η ν ρ b g ∧ f=coefficients (weight ρ 1) g)

theorem modes_eq {η ρ:ℝ} (hη:0<η) {ν:Plane→ℝ} {b:Plane} {g:E}
    (hRep:Represents η ν ρ b g):modes η ν=coefficients (weight ρ 1) g:=by
  have hEx:∃f:ℤ→ℂ,∃σ c h,Represents η ν σ c h ∧ f=coefficients (weight σ 1) h:=
    ⟨coefficients (weight ρ 1) g,ρ,b,g,hRep,rfl⟩
  obtain ⟨σ,c,h,hRepH,hMode⟩:=Classical.epsilon_spec hEx
  obtain ⟨hρ,hg,hgl,hgr,hEq⟩:=hRep
  obtain ⟨hσ,hh,hhl,hhr,hEqH⟩:=hRepH
  have hID:=WienerPhysicalProfileIdentification.center_and_coefficients_eq hσ hρ hη
    c b h g hh hg hhl hgl hhr hgr (hEqH.symm.trans hEq)
  exact hMode.trans hID.2

theorem firstMoment_eq {η ρ:ℝ} (hη:0<η) {ν:Plane→ℝ} {b:Plane} {g:E}
    (hRep:Represents η ν ρ b g):
    Integrable (fun x:Plane=>ν x • x) volume ∧ (∫x:Plane,ν x • x)=b:=by
  obtain ⟨hρ,hg,hgl,hgr,hEq⟩:=hRep
  have hMom:=WienerPhysicalCentroid.centroid hρ hη g hg hgl hgr b
  have hAE:(fun x:Plane=>ν x • x)=ᵐ[volume]
      (fun x:Plane=>TranslatedRadialDensityPath.density η b
        (WienerRadialChart.radius hρ (WienerAreaChart.coordinate hρ g)) x • x):=
    hEq.mono (fun x hx=>congrArg (fun a:ℝ=>a • x) hx)
  exact ⟨hMom.1.congr hAE.symm,(integral_congr_ae hAE).trans hMom.2⟩

/-- Local actual chart germs suffice; no intrinsic continuity is an input. -/
theorem continuousOn_of_local_representations {α:Type*} [TopologicalSpace α]
    {S:Set α} {η:ℝ} (hη:0<η) {μ:α→Plane→ℝ}
    (hLocal:∀t∈S,∃U:Set α,IsOpen U ∧ t∈U ∧ ∃ρ:ℝ,∃g:α→E,∃c:α→Plane,
      ContinuousOn g (S∩U) ∧ ContinuousOn c (S∩U) ∧
      ∀s∈S∩U,Represents η (μ s) ρ (c s) (g s)):
    (∀m:ℤ,ContinuousOn (fun t=>modes η (μ t) m) S) ∧
      ContinuousOn (fun t=>∫x:Plane,μ t x • x) S ∧
      ∀t∈S,Integrable (fun x:Plane=>μ t x • x) volume:=by
  refine ⟨?_,?_,?_⟩
  · intro m
    apply continuousOn_of_locally_continuousOn
    intro t ht
    obtain ⟨U,hU,htU,ρ,g,c,hg,_,hRep⟩:=hLocal t ht
    refine ⟨U,hU,htU,?_⟩
    have hC:=((coefficientCLM (weight ρ 1) m).continuous.comp_continuousOn hg)
    exact hC.congr (fun s hs=>congrFun (modes_eq hη (hRep s hs)) m)
  · apply continuousOn_of_locally_continuousOn
    intro t ht
    obtain ⟨U,hU,htU,ρ,g,c,_,hc,hRep⟩:=hLocal t ht
    exact ⟨U,hU,htU,hc.congr (fun s hs=>(firstMoment_eq hη (hRep s hs)).2)⟩
  · intro t ht
    obtain ⟨U,_,htU,ρ,g,c,_,_,hRep⟩:=hLocal t ht
    exact (firstMoment_eq hη (hRep t ⟨ht,htU⟩)).1

/-- Intrinsic positive correction at the original global physical clock. -/
def corrected (η ε:ℝ) (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ) (s:ℝ):ℤ→ℂ:=
  CircularForcingCorrection.state ε (modes η (μ (η^2*s)))
    (MaterialDiskForcingTime.forcing η V μ s)

theorem corrected_eq {η ε ρ s:ℝ} (hη:0<η) {V:ℝ→Plane→Plane}
    {μ:ℝ→Plane→ℝ} {g:ℝ→E} {b:Plane}
    (hRep:Represents η (μ (η^2*s)) ρ b (g s)):
    corrected η ε V μ s=MaterialCorrectedDynamics.state ρ η ε g V μ s:=by
  unfold corrected MaterialCorrectedDynamics.state
  rw [modes_eq hη hRep]

/-- A physical time shift is exact for the raw-centroid disk forcing. -/
theorem forcing_shift {η:ℝ} (hη:0<η) (t₀ s:ℝ) (V:ℝ→Plane→Plane) (μ:ℝ→Plane→ℝ):
    MaterialDiskForcingTime.forcing η V μ (t₀/η^2+s)=
      MaterialDiskForcingTime.forcing η (fun t=>V (t₀+t)) (fun t=>μ (t₀+t)) s:=by
  have hClock:η^2*(t₀/η^2+s)=t₀+η^2*s:=by
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')]
  simp only [MaterialDiskForcingTime.forcing,DiskExteriorForcingTime.coefficients,
    MaterialDiskForcingTime.firstMoment,hClock]

/-- Restart correction equals the OLD global correction, before any norm. -/
theorem corrected_restart_eq {η ε ρ t₀ s:ℝ} (hη:0<η) {V:ℝ→Plane→Plane}
    {μ:ℝ→Plane→ℝ} {g:ℝ→E} {b:Plane}
    (hRep:Represents η (μ (t₀+η^2*s)) ρ b (g s)):
    corrected η ε V μ (t₀/η^2+s)=MaterialCorrectedDynamics.state ρ η ε g
      (fun t=>V (t₀+t)) (fun t=>μ (t₀+t)) s:=by
  have hClock:η^2*(t₀/η^2+s)=t₀+η^2*s:=by
    rw [mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 hη.ne')]
  unfold corrected MaterialCorrectedDynamics.state
  rw [hClock,modes_eq hη hRep,forcing_shift hη]

end EulerLean.Patch.WienerIntrinsicProfile
