import EulerLean.Scales.ReceiverCutoffPrice
import EulerLean.Patch.ReceiverLineProjectionPrice

/-! The moving-line, chart and phase contributions to (5.23) on a
scheduled receiver interval, with one positive power of its distance. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReceiverProjectionLedger
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open SignedMoment RemoteGradient KernelGradient KernelGradientCancellation ReceiverCoefficient
open CorrectedEnergyStatic SelectedCurrentAdjacentLineHelper MaterialLineQuadrupole
open PhysicalUpperExpandingProjectionC1 CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails
open MovingReceiverProjection
open scoped ENNReal Topology
open private weighted_triangle from EulerLean.Patch.MovingReceiverProjection

theorem on_schedule {lam q ap C₀ Csched M c Ccmp Rquiet K a₀ : ℝ}
    (hlam : 0 < lam) (hq : 3 ≤ q) (hap : 0 < ap) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Csched)
    (hM : 0 ≤ M) (hc : 0 < c) (hMc : M*c ≤ 1/4) (hC : 0 ≤ Ccmp) (hR : 0 ≤ Rquiet)
    (u : ℝ → VortexState) (ha₀ : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∃d>(0:ℝ),d≤1 ∧ ∃J≥(0:ℝ),∀ᶠ L : ℝ in atTop, ∀ {k N : ℕ} {te S T δ : ℝ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ},
      let τ := tau q L k
      let r := timeRatio q L k
      let b := c*Real.log (D q L k)
      0 ≤ te → 0 ≤ S → δ ≤ 1/64 →
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      CurrentAdjacentData q L δ ap T te S k N Ω μ →
      ∀ θ : ℝ, ∀ φQ : ℝ → ℝ, ∀ p pQ : ℝ → FullChartSmooth.Parameters, ContinuousOn p (Icc (0:ℝ) S) →
      (∀ s ∈ Icc (0:ℝ) S, (p s).1 ∈ smallSaddleBox ∧ ‖(p s).2.2‖ ≤ 1/16) →
      (∀ s ∈ Icc (0:ℝ) S, ‖p s-ReferenceChartUpperGradientProjection.reference (φQ te) s‖ ≤
        ‖p s-pQ s‖+Rquiet*ReferenceBox.width q L k*(1+te/τ+s)^2) →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) → (∀ s ∈ Icc (0:ℝ) S, a s ≤ M) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
      (∀ s ∈ Icc (0:ℝ) (min b S), weight a s*‖p s-pQ s‖ ≤ Ccmp*(epsilon q L k+(eta q L k)^2)) →
      ContinuousOn (signal q L te k μ u θ p) (Icc (0:ℝ) S) ∧
      Weighted a (fun s => |signal q L te k μ u θ p s-actualForcing u r (MaterialReceiverSectionPhase.relative μ k te θ φQ) s|) S (J*((D q L k)^(-d)+r+τ*h L^beta q+positionRatio q L k)) := by
  obtain ⟨C,hC₀',W,hW,hAff⟩:=ReceiverAffineChartReplacement.on_hierarchy hlam
  obtain ⟨P,hP,hline⟩:=ReceiverLineProjectionPrice.line hlam hap hC₀
  obtain ⟨Wφ,hWφ,hphase⟩:=MaterialReceiverSectionPhase.weighted_difference hlam
  obtain ⟨d,hd,hd1,hCutoff⟩:=ReceiverCutoffPrice.both hq hc hlam
  let K:=2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let Z:=48*(Real.sqrt 2+1)*(3*K)
  let G:=C*(6*C₀+12)
  let A:=Ccmp+4*Rquiet
  let early:=4*(W*(G*A))
  let late:=W*(2*G)
  let J:=2*P+early+late+Wφ*(2*C₀+Z)
  have hA:0≤A:=by dsimp only [A];positivity
  have hG:0≤G:=by dsimp only [G];positivity
  have hZ:0≤Z:=by dsimp only [Z,K];positivity
  have hEarly0:0≤early:=by dsimp only [early];positivity
  have hLate:0≤late:=by dsimp only [late];positivity
  have hJ:0≤J:=by dsimp only [J];positivity
  refine ⟨d,hd,hd1,J,hJ,?_⟩
  filter_upwards [hCutoff,hAff u hq ha₀ hC₀ hSource hc hMc hA zero_lt_one 2,
    SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one,
    EarlyReceiverClock.eventually_log_distance hq 0] with L hCut hChart hClock hLog
  intro k N te S T δ Ω μ
  dsimp only
  intro hte hS hδ hSchedule hLine θ φQ p pQ hp hBox hTrack a ha hUp hLow hDiff
  let r := timeRatio q L k
  let angle := MaterialReceiverSectionPhase.relative μ k te θ φQ
  have hAge : te/tau q L k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hte (tau_pos q L k).le,
    (hClock.2.2 k (k+1) N (Nat.lt_succ_self k) te hte hSchedule).le⟩
  have hEarly := early_distance (L_pos_of_log_eight_le hClock.1) hS (mul_nonneg hc.le (hLog k)) hM hAge hC hR p pQ a ha hUp hTrack hDiff
  obtain ⟨hCsg,hC1⟩ := hline hq hClock.1 ha₀ hSource hte hS hδ hLine θ p hp hBox a ha hLow
  obtain ⟨hC2,hSmall⟩ := hChart k S hS θ (φQ te) p hp hBox hEarly a ha hLow
  have hC3 := hphase ha₀ hC₀ hSource hte hS hδ hLine θ φQ a ha hLow
  have hF (φ : ℝ) : ContinuousOn (actualForcing u r φ) (Icc (0:ℝ) S) :=
    (continuousOn_actualForcing ha₀ (timeRatio_pos q L k) (fun t ht => (hSource.1 t ht).2) φ).mono (fun _ hs => hs.1)
  have h12 := weighted_triangle hS ha hCsg (hF (θ+φQ te+Real.pi/4)) hC1 hC2
  have h123 := weighted_triangle hS ha hCsg (hF angle) h12 hC3
  let X:=Real.log (D q L k)
  let dist:=(D q L k)^(-d)
  let age:=te/tau q L k
  let space:=tau q L k*h L^beta q+positionRatio q L k
  let sum:=dist+r+tau q L k*h L^beta q+positionRatio q L k
  have hd0:0≤dist:=Real.rpow_nonneg (D_pos (L_pos_of_log_eight_le hClock.1) q k).le _
  have hsp:0≤space:=add_nonneg (mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)) (positionRatio_pos q L k).le
  have hr0:0≤r:=(timeRatio_pos q L k).le
  have hsum:sum=dist+r+space:=by dsimp only [sum,space];ring
  have hdle:dist≤sum:=by rw [hsum];linarith only [hr0,hsp]
  have hrle:r≤sum:=by rw [hsum];linarith only [hd0,hsp]
  have hsle:space≤sum:=by rw [hsum];linarith only [hr0,hd0]
  have hsmall (e:ℝ) (he:0≤e): e*age*space≤e*sum:=by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hsp hAge.2).trans hsle) he
  have h1:P*(1+age)*space≤2*P*sum:=by
    rw [mul_assoc]
    have h:=mul_le_mul (show 1+age≤2 by linarith only [hAge.2]) hsle hsp (by norm_num)
    exact (mul_le_mul_of_nonneg_left h hP).trans_eq (by ring)
  have h2:early*(1+c*X)^2*Real.exp (-X/4)≤early*sum:=by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hCut k).1.trans hdle) hEarly0
  have h3:late*Real.exp (-(lam/2*c)*X)*(1+c*X)≤late*sum:=by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hCut k).2.trans hdle) hLate
  have h4:Wφ*(2*C₀*r+48*(Real.sqrt 2+1)*(3*K*age*space))≤Wφ*(2*C₀+Z)*sum:=by
    rw [mul_assoc Wφ (2*C₀+Z) sum]
    apply mul_le_mul_of_nonneg_left _ hWφ.le
    calc
      _=2*C₀*r+Z*age*space:=by dsimp only [Z];ring
      _≤2*C₀*sum+Z*sum:=add_le_add (mul_le_mul_of_nonneg_left hrle (by positivity)) (hsmall Z hZ)
      _=_:=by ring
  refine ⟨hCsg,h123.1,h123.2.1,h123.2.2.1,h123.2.2.2.trans ?_⟩
  change P*(1+age)*space+(early*(1+c*X)^2*Real.exp (-X/4)+late*Real.exp (-(lam/2*c)*X)*(1+c*X))+
    Wφ*(2*C₀*r+48*(Real.sqrt 2+1)*(3*K*age*space))≤J*sum
  dsimp only [J]
  linarith only [h1,h2,h3,h4]

end EulerLean.Patch.ReceiverProjectionLedger
