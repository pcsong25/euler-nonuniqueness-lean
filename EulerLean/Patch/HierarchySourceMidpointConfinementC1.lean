import EulerLean.Patch.HierarchySourceMidpointDynamicsC1
import EulerLean.Patch.HierarchySourceMidpointTaylor
import EulerLean.Euler.ActiveTransportTransfer
import EulerLean.Foundation.LogDistanceAC
import EulerLean.Foundation.SublinearMomentGronwall

/-!
# Actual hierarchy midpoint integrating-factor bound

Source PDF p.33,(4.6). The SAME original canonical-total/tag RLF and initial
probability partition derive current norms, positivity and mass. Genuine
internal signed-impulse cancellation gives the actual physical midpoint jet;
the whole-convex-region remote Taylor estimate then bounds that actual rate.
The norm is genuinely AC; its a.e. scalar derivative is bounded even at zero.
True integrable constant coefficients precede the integrating-factor estimate.

Inputs D,K are honest provisional physical centroid-radius and TOTAL physical
variance bounds on this same stopped interval. No desired midpoint jet/rate,
confinement or integral inequality is an input. The actual initial midpoint
is retained explicitly; its vanishing for initial source disks, the concrete
scale substitution, and improvement of bootstrap concentration are separate.
No endpoint vector jet, phase choice, normalized/physical moment conflation,
or complete stopped-history construction is asserted.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceMidpointConfinementC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField HierarchySourceMidpointDynamicsC1
open scoped ENNReal Topology

/-- Actual physical midpoint confinement from honest stopped geometry and
variance control, with initial value and all closed query times retained. -/
theorem bound {T q L δ D K : ℝ} (hT : 0 < T) (hq : 3 ≤ q) (hL : Real.log 8 ≤ L)
    (hScale : Real.log 2 ≤ 3*Scales.alpha q*L) (hδ : 0 < δ) (hδmax : δ ≤ 1/64)
    (hK : 0 ≤ K) {n N : ℕ} (hnN : n ≤ N)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ j, HasCompactSupport (μ₀ n j))
    (hμ : ∀ j, AEStronglyMeasurable (Function.uncurry (μ n j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ D)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ K) :
    let M1 := 64*Scales.h L^Scales.beta q
    let M2 := 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
    let F := 2*M2*D^2+(M2/2)*K
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖midpoint (μ n) t‖ ≤ (‖midpoint (μ n) 0‖+F*t)*Real.exp (M1*t) := by
  dsimp only
  let M1 := 64*Scales.h L^Scales.beta q
  let M2 := 256*(Scales.h L^Scales.beta q*Scales.R L n^(Scales.nu q-3))
  let F := 2*M2*D^2+(M2/2)*K
  let V := fun t => HierarchyExteriorFiniteGradient.field q L N n strength (fun k j => μ k j t)
  have hData := source_data hT hnN hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hc hμ
  have hN := LogDistanceAC.absolutelyContinuous_norm hData.1
  have hM1 : 0 ≤ M1 := mul_nonneg (by norm_num) (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hM2 : 0 ≤ M2 := mul_nonneg (by norm_num)
    (mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le)
  have hF : 0 ≤ F := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM2) (sq_nonneg D))
    (mul_nonneg (div_nonneg hM2 (by norm_num)) hK)
  have hRate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      ‖remoteRate (μ n) V t‖ ≤ M1*‖midpoint (μ n) t‖+F := by
    have hp (k : ℕ) (hk : k ≤ N) (j : Fin 4) :=
      ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
        (htr k hk j t ht) (memLp_one_iff_integrable.mp (h1 k hk j)) (hpos k hk j)
    have hCT (j : Fin 4) :=
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) t ht).1
    have hh := (HierarchySourceMidpointTaylor.bound hq hL hScale hδ hδmax hnN
      (fun k j => μ k j t) (Z t) (fun k hk j => (hp k hk j).1) hCT
      (fun k hk j => (hp k hk j).2.1)
      (fun k hk j => (hp k hk j).2.2.trans (hmass k hk j))
      (hcarrier t ht) (hCenters t ht)).2.2.2 D (hRadius t ht)
    have hstep := mul_le_mul_of_nonneg_left (hVariance t ht) (div_nonneg hM2 (by norm_num : (0:ℝ)≤2))
    change ‖remoteRate (μ n) V t‖ ≤ M1*‖midpointOffset (centers (μ n) 0 t) (centers (μ n) 1 t)
      (centers (μ n) 2 t) (centers (μ n) 3 t)‖+2*M2*D^2+(M2/2)*(∑ j,variance (μ n j t)) at hh
    rw [←midpoint_eq_offset (μ n) t] at hh
    change ‖remoteRate (μ n) V t‖ ≤ M1*‖midpoint (μ n) t‖+2*M2*D^2+(M2/2)*(∑ j,variance (μ n j t)) at hh
    dsimp only [F]
    linarith only [hh,hstep]
  have hNd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      HasDerivAt (fun s => ‖midpoint (μ n) s‖) (deriv (fun s => ‖midpoint (μ n) s‖) t) t := by
    filter_upwards [hN.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (ht (by simpa only [uIcc_of_le hT.le] using Ioo_subset_Icc_self htm)).hasDerivAt
  have hNb : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 T)),
      deriv (fun s => ‖midpoint (μ n) s‖) t ≤ F+M1*‖midpoint (μ n) t‖ := by
    filter_upwards [hNd,ae_restrict_mem measurableSet_Ioo] with t ht htm
    exact (LogDistanceAC.norm_derivative_le (hData.2.2.2.2.2 t htm) ht).trans
      ((hRate t (Ioo_subset_Icc_self htm)).trans_eq (add_comm _ _))
  have hFI : Integrable (fun _ : ℝ => F) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp intervalIntegrable_const
  have hMI : Integrable (fun _ : ℝ => M1) ((volume : Measure ℝ).restrict (Icc 0 T)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp intervalIntegrable_const
  have hG := SublinearMomentGronwall.linear_bound hT.le hN hNd hFI hMI
    (Eventually.of_forall (fun _ => hF)) (Eventually.of_forall (fun _ => hM1)) hNb
  intro t ht
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm t F,mul_comm t M1] using hG t ht

end EulerLean.Patch.HierarchySourceMidpointConfinementC1
