import EulerLean.Patch.HierarchySourceMidpointDynamicsC1
import EulerLean.Patch.InitialClusterEnergy
import EulerLean.Vortex.CenteredGeometry

/-!
# Actual initial midpoint from the literal transported source disks

Source PDF pp.21,33, initial chi_n(0)=0 used in (4.6). The ORIGINAL RLF
and exact tag transports first identify the actual time-zero densities
with the given initial disks. Genuine translated-disk weighted first
integrability precedes the actual initial centroid identities.

Arbitrary common translation and physical dilation preserve the original
four-point offset: chi(0)=d*xi. Specializing the SAME literal source
configuration at xi=0 and the ORIGINAL a_n,d_n yields actual chi_n(0)=0.
The phase and shape parameters are untouched. No zero midpoint/impulse,
centroid identity, new datum, flow, time jet, support evolution or geometry
certificate is assumed. This valid initial identity includes T=0 and
arbitrary original transport velocity; canonical Euler is a later caller.
-/

noncomputable section
namespace EulerLean.Patch.HierarchySourceInitialMidpoint
open Set Filter MeasureTheory Euler ClusterCorrectedTransport
open scoped ENNReal

/-- Original time-zero transport identifies the actual tag with its initial
disk; both weighted rows precede the actual initial center identity. -/
theorem initial_centers {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X) (b : Fin 4 → Plane)
    (hDisk : ∀ i, μ₀ i =ᵐ[volume] InitialClusterEnergy.translatedDensity η (b i)) :
    ∀ i, μ i 0 =ᵐ[volume] InitialClusterEnergy.translatedDensity η (b i) ∧
      Integrable (fun x : Plane => μ₀ i x • x) volume ∧
      Integrable (fun x : Plane => μ i 0 x • x) volume ∧ centers μ i 0=b i := by
  intro i
  have hCurrent : μ i 0 =ᵐ[volume] μ₀ i := by
    filter_upwards [hflow.trajectories, htr i 0 ⟨le_rfl,hT⟩] with x hx hh
    rwa [hx.2.1] at hh
  have hRows : (fun x : Plane => μ₀ i x • x) =ᵐ[volume]
      fun x => InitialClusterEnergy.translatedDensity η (b i) x • x :=
    (hDisk i).mono fun x hx => congrArg (fun a : ℝ => a • x) hx
  have hI : Integrable (fun x : Plane => μ₀ i x • x) volume :=
    (InitialClusterEnergy.integrable_weighted_translated η (b i) continuous_id).congr hRows.symm
  have hRowsCurrent : (fun x : Plane => μ i 0 x • x) =ᵐ[volume] fun x => μ₀ i x • x :=
    hCurrent.mono fun x hx => congrArg (fun a : ℝ => a • x) hx
  refine ⟨hCurrent.trans (hDisk i), hI, hI.congr hRowsCurrent.symm, ?_⟩
  exact (IntervalCentroidTransport.centroid_initial hT hflow (htr i)).trans
    ((integral_congr_ae hRows).trans (InitialClusterEnergy.center_translatedDensity hη (b i)))

/-- Arbitrary translation, physical scale and reconstructed axes retain the
actual initial offset: chi(0)=d*xi, rather than a presumed zero impulse. -/
theorem initial_offset {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (C ξ z w : Plane) (d : ℝ)
    (hDisk : ∀ i, μ₀ i =ᵐ[volume] InitialClusterEnergy.translatedDensity η
      (C+d • Vortex.CenteredGeometry.points ξ z w i)) :
    (∀ i, μ i 0 =ᵐ[volume] InitialClusterEnergy.translatedDensity η
        (C+d • Vortex.CenteredGeometry.points ξ z w i) ∧
      Integrable (fun x : Plane => μ₀ i x • x) volume ∧
      Integrable (fun x : Plane => μ i 0 x • x) volume ∧
      centers μ i 0=C+d • Vortex.CenteredGeometry.points ξ z w i) ∧
      HierarchySourceMidpointDynamicsC1.midpoint μ 0=d • ξ := by
  have hData := initial_centers hT hη hflow htr (fun i => C+d • Vortex.CenteredGeometry.points ξ z w i) hDisk
  refine ⟨hData, ?_⟩
  rw [HierarchySourceMidpointDynamicsC1.midpoint_eq_offset]
  simp_rw [(hData _).2.2.2]
  have hlin (p : Fin 4 → Plane) :
      Vortex.midpointOffset (C+d • p 0) (C+d • p 1) (C+d • p 2) (C+d • p 3)=
        d • Vortex.midpointOffset (p 0) (p 1) (p 2) (p 3) := by
    simp only [Vortex.midpointOffset, Complex.real_smul]
    ring
  rw [hlin, Vortex.CenteredGeometry.points_midpointOffset]

/-- Literal source a_n-disks at the SAME arbitrary-phase zero-offset
configuration have actual chi_n(0)=0 under the original flow. -/
theorem source_zero {T : ℝ} (hT : 0 ≤ T) (q L : ℝ) (n : ℕ)
    {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : Fin 4 → ℝ → Plane → ℝ} {μ₀ : Fin 4 → Plane → ℝ}
    (htr : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (C : Plane) (A U V θ : ℝ)
    (hDisk : ∀ i, μ₀ i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • Vortex.CenteredGeometry.configuration A U V θ 0 i)) :
    (∀ i, μ i 0 =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
        (C+Scales.d q L n • Vortex.CenteredGeometry.configuration A U V θ 0 i) ∧
      Integrable (fun x : Plane => μ₀ i x • x) volume ∧
      Integrable (fun x : Plane => μ i 0 x • x) volume ∧
      centers μ i 0=C+Scales.d q L n • Vortex.CenteredGeometry.configuration A U V θ 0 i) ∧
      HierarchySourceMidpointDynamicsC1.midpoint μ 0=0 := by
  simpa only [Vortex.CenteredGeometry.configuration, smul_zero] using
    initial_offset hT (Scales.a_pos q L n) hflow htr C 0
      (Vortex.Reconstruction.fromSaddle A U V θ).1 (Vortex.Reconstruction.fromSaddle A U V θ).2
      (Scales.d q L n) hDisk

end EulerLean.Patch.HierarchySourceInitialMidpoint
