import EulerLean.Patch.TranslatedDiskLp
import EulerLean.Patch.SourceEssentialSupport
import EulerLean.Euler.RegularFlowStrongTransport

/-!
# Literal source disks give the actual transport certificates

Source PDF26--27, Lemma3.4. The original RLF has its genuine time-zero
identity. Exact transport therefore identifies the stored initial datum
with the actual density at zero. The literal normalized translated OPEN
disk gives all Lp memberships, positivity and unit mass, without any
initial norm or mass hypothesis. Actual MP then supplies current
measurability and positivity before the genuine essential-support
assumption is converted to an AE closed carrier. No pointwise support,
null padding, current norm or joint-measurability oracle is used.
-/

noncomputable section
namespace EulerLean.Patch.WienerSourceInitialData
open Set Filter MeasureTheory Euler
open scoped Topology ENNReal

theorem initial_ae_eq {T:ℝ} (hT:0≤T) {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T μ μ₀ X):
    μ 0=ᵐ[volume] μ₀:=by
  filter_upwards [hflow.trajectories,htransport 0 ⟨le_rfl,hT⟩] with x hx ht
  simpa only [hx.2.1] using ht

theorem initial_properties {T η:ℝ} (hT:0≤T) (hη:0<η) {u X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T μ μ₀ X)
    {b:Plane} (hDisk:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b)):
    (∀p:ℝ≥0∞,MemLp μ₀ p volume) ∧ (∀ᵐx∂(volume:Measure Plane),0≤μ₀ x) ∧
      (∫x:Plane,μ₀ x)=1:=by
  have hAE:μ₀=ᵐ[volume] fun x=>DiskDensity.density η (x-b):=
    (initial_ae_eq hT hflow htransport).symm.trans hDisk
  have hLp:∀p:ℝ≥0∞,MemLp μ₀ p volume:=by
    intro p
    apply (memLp_congr_ae hAE).mpr
    have hd:=TranslatedDiskLp.memLp η b p
    change MemLp (fun x=>DiskDensity.density η (x+ -b)) p volume at hd
    simpa only [sub_eq_add_neg] using hd
  refine ⟨hLp,?_,?_⟩
  · filter_upwards [hAE] with x hx
    rw [hx]
    exact DiskDensity.density_nonneg η (x-b)
  · have hI:Integrable (fun x:Plane=>DiskDensity.density η (x-b)) volume:=
      memLp_one_iff_integrable.mp ((memLp_congr_ae hAE).mp (hLp 1))
    have hMass:(∫x:Plane,DiskDensity.density η (x-b))=1:=by
      rw [integral_sub_right_eq_self]
      exact DiskDensity.integral_density hη
    exact (integral_congr_ae hAE).trans hMass

theorem carrier_of_essential_support {T η r:ℝ} (hT:0≤T) (hη:0<η)
    {u X Y:ℝ→Plane→Plane} (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htransport:Flow.ExactTransportOn T μ μ₀ X)
    {b₀:Plane} (hDisk:μ 0=ᵐ[volume] fun x=>DiskDensity.density η (x-b₀))
    {b:ℝ→Plane} (hSupport:∀t∈Icc (0:ℝ) T,
      SourceEssentialSupport.essentialSupport (μ t)⊆Metric.ball (b t) r):
    ∀t∈Icc (0:ℝ) T,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b t) r→μ t x=0:=by
  have hInitial:=initial_properties hT hη hflow htransport hDisk
  intro t ht
  have hCurrent1:MemLp (μ t) 1 volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow htransport (hInitial.1 1) t ht).1
  have hinv:=hflow.inverse_at t ht
  have hback:μ t=ᵐ[volume] fun x=>μ₀ (Y t x):=
    (hinv.transport_iff (μ t) μ₀).mp (htransport t ht)
  have hpos:∀ᵐx∂(volume:Measure Plane),0≤μ t x:=by
    filter_upwards [hback,hinv.inverse_measurePreserving.quasiMeasurePreserving.ae hInitial.2.1] with x hx hp
    rwa [hx]
  filter_upwards [SourceEssentialSupport.ae_zero_outside hCurrent1.aestronglyMeasurable hpos] with x hx
  intro hout
  apply hx
  exact fun hin=>hout (Metric.ball_subset_closedBall (hSupport t ht hin))

end EulerLean.Patch.WienerSourceInitialData
