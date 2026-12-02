import EulerLean.Patch.InteriorParameterScalarTransport
import EulerLean.Patch.IntervalParameterTransport

/-!
# Interior-only scalar regularity on the ORIGINAL positive physical interval

The scalar P and its finite-dimensional parameter space remain unchanged.
Normalization composes the ORIGINAL AC parameter with T*s, so any actual
physical-time coordinate already inside that parameter remains T*s.
The density and entire actual transporting velocity receive the genuine
time change; BOTH parameter and spatial directions carry the full T.

The original closed compact support/C0 tube is reused. Each normalized
compact interior interval first maps to an actual compact interior
interval [T*a,T*b]; only then is its actual K inside the C1 domain chosen.
True original material-rate L1 gives normalized L1 before the unit
interior theorem is applied. Its full-T primitive then gives original
closed AC, interior AE jets and EVERY closed-time FTC. No scalar/time
endpoint jet, moment AC, PDE, Pe/point-circulation rescaling or a new
parameterPath is assumed. Source PDF pp.78--79; quantitative budgets
and actual support geometry remain separate honest inputs.
-/

noncomputable section
namespace EulerLean.Patch.IntervalInteriorParameterTransport
open Set Filter MeasureTheory Euler TransportMoment ParameterScalarTransport
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem moment_transport {T : ℝ} (hT : 0<T)
    {P : E×Plane → ℝ} {S : Set (E×Plane)} (hS : IsOpen S) (hP : ContDiffOn ℝ 1 P S)
    {α : ℝ → E} (hα : AbsolutelyContinuousOnInterval α 0 T)
    {u X Y : ℝ → Plane → Plane} (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    {μ : ℝ → Plane → ℝ} {μ₀ : Plane → ℝ} (htr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ₀ : Integrable μ₀ volume) (hc : HasCompactSupport μ₀)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hu : AEStronglyMeasurable (Function.uncurry u)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    {U : ℝ} (hU : 0≤U) (hspeed : ∀t∈Icc (0:ℝ) T,∀x,‖u t x‖≤U)
    {K₀ : Set (E×Plane)} (hK₀ : IsCompact K₀) (hP₀ : ContinuousOn P K₀)
    (hTube : ∀t∈Icc (0:ℝ) T,∀ᵐx∂(volume:Measure Plane),μ t x≠0→(α t,x)∈K₀)
    (hLocalTube : ∀a∈Ioo (0:ℝ) T,∀b∈Ioo (0:ℝ) T,a≤b→
      ∃K:Set (E×Plane),IsCompact K ∧ K⊆S ∧
        ∀t∈Icc a b,∀ᵐx∂(volume:Measure Plane),μ t x≠0→(α t,x)∈K)
    (hRate : Integrable (rate P α μ u) ((volume:Measure ℝ).restrict (Icc 0 T))) :
    Integrable (fun x:Plane=>μ₀ x*P (α 0,x)) volume ∧
      AbsolutelyContinuousOnInterval (moment P α μ) 0 T ∧
      (∀ᵐt∂((volume:Measure ℝ).restrict (Ioo 0 T)),
        HasDerivAt (moment P α μ) (rate P α μ u t) t) ∧
      ∀t∈Icc (0:ℝ) T,Integrable (fun x:Plane=>μ t x*P (α t,x)) volume ∧
        moment P α μ t=(∫x:Plane,μ₀ x*P (α 0,x))+∫s in 0..t,rate P α μ u s := by
  let αn : ℝ → E := fun s => α (T*s)
  let μn := Flow.normalizedDensity T μ
  let un := Flow.normalizedVelocity T u
  have hμn : AEStronglyMeasurable (Function.uncurry μn) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hμ
  have hun : AEStronglyMeasurable (Function.uncurry un) WeakEquation.spacetimeVolume := by
    rw [spacetimeVolume_eq_timeMeasure_prod]
    exact (TimeScalingMeasure.aestronglyMeasurable_normalize (volume : Measure Plane) hT hu).const_smul T
  have hspeedn (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (x : Plane) : ‖un s x‖≤T*U := by
    calc
      _ = T*‖u (T*s) x‖ := by
        simp only [un,Flow.normalizedVelocity,norm_smul,Real.norm_of_nonneg hT.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hspeed _ (Flow.normalizedTime hT ⟨s,hs⟩).property x) hT.le
  have hscale : ∀s,rate P αn μn un s=T*rate P α μ u (T*s) :=
    IntervalParameterTransport.rate_normalized T P α μ u
  have hRateN : Integrable (rate P αn μn un) ((volume:Measure ℝ).restrict (Icc 0 1)) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hRate
    have hcomp : IntervalIntegrable (fun s => rate P α μ u (T*s)) volume 0 1 := by
      simpa only [zero_div,div_self hT.ne'] using hi.comp_mul_left (c:=T)
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hcomp.const_mul T)).congr
      (Eventually.of_forall (fun s => (hscale s).symm))
  have hLocalN (a : ℝ) (ha : a∈Ioo (0:ℝ) 1) (b : ℝ) (hb : b∈Ioo (0:ℝ) 1) (hab : a≤b) :
      ∃K:Set (E×Plane),IsCompact K ∧ K⊆S ∧
        ∀s∈Icc a b,∀ᵐx∂(volume:Measure Plane),μn s x≠0→(αn s,x)∈K := by
    have hTa : T*a∈Ioo (0:ℝ) T :=
      ⟨mul_pos hT ha.1,by simpa only [mul_one] using mul_lt_mul_of_pos_left ha.2 hT⟩
    have hTb : T*b∈Ioo (0:ℝ) T :=
      ⟨mul_pos hT hb.1,by simpa only [mul_one] using mul_lt_mul_of_pos_left hb.2 hT⟩
    obtain ⟨K,hK,hKS,hKT⟩ := hLocalTube (T*a) hTa (T*b) hTb (mul_le_mul_of_nonneg_left hab hT.le)
    exact ⟨K,hK,hKS,fun s hs => hKT (T*s)
      ⟨mul_le_mul_of_nonneg_left hs.1 hT.le,mul_le_mul_of_nonneg_left hs.2 hT.le⟩⟩
  have hn := InteriorParameterScalarTransport.moment_transport hS hP (ACTimeScaling.normalize hT hα)
    (hflow.normalize hT) (htr.normalize hT) hμ₀ hc hμn hun (mul_nonneg hT.le hU) hspeedn
    hK₀ hP₀ (fun s hs => hTube _ (Flow.normalizedTime hT ⟨s,hs⟩).property) hLocalN hRateN
  have hFTC (t : ℝ) (ht : t∈Icc (0:ℝ) T) :
      Integrable (fun x:Plane=>μ t x*P (α t,x)) volume ∧
        moment P α μ t=(∫x:Plane,μ₀ x*P (α 0,x))+∫s in 0..t,rate P α μ u s := by
    have ht' : t/T∈Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩
    have hh := hn.2.2.2 (t/T) ht'
    have he : T*(t/T)=t := by field_simp
    rw [TimeScalingFTC.integral_original hT hscale t] at hh
    simpa only [αn,μn,Flow.normalizedDensity,moment,he,mul_zero] using hh
  obtain ⟨hAC,hD⟩ := IntervalScalarTransport.regularity_of_integral_equation hT.le hRate
    (fun t ht => (hFTC t ht).2)
  exact ⟨by simpa only [αn,mul_zero] using hn.1,hAC,hD,hFTC⟩

end EulerLean.Patch.IntervalInteriorParameterTransport
