import EulerLean.Euler.PrescribedPatchUniqueness
import EulerLean.Euler.IntervalFlow
import EulerLean.Foundation.TimeScalingMeasure

/-!
# Actual prescribed-exterior patch uniqueness on any positive interval

Source PDF86–87. The already derived unit-interval energy/CZ/Osgood
uniqueness is transferred to the SAME original fields and maps on [0,T],
T>0. Time normalization amplifies the density by T and the exterior scalar
stream by T: omegaN(s)=T*omega(T*s), PN(s,x)=T*P(T*s,x). The actual
canonical convolution and actual slice-gradient chain rule prove that
both velocities acquire the ENTIRE factor T. No unit canonical clock or
unchanged normalized circulation is silently assumed.

The positive time homeomorphism proves genuine compact support of PN.
The actual original regular flow supplies the normalized RLF on its SAME
maps and SAME common conull label set. Original exact transport supplies
actual transport of T*nu. Genuine time-product quasi-measure preservation
transfers joint density AE measurability. The open/closed time-slab
measures are identified before that application; no uncountable common
spatial null set is assumed.

The final theorem assumes ONLY actual original interval RLFs transporting
the SAME bounded compact L1 datum, actual smooth compact spacetime P and
joint density measurability. It concludes EVERY original closed-time AE
density equality and EVERY-point equality of the original canonical self
velocities. The nonzero time factor is cancelled only after obtaining the
actual scaled density identity. No energy law, PDE, gradient bound,
continuity, carrier, convergence, normalized-flow or uniqueness oracle is
input. The fixed-extension uniqueness constants need not be uniform in a
disk radius. Actual analytic-contour transport and the uniform/difference
parts of Lemma3.4 remain separate. No private proof is adapted or imported.
-/

noncomputable section
namespace EulerLean.Euler.IntervalPrescribedPatchUniqueness
open Set Filter MeasureTheory PrescribedPatchWeakTransport
open scoped Topology ENNReal

def density (T:ℝ) (ω:ℝ→Plane→ℝ) (s:ℝ) (x:Plane):ℝ:=T*ω (T*s) x

def stream (T:ℝ) (P:ℝ×Plane→ℝ) (p:ℝ×Plane):ℝ:=T*P (T*p.1,p.2)

theorem stream_regularity {T:ℝ} (hT:0<T) {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P):
    ContDiff ℝ (⊤:ℕ∞) (stream T P) ∧ HasCompactSupport (stream T P):=by
  refine ⟨contDiff_const.mul (hP.comp (((contDiff_const (c:=T)).mul contDiff_fst).prodMk contDiff_snd)),?_⟩
  let e:(ℝ×Plane)≃ₜ(ℝ×Plane):=(Homeomorph.mulLeft₀ T hT.ne').prodCongr (Homeomorph.refl Plane)
  have hh:=hcP.comp_homeomorph e
  have hh':HasCompactSupport (fun p:ℝ×Plane=>P (T*p.1,p.2)):=hh
  exact hh'.smul_left (f:=fun _=>T)

theorem streamTest_stream {T:ℝ} {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (s:ℝ) (x:Plane):
    StreamTestDerivatives.streamTest (stream T P) (s,x)=T • StreamTestDerivatives.streamTest P (T*s,x):=by
  unfold StreamTestDerivatives.streamTest stream gradient
  change perp ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (fun z=>T*P (T*s,z)) x))=
    T • perp ((InnerProductSpace.toDual ℝ Plane).symm (fderiv ℝ (fun z=>P (T*s,z)) x))
  have hd:DifferentiableAt ℝ (fun z:Plane=>P (T*s,z)) x:=
    (hP.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
  rw [fderiv_const_mul hd T,
    map_smul,perp_real_smul]

theorem canonical_density (T:ℝ) (ω:ℝ→Plane→ℝ) (s:ℝ) (x:Plane):
    canonicalVelocity (density T ω s) x=T • canonicalVelocity (ω (T*s)) x:=by
  unfold canonicalVelocity density
  simp_rw [mul_smul]
  exact integral_smul T _

theorem normalize_flow {T:ℝ} (hT:0<T) {ω:ℝ→Plane→ℝ} {P:ℝ×Plane→ℝ}
    (hP:ContDiff ℝ (⊤:ℕ∞) P) {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω (StreamTestDerivatives.streamTest P)) X Y):
    Flow.IsInvertibleRegularLagrangianFlow
      (drift (density T ω) (StreamTestDerivatives.streamTest (stream T P)))
      (Flow.normalizedMap T X) (Flow.normalizedMap T Y):=by
  have hh:=hflow.normalize hT
  have he:Flow.normalizedVelocity T (drift ω (StreamTestDerivatives.streamTest P))=
      drift (density T ω) (StreamTestDerivatives.streamTest (stream T P)):=by
    funext s x
    simp only [Flow.normalizedVelocity,drift,canonical_density,streamTest_stream hP,smul_add]
  rw [he] at hh
  exact hh

theorem normalize_transport {T:ℝ} (hT:0<T) {ω:ℝ→Plane→ℝ} {ν:Plane→ℝ} {X:ℝ→Plane→Plane}
    (ht:Flow.ExactTransportOn T ω ν X):
    Flow.ExactTransport (density T ω) (T • ν) (Flow.normalizedMap T X):=by
  intro s hs
  filter_upwards [ht (T*s) (Flow.normalizedTime hT ⟨s,hs⟩).property] with x hx
  change T*ω (T*s) (X (T*s) x)=T*ν x
  rw [hx]

theorem normalize_joint {T:ℝ} (hT:0<T) {ω:ℝ→Plane→ℝ}
    (hω:AEStronglyMeasurable (Function.uncurry ω)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))):
    AEStronglyMeasurable (Function.uncurry (density T ω)) WeakEquation.spacetimeVolume:=by
  rw [Flow.spacetimeVolume_eq_restrictedTime_prod,restrict_Ioo_eq_restrict_Icc]
  exact (TimeScalingMeasure.aestronglyMeasurable_normalize volume hT hω).const_smul T

theorem density_eq_of_flows {T:ℝ} (hT:0<T) {ω₁ ω₂:ℝ→Plane→ℝ} {ν:Plane→ℝ}
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {X₁ Y₁ X₂ Y₂:ℝ→Plane→Plane}
    (hflow₁:Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂:Flow.IsInvertibleRegularLagrangianFlowOn T (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁:Flow.ExactTransportOn T ω₁ ν X₁) (htransport₂:Flow.ExactTransportOn T ω₂ ν X₂)
    (h1:MemLp ν 1 volume) (hTop:MemLp ν ⊤ volume) (hc:HasCompactSupport ν)
    (hω₁:AEStronglyMeasurable (Function.uncurry ω₁)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hω₂:AEStronglyMeasurable (Function.uncurry ω₂)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))):
    ∀t∈Icc (0:ℝ) T,ω₁ t=ᵐ[volume]ω₂ t ∧ canonicalVelocity (ω₁ t)=canonicalVelocity (ω₂ t):=by
  have hPN:=stream_regularity hT hP hcP
  have hn₁:=normalize_flow hT hP hflow₁
  have hn₂:=normalize_flow hT hP hflow₂
  have ht₁:=normalize_transport hT htransport₁
  have ht₂:=normalize_transport hT htransport₂
  have hνN:HasCompactSupport (T • ν):=hc.smul_left (f:=fun _=>T)
  have hh:=PrescribedPatchUniqueness.density_eq_of_flows hPN.1 hPN.2 hn₁ hn₂ ht₁ ht₂
    (h1.const_smul T) (hTop.const_smul T) hνN (normalize_joint hT hω₁) (normalize_joint hT hω₂)
  intro t ht
  have hs:t/T∈Icc (0:ℝ) 1:=⟨div_nonneg ht.1 hT.le,(div_le_one hT).mpr ht.2⟩
  have hclock:T*(t/T)=t:=by field_simp
  have hE:(ω₁ t)=ᵐ[volume](ω₂ t):=by
    filter_upwards [(hh (t/T) hs).1] with x hx
    change T*ω₁ (T*(t/T)) x=T*ω₂ (T*(t/T)) x at hx
    rw [hclock] at hx
    exact mul_left_cancel₀ hT.ne' hx
  refine ⟨hE,?_⟩
  funext x
  change (∫y,ω₁ t y • kernel (x-y))=(∫y,ω₂ t y • kernel (x-y))
  apply integral_congr_ae
  filter_upwards [hE] with y hy
  rw [hy]

end EulerLean.Euler.IntervalPrescribedPatchUniqueness
