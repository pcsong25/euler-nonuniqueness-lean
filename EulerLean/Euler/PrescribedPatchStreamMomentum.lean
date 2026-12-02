import EulerLean.Euler.PrescribedPatchCorrection
import EulerLean.Euler.RelativeCorrectedCurl
import EulerLean.Euler.CanonicalLinearPairing
import EulerLean.Euler.InteriorTransport
import EulerLean.Euler.InteriorTestStream
import EulerLean.Euler.WeakIntegrability

/-!
# The actual projected relative momentum equation with the positive curl correction

Source PDF pp.86–87, the same-initial-patch uniqueness prerequisite.
Two genuine regular Lagrangian transports by canonical(omega_i)+V, with
the SAME bounded compact initial density and V=J grad_x P for an actual
smooth compact spacetime scalar, determine one joint positive normalized
correction C=(2*pi)^(-1)K*div(curl(V)*(u_self,1-u_self,2)).

The actual mixed-time stream identity and the already proved rough
conservative curl identity yield, against EVERY compact solenoidal vector
test, the distributional equation
  partial_t w + div((u_self,1+V) tensor (u_self,1+V)
                     -(u_self,2+V) tensor (u_self,2+V)) = C
modulo pressure. The +inner(C,test) term in the weak density is therefore
the POSITIVE right side from the paper. The compact exterior can have
nonzero curl; no global curl-free assertion is made.

All tested integrability is proved before spatial/time Fubini. Current
Lp bounds, continuity, relative global L2 and the joint correction come
from the actual flows and compact data; neither individual self velocity
is required to be globally L2. A genuine compact scalar primitive covers
ALL solenoidal interior tests. The same correction is chosen BEFORE the
tests. No weak momentum equation, desired time derivative or energy law
is an input. Scope is the physical interval [0,1]; arbitrary-interval
scaling, nonconservative weak-gradient rewriting, energy testing and
Osgood uniqueness remain separate obligations.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchStreamMomentum
open Set Filter MeasureTheory WeakEquation PrescribedPatchWeakTransport
open scoped ENNReal Topology

def density (ω₁ ω₂ : ℝ → Plane → ℝ) (V : ℝ × Plane → Plane)
    (C : ℝ → Plane → Plane) (φ : ℝ × Plane → Plane) (z : ℝ × Plane) : ℝ :=
  momentumDensity (drift ω₁ V) (fun _ _ => 0) φ z -
    momentumDensity (drift ω₂ V) (fun _ _ => 0) φ z + inner ℝ (C z.1 z.2) (φ z)

theorem inner_stream (ψ : Plane → ℝ) (v x : Plane) :
    inner ℝ v (ConvectionIntegration.streamTest ψ x) = -(fderiv ℝ ψ x (perp v)) := by
  have hrotate (a b : Plane) : inner ℝ a (perp b) = -inner ℝ b (perp a) := by
    simp [Complex.inner,perp_re,perp_im]
    ring
  rw [show ConvectionIntegration.streamTest ψ x = perp (gradient ψ x) from rfl,hrotate]
  congr 1
  change (InnerProductSpace.toDual ℝ Plane (gradient ψ x)) (perp v) = _
  rw [toDual_gradient]

theorem correction_actual_curl_eq {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (hcP : HasCompactSupport P) (t : ℝ) {w : Plane → Plane} (hw : MemLp w 2 volume) :
    CanonicalDivL2.weightedCorrection (PrescribedPatchCorrection.curl_memLp hP hcP t) hw =
      CanonicalDivL2.weightedCorrection
        (CanonicalDivL2.memLp_top_exteriorCurl
          (ConvectionIntegration.contDiff_streamTest (CompactStreamVorticityPath.smooth_slice hP t))
          (ConvectionIntegration.hasCompactSupport_streamTest (CompactStreamVorticityPath.compact_slice hcP t))) hw := by
  apply congrArg CanonicalDivL2.correction
  apply MemLp.toLp_congr
  filter_upwards [] with x
  change PrescribedPatchCorrection.physicalCurl P t x • w x =
    CanonicalDivL2.exteriorCurl (fun y => StreamTestDerivatives.streamTest P (t,y)) x • w x
  rw [PrescribedPatchCorrection.physicalCurl_eq hP hcP]

theorem spatial_identity {ω₁ ω₂ : ℝ → Plane → ℝ}
    (h₁1 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω₁ t) 1 volume)
    (h₁T : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω₁ t) ⊤ volume)
    (h₂1 : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω₂ t) 1 volume)
    (h₂T : ∀ t ∈ Icc (0 : ℝ) 1, MemLp (ω₂ t) ⊤ volume)
    {P : ℝ × Plane → ℝ} (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    {C : ℝ → Plane → Plane} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : MemLp (fun x => canonicalVelocity (ω₁ t) x - canonicalVelocity (ω₂ t) x) 2 volume)
    (hCe : C t =ᵐ[volume] (CanonicalDivL2.weightedCorrection
      (PrescribedPatchCorrection.curl_memLp hP hcP t) hw : Plane → Plane))
    {ψ : ℝ × Plane → ℝ} (hψ : IsInteriorTest ψ) :
    Integrable (fun x => density ω₁ ω₂ (StreamTestDerivatives.streamTest P) C
      (StreamTestDerivatives.streamTest ψ) (t,x)) volume ∧
      (∫ x, density ω₁ ω₂ (StreamTestDerivatives.streamTest P) C
        (StreamTestDerivatives.streamTest ψ) (t,x)) = -(2 * Real.pi) *
        ∫ x, relativeDensity ω₁ ω₂ (fun s => canonicalVelocity (ω₁ s))
          (fun s => canonicalVelocity (ω₂ s)) (StreamTestDerivatives.streamTest P) ψ (t,x) := by
  let V := StreamTestDerivatives.streamTest P
  let φ := StreamTestDerivatives.streamTest ψ
  let χ := fun x : Plane => ψ (t,x)
  have hφ := StreamTestDerivatives.isInteriorTest_streamTest hψ
  have hχ := contDiff_spatialSlice hψ.smooth t
  have hcχ := hasCompactSupport_spatialSlice hψ.compactSupport t
  have hl₁ := CanonicalLinearPairing.linear_stream_pairing
    (isCanonicalVelocity_of_memLp_one_top h₁1 h₁T) h₁1 hψ ht
  have hl₂ := CanonicalLinearPairing.linear_stream_pairing
    (isCanonicalVelocity_of_memLp_one_top h₂1 h₂T) h₂1 hψ ht
  have hs := RelativeCorrectedCurl.corrected_test (h₁1 t ht) (h₁T t ht) (h₂1 t ht) (h₂T t ht)
    (CompactStreamVorticityPath.smooth_slice hP t) (CompactStreamVorticityPath.compact_slice hcP t) hχ hcχ hw
  let Corr := CanonicalDivL2.weightedCorrection
    (CanonicalDivL2.memLp_top_exteriorCurl
      (ConvectionIntegration.contDiff_streamTest (CompactStreamVorticityPath.smooth_slice hP t))
      (ConvectionIntegration.hasCompactSupport_streamTest (CompactStreamVorticityPath.compact_slice hcP t))) hw
  have heC : C t =ᵐ[volume] (Corr : Plane → Plane) := by
    simpa only [Corr,correction_actual_curl_eq hP hcP t hw] using hCe
  have hinner : (fun x => inner ℝ (C t x) (φ (t,x))) =ᵐ[volume]
      fun x => -(fderiv ℝ χ x (perp (Corr x))) := by
    filter_upwards [heC] with x hx
    rw [hx]
    exact inner_stream χ (Corr x) x
  have hCI : Integrable (fun x => inner ℝ (C t x) (φ (t,x))) volume :=
    hs.2.2.1.neg.congr hinner.symm
  have hCint : (∫ x, inner ℝ (C t x) (φ (t,x))) = -(∫ x, fderiv ℝ χ x (perp (Corr x))) :=
    (integral_congr_ae hinner).trans (integral_neg _)
  have hspatial : (∫ x, RelativeConservativeCurl.relativeTensorTest (ω₁ t) (ω₂ t) (fun x => V (t,x)) χ x) +
      (∫ x, inner ℝ (C t x) (φ (t,x))) =
      -(2 * Real.pi) * ∫ x, fderiv ℝ χ x
        (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)) x) := by
    rw [hCint]
    exact hs.2.2.2.2.2
  have hspace (x v : Plane) : fderiv ℝ (ConvectionIntegration.streamTest χ) x v =
      spatialTestDerivative φ (t,x) v := by
    have hd := (hφ.smooth.differentiable (by simp) (t,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun L : Plane →L[ℝ] Plane => L v) hd.fderiv
  have hMom : (fun x => density ω₁ ω₂ V C φ (t,x)) = fun x =>
      (inner ℝ (canonicalVelocity (ω₁ t) x) (timeTestDerivative φ (t,x)) -
       inner ℝ (canonicalVelocity (ω₂ t) x) (timeTestDerivative φ (t,x))) +
      RelativeConservativeCurl.relativeTensorTest (ω₁ t) (ω₂ t) (fun x => V (t,x)) χ x +
        inner ℝ (C t x) (φ (t,x)) := by
    funext x
    simp only [density,momentumDensity,drift,zero_mul,add_zero,
      RelativeConservativeCurl.relativeTensorTest,CanonicalConvection.convectiveTest,Pi.add_apply,hspace,inner_add_left]
    ring
  have hTr : (fun x => relativeDensity ω₁ ω₂ (fun s => canonicalVelocity (ω₁ s))
      (fun s => canonicalVelocity (ω₂ s)) V ψ (t,x)) = fun x =>
      (ω₁ t x * fderiv ℝ ψ (t,x) (1,0) - ω₂ t x * fderiv ℝ ψ (t,x) (1,0)) +
      fderiv ℝ χ x (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)) x) := by
    funext x
    simp only [relativeDensity,RelativeCorrectedCurl.transportFlux,χ,fderiv_spatialSlice hψ.smooth]
    ring
  rw [hMom]
  refine ⟨(hl₁.1.sub hl₂.1).add hs.1 |>.add hCI, ?_⟩
  have hi₁ := integral_add ((hl₁.1.sub hl₂.1).add hs.1) hCI
  have hi₂ := integral_add (hl₁.1.sub hl₂.1) hs.1
  have hi₃ := integral_sub hl₁.1 hl₂.1
  have hj₁ := integral_add (hl₁.2.1.sub hl₂.2.1) hs.2.1
  have hj₂ := integral_sub hl₁.2.1 hl₂.2.1
  dsimp only [Pi.add_apply,Pi.sub_apply] at hi₁ hi₂ hi₃ hj₁ hj₂
  have hleft := hi₁.trans (congrArg (fun a => a + ∫ x, inner ℝ (C t x) (φ (t,x))) hi₂)
  have hright := hj₁.trans (congrArg (fun a => a + ∫ x, fderiv ℝ χ x
    (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)) x)) hj₂)
  calc
    _ = ((∫ x, inner ℝ (canonicalVelocity (ω₁ t) x) (timeTestDerivative φ (t,x))) -
          ∫ x, inner ℝ (canonicalVelocity (ω₂ t) x) (timeTestDerivative φ (t,x))) +
          (∫ x, RelativeConservativeCurl.relativeTensorTest (ω₁ t) (ω₂ t) (fun x => V (t,x)) χ x) +
          ∫ x, inner ℝ (C t x) (φ (t,x)) := by
      exact hleft.trans (congrArg (fun a => a +
        (∫ x, RelativeConservativeCurl.relativeTensorTest (ω₁ t) (ω₂ t) (fun x => V (t,x)) χ x) +
        ∫ x, inner ℝ (C t x) (φ (t,x))) hi₃)
    _ = -(2 * Real.pi) * ((∫ x, ω₁ t x * fderiv ℝ ψ (t,x) (1,0)) -
          (∫ x, ω₂ t x * fderiv ℝ ψ (t,x) (1,0)) +
          ∫ x, fderiv ℝ χ x
            (RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)) x)) := by
      rw [hl₁.2.2,hl₂.2.2]
      linarith [hspatial]
    _ = _ := by
      apply congrArg (fun a => -(2 * Real.pi) * a)
      rw [hTr]
      exact hright.symm

theorem tested_integrable {ω₁ ω₂ : ℝ → Plane → ℝ} {V : ℝ × Plane → Plane}
    {C : ℝ → Plane → Plane}
    (hlocal₁ : LocalEulerIntegrability (drift ω₁ V) (fun _ _ => 0))
    (hlocal₂ : LocalEulerIntegrability (drift ω₂ V) (fun _ _ => 0))
    (hC : MemLp (Function.uncurry C) 2 spacetimeVolume)
    {φ : ℝ × Plane → Plane} (hφ : IsInteriorTest φ) :
    Integrable (density ω₁ ω₂ V C φ) spacetimeVolume := by
  have hφ2 : MemLp φ 2 spacetimeVolume :=
    (hφ.smooth.continuous.memLp_of_hasCompactSupport hφ.compactSupport).restrict spacetimeSlab
  have hi : Integrable (fun z => inner ℝ (C z.1 z.2) (φ z)) spacetimeVolume := by
    have he : (fun z => inner ℝ ((hC.toLp (Function.uncurry C)) z) ((hφ2.toLp φ) z)) =ᵐ[spacetimeVolume]
        (fun z => inner ℝ (C z.1 z.2) (φ z)) := by
      filter_upwards [hC.coeFn_toLp,hφ2.coeFn_toLp] with z hz hφz
      rw [hz,hφz]
      rfl
    exact (L2.integrable_inner (𝕜 := ℝ) _ _).congr he
  exact ((momentumDensity_integrable hlocal₁ hφ).sub
    (momentumDensity_integrable hlocal₂ hφ)).add hi

theorem local_integrability_of_flow {ω : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlow (drift ω V) X Y)
    (htransport : Flow.ExactTransport ω ν X)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    LocalEulerIntegrability (drift ω V) (fun _ _ => 0) := by
  obtain ⟨hω1,hω3,_⟩ := PrescribedPatchL2Path.regularity_of_flow hflow htransport h1 hTop hV hcV
  have hT (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω t) ⊤ volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow htransport hTop t ht).1
  have huc : ContinuousOn (Function.uncurry (drift ω V)) spacetimeSlab :=
    ((continuousOn_canonicalVelocity_spacetime hω1 hω3 hT).mono
      (prod_mono Ioo_subset_Icc_self subset_rfl)).add hV.continuous.continuousOn
  have hopen : IsOpen spacetimeSlab := isOpen_Ioo.prod isOpen_univ
  exact ⟨huc.locallyIntegrableOn hopen.measurableSet,
    (huc.norm.pow 2).locallyIntegrableOn hopen.measurableSet,
    (continuousOn_const : ContinuousOn (fun _ : ℝ × Plane => (0 : ℝ)) spacetimeSlab).locallyIntegrableOn
      hopen.measurableSet⟩

theorem stream_momentum {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow
      (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow
      (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) spacetimeVolume)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P)
    (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x - canonicalVelocity (ω₂ t) x)
      2 (by norm_num) volume)
    {C : ℝ → Plane → Plane} (hC : MemLp (Function.uncurry C) 2 spacetimeVolume)
    (hCe : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), C t =ᵐ[volume]
      (CanonicalDivL2.weightedCorrection (PrescribedPatchCorrection.curl_memLp hP hcP t)
        (hw.memLp t ht) : Plane → Plane))
    {ψ : ℝ × Plane → ℝ} (hψ : IsInteriorTest ψ) :
    Integrable (density ω₁ ω₂ (StreamTestDerivatives.streamTest P) C
      (StreamTestDerivatives.streamTest ψ)) spacetimeVolume ∧
      (∫ z, density ω₁ ω₂ (StreamTestDerivatives.streamTest P) C
        (StreamTestDerivatives.streamTest ψ) z ∂spacetimeVolume) = 0 := by
  let V := StreamTestDerivatives.streamTest P
  let φ := StreamTestDerivatives.streamTest ψ
  have hV := StreamTestDerivatives.contDiff_streamTest hP
  have hcV : HasCompactSupport V := hcP.of_isClosed_subset (isClosed_tsupport _)
    (StreamTestDerivatives.tsupport_streamTest_subset (hP.differentiable (by simp)))
  have hleft := tested_integrable
    (local_integrability_of_flow hflow₁ htransport₁ h1 hTop hV hcV)
    (local_integrability_of_flow hflow₂ htransport₂ h1 hTop hV hcV) hC
    (StreamTestDerivatives.isInteriorTest_streamTest hψ)
  have hright := relative_transport hflow₁ hflow₂ htransport₁ htransport₂
    h1 hTop hω₁ hω₂ hV hcV hψ.toInitialTransportTest
  have hleftprod : Integrable (density ω₁ ω₂ V C φ)
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Plane)) := by
    rwa [← Flow.spacetimeVolume_eq_restrictedTime_prod]
  have hrightprod : Integrable (relativeDensity ω₁ ω₂ (fun t => canonicalVelocity (ω₁ t))
      (fun t => canonicalVelocity (ω₂ t)) V ψ)
      (((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)).prod (volume : Measure Plane)) := by
    rw [← Flow.spacetimeVolume_eq_restrictedTime_prod]
    exact hright.1
  have h₁1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω₁ t) 1 volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ h1 t ht).1
  have h₁T (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω₁ t) ⊤ volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1
  have h₂1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω₂ t) 1 volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ h1 t ht).1
  have h₂T (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (ω₂ t) ⊤ volume :=
    (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1
  refine ⟨hleft,?_⟩
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, ∫ x : Plane, density ω₁ ω₂ V C φ (t,x) := by
      rw [Flow.spacetimeVolume_eq_restrictedTime_prod]
      exact integral_prod _ hleftprod
    _ = ∫ t in Ioo (0 : ℝ) 1, -(2 * Real.pi) * ∫ x : Plane,
        relativeDensity ω₁ ω₂ (fun s => canonicalVelocity (ω₁ s))
          (fun s => canonicalVelocity (ω₂ s)) V ψ (t,x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (spatial_identity h₁1 h₁T h₂1 h₂T hP hcP (Ioo_subset_Icc_self ht)
        (hw.memLp t (Ioo_subset_Icc_self ht)) (hCe t (Ioo_subset_Icc_self ht)) hψ).2
    _ = -(2 * Real.pi) * ∫ z, relativeDensity ω₁ ω₂ (fun s => canonicalVelocity (ω₁ s))
        (fun s => canonicalVelocity (ω₂ s)) V ψ z ∂spacetimeVolume := by
      rw [integral_const_mul,Flow.spacetimeVolume_eq_restrictedTime_prod,integral_prod _ hrightprod]
    _ = 0 := by rw [hright.2,mul_zero]

/-- The actual flows determine one correction before ALL compact solenoidal tests. -/
theorem exists_projected_momentum {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {P : ℝ × Plane → ℝ} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow
      (drift ω₁ (StreamTestDerivatives.streamTest P)) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow
      (drift ω₂ (StreamTestDerivatives.streamTest P)) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume) (hc : HasCompactSupport ν)
    (hω₁ : AEStronglyMeasurable (Function.uncurry ω₁) spacetimeVolume)
    (hω₂ : AEStronglyMeasurable (Function.uncurry ω₂) spacetimeVolume)
    (hP : ContDiff ℝ (⊤ : ℕ∞) P) (hcP : HasCompactSupport P) :
    ∃ (hw : StrongLpPath (fun t x => canonicalVelocity (ω₁ t) x - canonicalVelocity (ω₂ t) x)
        2 (by norm_num) volume) (C : ℝ → Plane → Plane),
      StronglyMeasurable (Function.uncurry C) ∧ StrongLpPath C 2 (by norm_num) volume ∧
      (∀ t (ht : t ∈ Icc (0 : ℝ) 1), C t =ᵐ[volume]
        (CanonicalDivL2.weightedCorrection (PrescribedPatchCorrection.curl_memLp hP hcP t)
          (hw.memLp t ht) : Plane → Plane)) ∧
      MemLp (Function.uncurry C) 2 spacetimeVolume ∧
      ∀ φ : ℝ × Plane → Plane, IsInteriorTest φ →
        (∀ z : ℝ × Plane, spatialTestDivergence φ z = 0) →
        Integrable (density ω₁ ω₂ (StreamTestDerivatives.streamTest P) C φ) spacetimeVolume ∧
          (∫ z, density ω₁ ω₂ (StreamTestDerivatives.streamTest P) C φ z ∂spacetimeVolume) = 0 := by
  obtain ⟨hw,C,hCm,hCp,hCe,hC2,_⟩ := PrescribedPatchCorrection.exists_for_flows
    hflow₁ hflow₂ htransport₁ htransport₂ h1 hTop hc hP hcP
  refine ⟨hw,C,hCm,hCp,hCe,hC2,?_⟩
  intro φ hφ hdiv
  obtain ⟨ψ,hψ,hgrad⟩ := InteriorTestStream.exists_scalar_interior_stream hφ hdiv
  have heq : StreamTestDerivatives.streamTest ψ = φ := funext fun z => hgrad z.1 z.2
  simpa only [heq] using stream_momentum hflow₁ hflow₂ htransport₁ htransport₂
    h1 hTop hω₁ hω₂ hP hcP hw hC2 hCe hψ

end EulerLean.Euler.PrescribedPatchStreamMomentum
