import EulerLean.Patch.WienerPhysicalCoreIdentity
import EulerLean.Patch.WienerLocalBoundaryEvolution
import EulerLean.Patch.RadialClosedTimeTransport
import EulerLean.Euler.MovingAffineFlowIdentification

/-!
# Actual local nonlinear physical patch transport

The physical canonical-plus-prescribed-stream flow is constructed from the
actual radial density path BEFORE transport. Its genuine moving-affine
core maps have the full eta² clock and actual eta*u-minus-mean jet.
Osgood uniqueness identifies those ORIGINAL maps with the proved core
point flow. Actual full-contour images, the true closed-time radial gauge
and IVT no-crossing then give literal pointwise probability-indicator
transport. The signed vorticity is transported on the SAME physical flow.

The first calculus theorem states its boundary data explicitly. The final
source-facing local existence theorem DISCHARGES ALL coefficient/center
curves, mean jets, boundary images and flow inputs using the constructed
source evolution. It starts only with the actual smooth compact PHYSICAL
exterior stream, local harmonicity/derivative/ball data and the initial
disk. Its conclusions include a genuine original-interval MP invertible
RLF, exact unsigned AND signed disk transport and actual joint densities.
No smooth moving-frame stream, endpoint raw center jet, incoming contour,
flow, transport or PDE certificate is an input to that existence theorem.

This is local auxiliary patch existence for the compact prescribed
exterior. Matching an original local exterior on a larger common carrier,
identifying an already given patch, the uniform source interval/fast
forcing/proportional difference estimates, and full Lemma3.4 remain
separate. No whole-plane unforced main Euler pair is asserted here.
-/

noncomputable section
namespace EulerLean.Patch.WienerPhysicalPatchTransport
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections
open scoped Topology ENNReal
local notation "E" => Space ℤ

theorem exactTransport {ρ η T : ℝ} (hρ : 0<ρ) (hη : 0<η) (hT : 0<T) (ε : ℝ)
    {g : ℝ → E} {c : ℝ → Plane} (hg : ContinuousOn g (Icc 0 T))
    (hc : ContinuousOn c (Icc 0 T))
    (hsmall : ∀s∈Icc (0:ℝ) T,‖g s‖≤1/1024)
    (hreal : ∀s∈Icc (0:ℝ) T,WienerReality.reality (g s)=g s)
    (hhigh : ∀s∈Icc (0:ℝ) T,low (g s)=0)
    {P : ℝ×Plane → ℝ} (hP : ContDiff ℝ (⊤:ℕ∞) P) (hcP : HasCompactSupport P)
    (hcD : ∀s∈Ioo (0:ℝ) T,HasDerivAt c (η • WienerCoreIntervalField.mean hρ.le η P g c s) s)
    (hBoundary : ∀s∈Icc (0:ℝ) T,
      IntervalContinuousFlow.forward T (WienerCoreIntervalField.field hρ.le η ε P g c) s ''
        Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g 0))=
      Set.range (RadialDomain.contour (WienerCoreIntervalField.radius hρ.le g s))) :
    let μ := WienerPhysicalDensityFlow.density hρ.le 1 η g c
    let ω := WienerPhysicalDensityFlow.density hρ.le ε η g c
    let X := IntervalContinuousFlow.forward (η^2*T)
      (PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest P))
    Flow.ExactTransportOn (η^2*T) μ (μ 0) X ∧
      Flow.ExactTransportOn (η^2*T) ω (ω 0) X := by
  let μ := WienerPhysicalDensityFlow.density hρ.le 1 η g c
  let ω := WienerPhysicalDensityFlow.density hρ.le ε η g c
  let u := PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest P)
  let X := IntervalContinuousFlow.forward (η^2*T) u
  let Y := IntervalContinuousFlow.inverse (η^2*T) u
  let W := WienerCoreIntervalField.field hρ.le η ε P g c
  let mean := WienerCoreIntervalField.mean hρ.le η P g c
  let b := c 0
  have hstrict (s : ℝ) (hs : s∈Icc (0:ℝ) T) : ‖g s‖<1/64 :=
    (hsmall s hs).trans_lt (by norm_num)
  obtain ⟨hFlow,hCont,hC1,hX0,hXD⟩ := WienerPhysicalDensityFlow.regularFlow hρ hη hg hc hstrict hT hP hcP (ε:=ε)
  obtain ⟨hMean,hWC,U,hU,Ao,hAo,C,hC,hRange,hSpeed,hMB,hMod⟩ :=
    WienerCoreIntervalField.properties hρ hT.le hη hg hsmall hreal hhigh hP hcP hc ε
  have hClock (s : ℝ) (hs : s∈Icc (0:ℝ) T) : η^2*s∈Icc (0:ℝ) (η^2*T) :=
    ⟨mul_nonneg (sq_nonneg η) hs.1,mul_le_mul_of_nonneg_left hs.2 (sq_nonneg η)⟩
  have hWglobal : MovingAffineFlow.velocity η c mean u=W := by
    funext s y
    exact WienerPhysicalCoreIdentity.velocity_eq hρ.le hη ε g c P s y
  have hID := MovingAffineFlowIdentification.forward_eq_pointFlow hη hT hU
    (by positivity : 0<3*Ao) hC (by nlinarith [mul_nonneg hU hT.le])
    (b:=b) (c:=c) (mean:=mean) (X:=X) (u:=u)
    (by simpa only [hWglobal] using hWC)
    (by simpa only [hWglobal] using hSpeed)
    (by simpa only [hWglobal] using hMod) hc rfl hcD hX0 hC1 (fun t ht x ↦ (hXD t ht x).1)
  rw [hWglobal] at hID
  have hBij (s : ℝ) (hs : s∈Icc (0:ℝ) T) : Function.Bijective (X (η^2*s)) := by
    have hl : Function.LeftInverse (Y (η^2*s)) (X (η^2*s)) :=
      fun x ↦ (hXD _ (hClock s hs) x).2.1
    have hr : Function.RightInverse (Y (η^2*s)) (X (η^2*s)) :=
      fun x ↦ (hXD _ (hClock s hs) x).2.2
    exact ⟨hl.injective,hr.surjective⟩
  let Rcircle : ℝ → Real.Angle → ℝ := fun s θ ↦
    RadialExteriorOperator.radius (WienerAreaChartGeometry.radialCoefficients hρ.le (g s)) θ
  have hRc : ContinuousOn (fun p:ℝ×ℝ ↦ Rcircle p.1 p.2) (Icc 0 T ×ˢ univ) :=
    WienerOsgoodBoundaryImage.continuousOn_radius hρ hg hstrict
  have hRlo (s : ℝ) (hs : s∈Icc (0:ℝ) T) (θ : Real.Angle) : (1:ℝ)/2≤Rcircle s θ := by
    induction θ using Real.Angle.induction_on with
    | _ θ => exact (WienerRadiusGeometry.radius_bounds hρ.le (g s) (hstrict s hs).le θ).1
  have hBdry : ∀s∈Icc (0:ℝ) T,
      MovingAffineFlow.forward η b c X s '' Set.range (RadialDomain.contour (fun θ ↦ Rcircle 0 θ))=
        Set.range (RadialDomain.contour (fun θ ↦ Rcircle s θ)) := by
    intro s hs
    have he : MovingAffineFlow.forward η b c X s=IntervalContinuousFlow.forward T W s :=
      funext (hID s hs)
    rw [he]
    exact hBoundary s hs
  have hInd := RadialClosedTimeTransport.indicator_transport hT.le hRc (by norm_num : (0:ℝ)<1/2) hRlo
    (fun s hs ↦ (MovingAffineFlow.bijective_forward hη.ne' b c (hBij s hs)).1)
    (fun y ↦ MovingAffineFlow.continuousOn_forward hc (fun x ↦ (hC1 x).continuous.continuousOn) y)
    (MovingAffineFlow.forward_zero hη.ne' (by rfl : c 0=b) hX0) hBdry (Real.pi⁻¹)
  have hRawTag (s : ℝ) (hs : s∈Icc (0:ℝ) T) (x : Plane) : μ (η^2*s) (X (η^2*s) x)=μ 0 x := by
    let y := MovingAffineFlow.core η b x
    have hCurrent := congrFun (WienerPhysicalCoreIdentity.density_core hρ.le hη 1 g c s)
      (MovingAffineFlow.forward η b c X s y)
    rw [CanonicalAffineCore.density_apply,MovingAffineFlow.physical_forward hη.ne',
      MovingAffineFlow.physical_core hη.ne'] at hCurrent
    have hInitial := congrFun (WienerPhysicalCoreIdentity.density_core hρ.le hη 1 g c 0) y
    rw [CanonicalAffineCore.density_apply,mul_zero] at hInitial
    change η^2*μ 0 (MovingAffineFlow.physical η b (MovingAffineFlow.core η b x))=_ at hInitial
    rw [MovingAffineFlow.physical_core hη.ne'] at hInitial
    simp only [one_mul] at hCurrent hInitial
    have hTag : RadialAreaCentroid.density (WienerCoreIntervalField.radius hρ.le g s)
        (MovingAffineFlow.forward η b c X s y)=
      RadialAreaCentroid.density (WienerCoreIntervalField.radius hρ.le g 0) y := hInd s hs y
    have he : η^2*μ (η^2*s) (X (η^2*s) x)=η^2*μ 0 x :=
      hCurrent.trans (hTag.trans hInitial.symm)
    exact mul_left_cancel₀ (pow_ne_zero 2 hη.ne') he
  have hScalar (τ : ℝ) (x : Plane) : ω τ x=ε*μ τ x := by
    simp only [ω,μ,WienerPhysicalDensityFlow.density,one_mul]
  have hRawSigned (s : ℝ) (hs : s∈Icc (0:ℝ) T) (x : Plane) : ω (η^2*s) (X (η^2*s) x)=ω 0 x := by
    rw [hScalar,hRawTag s hs x,←hScalar]
  have hTransport (f : ℝ → Plane → ℝ)
      (hr : ∀s∈Icc (0:ℝ) T,∀x,f (η^2*s) (X (η^2*s) x)=f 0 x) :
      Flow.ExactTransportOn (η^2*T) f (f 0) X := by
    intro τ hτ
    have hs := WienerPhysicalDensityFlow.clock_mem hη hτ
    have ht : η^2*(τ/η^2)=τ := mul_div_cancel₀ τ (pow_ne_zero 2 hη.ne')
    exact Eventually.of_forall (fun x ↦ by simpa only [ht] using hr (τ/η^2) hs x)
  change Flow.ExactTransportOn (η^2*T) μ (μ 0) X ∧ Flow.ExactTransportOn (η^2*T) ω (ω 0) X
  exact ⟨hTransport μ hRawTag,hTransport ω hRawSigned⟩

theorem exists_local_evolution (ε:ℝ) {Ptime:ℝ} (hPtime:0<Ptime)
    {P:ℝ×Plane→ℝ} (hP:ContDiff ℝ (⊤:ℕ∞) P) (hcP:HasCompactSupport P)
    {S:Set Plane} (hS:IsOpen S) (hconv:Convex ℝ S)
    (hCurl:∀t∈Icc (0:ℝ) Ptime,∀x∈S,
      PlanarConvection.curlMap (fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x)=0)
    {b:Plane} {r R A η:ℝ} (hr:0<r) (hR:0<R) (hA0:0≤A)
    (hBalls:∀c∈Metric.closedBall b r,Metric.closedBall c R⊆S)
    (hA:∀t∈Icc (0:ℝ) Ptime,∀x∈S,
      ‖fderiv ℝ (fun y=>StreamTestDerivatives.streamTest P (t,y)) x‖≤A)
    (hη:0<η) (hηR:η≤R/4):
    ∃T>0,η^2*T≤Ptime ∧ ∃g:ℝ→E,∃c:ℝ→Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀t∈Icc (0:ℝ) T,WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m=>CircularMultiplier.weight (1/256) 2 m*
          ‖coefficients (CircularMultiplier.weight (1/256) 1) (g t) m‖) ∧ ‖c t-b‖<r) ∧
      (∀t∈Ioo (0:ℝ) T,HasDerivAt c
        (η • WienerCoreIntervalField.mean (by norm_num:0≤(1/256:ℝ)) η P g c t) t) ∧
      let μ:=WienerPhysicalDensityFlow.density (by norm_num:0≤(1/256:ℝ)) 1 η g c
      let ω:=WienerPhysicalDensityFlow.density (by norm_num:0≤(1/256:ℝ)) ε η g c
      let u:=PrescribedPatchWeakTransport.drift ω (StreamTestDerivatives.streamTest P)
      let X:=IntervalContinuousFlow.forward (η^2*T) u
      let Y:=IntervalContinuousFlow.inverse (η^2*T) u
      Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) u X Y ∧
        Flow.ExactTransportOn (η^2*T) μ (fun x=>DiskDensity.density η (x-b)) X ∧
        Flow.ExactTransportOn (η^2*T) ω (fun x=>ε*DiskDensity.density η (x-b)) X ∧
        AEStronglyMeasurable (Function.uncurry μ)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ω)
          (((volume:Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume:Measure Plane)) := by
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,hCD,hBD⟩ :=
    WienerLocalBoundaryEvolution.exists_local_evolution ε hPtime hP hcP hS hconv hCurl hr hR hA0 hBalls hA hη hηR
  have hρ : 0<(1/256:ℝ) := by norm_num
  have hSmall (s:ℝ) (hs:s∈Icc (0:ℝ) T) : ‖g s‖<1/64 :=
    (hGood s hs).2.2.1.trans_lt (by norm_num)
  obtain ⟨hμT,hωT⟩ := exactTransport hρ hη hT ε hg.continuousOn hc.continuousOn
    (fun s hs=>(hGood s hs).2.2.1) (fun s hs=>(hGood s hs).1)
    (fun s hs=>(hGood s hs).2.1) hP hcP hCD hBD
  have hμ0 : WienerPhysicalDensityFlow.density hρ.le 1 η g c 0=
      fun x=>DiskDensity.density η (x-b) := by
    funext x
    simpa only [one_mul] using WienerPhysicalDensityFlow.initial_density hρ.le hη 1 hg0 hc0 x
  have hω0 : WienerPhysicalDensityFlow.density hρ.le ε η g c 0=
      fun x=>ε*DiskDensity.density η (x-b) := by
    funext x
    exact WienerPhysicalDensityFlow.initial_density hρ.le hη ε hg0 hc0 x
  rw [hμ0] at hμT
  rw [hω0] at hωT
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hc,hg0,hc0,hGood,hCD,?_⟩
  exact ⟨(WienerPhysicalDensityFlow.regularFlow hρ hη hg.continuousOn hc.continuousOn hSmall hT hP hcP (ε:=ε)).1,
    hμT,hωT,
    WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg.continuousOn hc.continuousOn hSmall (ε:=1),
    WienerPhysicalDensityFlow.aestronglyMeasurable_density hρ hη hg.continuousOn hc.continuousOn hSmall (ε:=ε)⟩

end EulerLean.Patch.WienerPhysicalPatchTransport
