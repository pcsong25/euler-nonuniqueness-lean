import EulerLean.Patch.LocalExteriorPhysicalPatchTransport
import EulerLean.Patch.EntireExteriorTagIdentification
import EulerLean.Patch.OriginalWienerTagIdentification
import EulerLean.Patch.InitialClusterEnergy

/-!
# Actual local analytic representation of the ORIGINAL material disk tag

Source PDF82–87, the material-patch identification portion of Lemma3.4.
Inputs are the original arbitrary physical RLF and exact transport from
the LITERAL normalized disk, genuine joint tag measurability, and the
original smooth solenoidal/irrotational exterior on a fixed closed 8R
slab. Its spatial derivative bound and eta<=R/16 are explicit auxiliary
local-data guards. No analytic curve, compact exterior, candidate flow,
current norm/carrier, desired PDE, centroid or identification is an input.

The original-exterior analytic factory is called ONCE with center margin
R/4 and observation radius R. Its SAME g, c, PeA, original analytic maps,
unsigned and signed exact transports are retained. Every initial Lp
membership, positivity, compact support and carrier required for the
nonlinear comparison is derived from the actual translated disk first.
The larger-exterior/actual-restart theorem then identifies the ORIGINAL
tag on the ENTIRE constructed physical interval eta^2*T. This interval
is not shortened by the comparison and the original maps are restricted
in their original physical time without a velocity scaling factor.

The literal original centroid follows from genuine weighted integrability
and the same chart's proved probability mass/zero centered first moment.
Thus this is a representation of the GIVEN material tag, not only the
existence of an auxiliary patch. The original field need not be globally
continuous, bounded or Osgood, and compact extensions are not assumed to
be curl free outside their agreement regions.

This local theorem does NOT provide a uniform-in-eta analytic lifetime,
the source tame deformation bounds, or proportional same-disk difference
estimates. The explicit fixed-ball guards must be discharged in a later
full source-facing Lemma3.4 application; they are not extra hypotheses on
Theorem1.2. The global main theorem and finite-family shooting remain open.
-/

noncomputable section
namespace EulerLean.Patch.LocalMaterialPatchRepresentation
open Set Filter MeasureTheory Euler WeightedWienerSpace WienerProjections WienerAreaChart
open WienerAreaChartGeometry
open scoped Topology
local notation "E" => Space ℤ
local notation "ρ" => (1/256 : ℝ)

theorem exists_representation {Ptime R A η ε : ℝ} (hPtime : 0 < Ptime)
    (hR : 0 < R) (hA : 0 ≤ A) (hη : 0 < η) (hηR : η ≤ R/16) (hε : ε ≠ 0)
    {b : Plane} {u X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn Ptime u X Y)
    {μ : ℝ → Plane → ℝ}
    (htransport : Flow.ExactTransportOn Ptime μ (fun x => DiskDensity.density η (x-b)) X)
    (hμ : AEMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 Ptime)).prod (volume : Measure Plane)))
    {V : ℝ → Plane → Plane} {U : Set (ℝ × Plane)} (hU : IsOpen U)
    (hV : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) U)
    (hDiv : ∀ p ∈ U,
      LinearMap.trace ℝ Plane (fderiv ℝ (V p.1) p.2).toLinearMap = 0)
    (hCurl : ∀ p ∈ U, PlanarConvection.curlMap (fderiv ℝ (V p.1) p.2) = 0)
    (hTube : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b (8*R), (t,x) ∈ U)
    (hBound : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b (8*R),
      ‖fderiv ℝ (V t) x‖ ≤ A)
    (hfield : ∀ t ∈ Icc (0 : ℝ) Ptime, ∀ x ∈ Metric.closedBall b R,
      u t x = canonicalVelocity (PrescribedExteriorTagTransport.density ε μ t) x+V t x) :
    ∃ T > 0, η^2*T ≤ Ptime ∧ ∃ g : ℝ → E, ∃ c : ℝ → Plane,
      ContDiffOn ℝ 1 g (Ioo 0 T) ∧ Continuous g ∧ Continuous c ∧ g 0=0 ∧ c 0=b ∧
      (∀ t ∈ Icc (0 : ℝ) T, WienerReality.reality (g t)=g t ∧ low (g t)=0 ∧ ‖g t‖≤1/1024 ∧
        Summable (fun m => CircularMultiplier.weight ρ 2 m*
          ‖coefficients (CircularMultiplier.weight ρ 1) (g t) m‖) ∧ ‖c t-b‖<R/4) ∧
      (∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt c
        (η • RadialExteriorOperator.mean η (V (η^2*t)) (c t)
          (radialCoefficients (by norm_num : 0≤ρ) (g t))) t) ∧
      ∃ (PeA : ℝ × Plane → ℝ) (N : Set (ℝ × Plane)),
        ContDiff ℝ (⊤ : ℕ∞) PeA ∧ HasCompactSupport PeA ∧ IsOpen N ∧ N ⊆ U ∧
        (∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (c s) (2*η), (η^2*s,x) ∈ N) ∧
        EqOn (StreamTestDerivatives.streamTest PeA) (Function.uncurry V) N ∧
        let μA := WienerPhysicalDensityFlow.density (by norm_num : 0≤ρ) 1 η g c
        let ωA := WienerPhysicalDensityFlow.density (by norm_num : 0≤ρ) ε η g c
        let uA := PrescribedPatchWeakTransport.drift ωA (StreamTestDerivatives.streamTest PeA)
        let XA := IntervalContinuousFlow.forward (η^2*T) uA
        let YA := IntervalContinuousFlow.inverse (η^2*T) uA
        Flow.IsInvertibleRegularLagrangianFlowOn (η^2*T) uA XA YA ∧
        Flow.ExactTransportOn (η^2*T) μA (fun x => DiskDensity.density η (x-b)) XA ∧
        Flow.ExactTransportOn (η^2*T) ωA (fun x => ε*DiskDensity.density η (x-b)) XA ∧
        AEStronglyMeasurable (Function.uncurry μA)
          (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
        AEStronglyMeasurable (Function.uncurry ωA)
          (((volume : Measure ℝ).restrict (Icc 0 (η^2*T))).prod (volume : Measure Plane)) ∧
        ∀ t ∈ Icc (0 : ℝ) (η^2*T), μ t =ᵐ[volume] μA t ∧
          canonicalVelocity (μ t) = canonicalVelocity (μA t) ∧
          Integrable (fun x : Plane => μ t x • x) volume ∧ (∫ x : Plane, μ t x • x)=c (t/η^2) := by
  let S := Metric.ball b (4*R)
  have hCover : Icc (0 : ℝ) Ptime ×ˢ S ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    exact hTube t ht x (Metric.closedBall_subset_closedBall (by linarith : 4*R ≤ 8*R)
      (Metric.ball_subset_closedBall hx))
  have hBalls : ∀ c' ∈ Metric.closedBall b (R/4), Metric.closedBall c' R ⊆ S := by
    intro c' hc' x hx
    have hh := dist_triangle x c' b
    have hcB : dist c' b ≤ R/4 := hc'
    have hxB : dist x c' ≤ R := hx
    change dist x b < 4*R
    linarith
  obtain ⟨T,hT,hTP,g,c,hgC1,hg,hcPath,hg0,hc0,hGood,hCD,PeA,N,hPeA,hcPeA,hN,hNU,
      hTN,heA,hFlow,hTr,hTrSigned,hμA,hωA,hFirstA⟩ :=
    LocalExteriorPhysicalPatchTransport.exists_local_evolution ε hPtime hU hV hDiv
      Metric.isOpen_ball (convex_ball b (4*R)) hCover
      (fun t ht x hx => hCurl (t,x) (hCover ⟨ht,hx⟩))
      (by positivity : 0 < R/4) hR hA hBalls
      (fun t ht x hx => hBound t ht x (Metric.closedBall_subset_closedBall
        (by linarith : 4*R ≤ 8*R) (Metric.ball_subset_closedBall hx)))
      hη (by linarith : η ≤ R/4)
  have hinit (p : ENNReal) : MemLp (fun x : Plane => DiskDensity.density η (x-b)) p volume :=
    InitialClusterEnergy.memLp_translatedDensity η b p
  have hcInit : HasCompactSupport (fun x : Plane => DiskDensity.density η (x-b)) :=
    InitialClusterEnergy.hasCompactSupport_translatedDensity hη b
  have hpos : ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ DiskDensity.density η (x-b) :=
    Eventually.of_forall (fun x => DiskDensity.density_nonneg η (x-b))
  have hsInit : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall b η → DiskDensity.density η (x-b)=0 := by
    exact Eventually.of_forall (fun x hx => InitialClusterEnergy.translatedDensity_zero_of_notMem
      (fun hb => hx (Metric.ball_subset_closedBall hb)))
  have hphysical : 0 ≤ η^2*T := (mul_pos (sq_pos_of_pos hη) hT).le
  have hμshort := hμ.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc le_rfl hTP) le_rfl) le_rfl)
  have hID := EntireExteriorTagIdentification.wiener_eq_entire (by norm_num : 0<ρ) hη hT hε
    ⟨hη.le,(by linarith : η<R)⟩ ⟨(by positivity : 0≤R/2),(by linarith : R/2<R)⟩
    (hflow.restrict hphysical hTP) (htransport.restrict hTP)
    (hinit 1) (hinit ⊤) hcInit hpos hsInit hμshort hU hV hDiv
    (fun t ht x hx => hTube t ⟨ht.1,ht.2.trans hTP⟩ x
      (Metric.closedBall_subset_closedBall (by linarith : 2*R ≤ 8*R) hx))
    (fun t ht => hfield t ⟨ht.1,ht.2.trans hTP⟩)
    hg.continuousOn hcPath.continuousOn
    (fun s hs => (hGood s hs).2.2.1.trans_lt (by norm_num))
    (fun s hs => by have hh := (hGood s hs).2.2.2.2; linarith)
    hFlow hTr hTN heA
  refine ⟨T,hT,hTP,g,c,hgC1,hg,hcPath,hg0,hc0,hGood,hCD,PeA,N,hPeA,hcPeA,hN,hNU,
    hTN,heA,hFlow,hTr,hTrSigned,hμA,hωA,?_⟩
  intro t ht
  have hs := WienerPhysicalDensityFlow.clock_mem hη ht
  have hfirst := OriginalWienerTagIdentification.first_moment_of_identification (by norm_num : 0≤ρ)
    hη g c ((hGood _ hs).2.2.1.trans (by norm_num)) (hGood _ hs).2.1 (hGood _ hs).1 (hID t ht).1
  exact ⟨(hID t ht).1,(hID t ht).2,hfirst.1,hfirst.2⟩

end EulerLean.Patch.LocalMaterialPatchRepresentation
