import EulerLean.Patch.LocalEndpointCarrierPersistence
import EulerLean.Patch.RestartedCanonicalTagData
import EulerLean.Patch.PhysicalMovingBallGradientC1

/-!
# Actual canonical tag gradients across a physical endpoint

An endpoint of a smaller physical slab is an INTERIOR time of the SAME
larger canonical transport history. Its one source-ball carrier and a
strict observer gap construct a two-sided collar. Genuine restarted
initial compact representatives and the original moving-ball theorem
give gradient C1 and actual material rows there. Inverse TIME translation
restores the original joint derivative, without translating space,
assuming stopped geometry beyond the smaller slab, or asserting temporal
infinity or an outside Euler equation.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.EndpointCanonicalGradientC1
open Set Filter MeasureTheory Euler TransportMoment
open scoped ENNReal Topology

theorem properties {T r s ell tstar : ℝ} (_hr : 0 < r) (hell : 0 < ell)
    (hstar : tstar ∈ Ioo (0 : ℝ) T)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    {μ ν : ℝ → Plane → ℝ} {μ₀ ν₀ : Plane → ℝ}
    (hμtr : Flow.ExactTransportOn T μ μ₀ X)
    (hμ1 : MemLp μ₀ 1 volume) (hμTop : MemLp μ₀ ⊤ volume)
    (hμ : AEStronglyMeasurable (Function.uncurry μ)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hνtr : Flow.ExactTransportOn T ν ν₀ X)
    (hν1 : MemLp ν₀ 1 volume) (hνTop : MemLp ν₀ ⊤ volume) (hcν : HasCompactSupport ν₀)
    (hν : AEStronglyMeasurable (Function.uncurry ν)
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane))) {b : Plane}
    (hcarrier : ∀ᵐ x ∂(volume : Measure Plane), x ∉ Metric.closedBall b s → μ tstar x = 0)
    (hsep : r+s+ell ≤ ‖centroid ν tstar-b‖) :
    AbsolutelyContinuousOnInterval (centroid ν) 0 T ∧
      ContDiffOn ℝ 1 (centroid ν) (Ioo 0 T) ∧
      ∃ e > 0, Icc (tstar-e) (tstar+e) ⊆ Ioo (0 : ℝ) T ∧
        let U : Set (ℝ × Plane) :=
          {p | p.1 ∈ Ioo (tstar-e) (tstar+e) ∧ p.2 ∈ Metric.ball (centroid ν p.1) r}
        IsOpen U ∧ ContDiffOn ℝ 1 (PhysicalMovingBallGradientC1.gradient μ) U ∧
          ∀ p ∈ U, ∀ v : Plane,
            Integrable (ExteriorMaterialRate.materialDensity (μ p.1) p.2 v
              (canonicalVelocity (Ω p.1))) volume ∧
            fderiv ℝ (PhysicalMovingBallGradientC1.gradient μ) p (1,v) =
              ∫ y : Plane, ExteriorMaterialRate.materialDensity (μ p.1) p.2 v
                (canonicalVelocity (Ω p.1)) y := by
  have hT : 0 < T := hstar.1.trans hstar.2
  obtain ⟨hObsAC,hObs1,e,he,hInside,hCollar⟩ :=
    LocalEndpointCarrierPersistence.canonical_centroid_collar hell hstar hflow hΩtr hΩ1 hΩTop
      hμtr hνtr (memLp_one_iff_integrable.mp hν1) hcν hν hcarrier hsep
  let t0 := tstar-e
  let D := 2*e
  have hD : 0 < D := by dsimp only [D]; positivity
  have ht0 : 0 ≤ t0 := (hInside ⟨le_rfl,by linarith only [he]⟩).1.le
  have hEnd : t0+D ≤ T := by
    have hh := (hInside ⟨by linarith only [he],le_rfl⟩).2.le
    dsimp only [t0,D]
    linarith only [hh]
  have hLocal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D) :
      t0+t ∈ Icc (tstar-e) (tstar+e) := by
    dsimp only [t0,D] at *
    constructor <;> linarith only [ht.1,ht.2]
  have hu := TransportedClusterCanonicalRegularity.source_field_inputs (ι := Unit) hT.le
    (fun _ => (1 : ℝ)) (μ := fun _ => Ω) (μ₀ := fun _ => Ω₀) hflow
    (fun _ => hΩtr) (fun _ => hΩ1) (fun _ => hΩTop)
  have hΩeq : ClusterVarianceDynamics.clusterVorticity (fun _ : Unit => (1 : ℝ)) (fun _ => Ω)=Ω := by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hΩeq] at hu
  obtain ⟨_,Umax,hUmax,_,_,_,_,_,hSpeed,_⟩ := hu
  obtain ⟨R,hR,hCoarse⟩ := IntervalCentroidTransport.coarse_support hT hflow hνtr hcν hUmax hSpeed
  have hObsCarrier : ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (0 : Plane) R → ν t0 x=0 := by
    filter_upwards [hCoarse t0 ⟨ht0,by linarith only [hEnd,hD]⟩] with x hx hout
    exact hx (fun hin => hout (Metric.ball_subset_closedBall hin))
  have hSourceCarrier := (hCollar t0 ⟨le_rfl,by dsimp only [t0]; linarith only [he]⟩).1
  obtain ⟨hRF,hRT,hΩc1,hΩcTop,hSourceTr,_,hSource1,_,hSourceCS,hSourceASM⟩ :=
    RestartedCanonicalTagData.properties ht0 hD.le hEnd hflow hΩtr hΩ1 hΩTop
      hμtr hμ1 hμTop hμ (isCompact_closedBall b (s+ell/8)) hSourceCarrier
  obtain ⟨_,_,_,_,hObsTr,_,hObs1N,_,hObsCS,hObsASM⟩ :=
    RestartedCanonicalTagData.properties ht0 hD.le hEnd hflow hΩtr hΩ1 hΩTop
      hνtr hν1 hνTop hν (isCompact_closedBall (0 : Plane) R) hObsCarrier
  have hObs := CanonicalCentroidC1.centroid_c1 hD hRF hRT hΩc1 hΩcTop hObsTr
    (memLp_one_iff_integrable.mp hObs1N) hObsCS hObsASM
  have hMoving := PhysicalMovingBallGradientC1.gradient_c1_material hD
    (by linarith only [hell] : r+(s+ell/8)<r+(s+ell/8)+ell/2)
    hObs.2.1 hObs.2.2.2.2 (continuousOn_const : ContinuousOn (fun _ : ℝ => b) (Icc 0 D))
    (fun t ht => (hCollar _ (hLocal t ht)).2)
    hRF hRT hΩc1 hΩcTop hSourceTr (memLp_one_iff_integrable.mp hSource1) hSourceCS hSourceASM
    (fun t ht => (hCollar _ (hLocal t ht)).1)
  let F : ℝ × Plane → ℝ × Plane := fun p => (p.1-t0,p.2)
  let U : Set (ℝ × Plane) :=
    {p | p.1 ∈ Ioo (tstar-e) (tstar+e) ∧ p.2 ∈ Metric.ball (centroid ν p.1) r}
  have hMap (p : ℝ × Plane) :
      F p ∈ PhysicalMovingBallGradientC1.domain D r (centroid (fun t => ν (t0+t))) ↔ p ∈ U := by
    change ((p.1-t0 ∈ Ioo (0 : ℝ) D) ∧ p.2 ∈ Metric.ball (centroid ν (t0+(p.1-t0))) r) ↔ _
    rw [add_sub_cancel]
    change ((_ ∧ _) ∧ _) ↔ ((_ ∧ _) ∧ _)
    dsimp only [t0,D]
    constructor <;> rintro ⟨⟨hlo,hhi⟩,hx⟩ <;>
      exact ⟨⟨by linarith only [hlo],by linarith only [hhi]⟩,hx⟩
  have hF : ContDiff ℝ 1 F := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hOpen : IsOpen U := by
    have hEq : U=F ⁻¹' PhysicalMovingBallGradientC1.domain D r (centroid (fun t => ν (t0+t))) :=
      Set.ext (fun p => (hMap p).symm)
    rw [hEq]
    exact hMoving.1.preimage hF.continuous
  have hFunction : PhysicalMovingBallGradientC1.gradient (fun t => μ (t0+t)) ∘ F =
      PhysicalMovingBallGradientC1.gradient μ := by
    funext p
    simp only [Function.comp_apply,F,PhysicalMovingBallGradientC1.gradient,add_sub_cancel]
  have hC1 : ContDiffOn ℝ 1 (PhysicalMovingBallGradientC1.gradient μ) U := by
    rw [←hFunction]
    exact hMoving.2.1.comp hF.contDiffOn (fun p hp => (hMap p).mpr hp)
  refine ⟨hObsAC,hObs1,e,he,hInside,hOpen,hC1,?_⟩
  intro p hp v
  have hh := hMoving.2.2 (F p) ((hMap p).mpr hp) v
  have hTranslate : PhysicalMovingBallGradientC1.gradient (fun t => μ (t0+t)) =
      fun q : ℝ × Plane => PhysicalMovingBallGradientC1.gradient μ ((t0,(0 : Plane))+q) := by
    funext q
    simp only [PhysicalMovingBallGradientC1.gradient,Prod.fst_add,Prod.snd_add,zero_add]
  rw [hTranslate,fderiv_comp_add_left] at hh
  have hPoint : (t0,(0 : Plane))+F p=p := by
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,F,zero_add,add_sub_cancel]
  rw [hPoint] at hh
  simpa only [F,Prod.fst_add,Prod.snd_add,zero_add,add_sub_cancel] using hh

end EulerLean.Patch.EndpointCanonicalGradientC1
