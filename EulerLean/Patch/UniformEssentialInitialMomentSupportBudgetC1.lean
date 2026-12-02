import EulerLean.Patch.UniformInitialMomentSupportBudgetC1
import EulerLean.Patch.SourceInitialRearrangement

/-!
# The same one-potential moment/support conclusion for essential initial carriers

PDF25,80--81. Honest inherited initial polynomial support already gives
an actual compact closed ball. Its indicator representative transfers
all initial data/weighted quantities and SAME exact transport before
ONE call to the genuine stopped one-potential producer. Only pointwise
HasCompactSupport is removed; no compact-set/certificate input is added.
Actual current densities, original maps, full age and output Properties
are unchanged. No new disk, zero deficit or second P is selected.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.UniformEssentialInitialMomentSupportBudgetHelper
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open NeutralPairCentroidDynamics NeutralPairEnergyTransport MaterialStreamHessian
open GivenNeutralPairMomentSupportC1 (Properties)
open scoped ENNReal Topology

theorem uniform_budget {r ell ellPlus A₀:ℝ} (hr:0<r) (hell:0<ell)
    (hrl:r≤ell/16) (hPlus:0≤ellPlus) (hA₀:0≤A₀):
    ∃δ>0,δ≤1 ∧ ∀(Cinit:ℝ),0≤Cinit →
      ∃R>0,R<r ∧ R≤ell/32 ∧ ∃η₀>0,η₀<1 ∧ η₀<R ∧ ∃C≥1,
      ∀{η T spre:ℝ} (_hη:0<η) (_hηη:η<η₀) (_hT:0<T)
      (_hpre:0≤spre) (_htime:spre+T≤η^(-1/2:ℝ))
    (μ : Fin 2 → ℝ → Plane → ℝ) (μ₀ : Fin 2 → Plane → ℝ)
    {u X Y : ℝ → Plane → Plane} (_hflow : Flow.IsInvertibleRegularLagrangianFlowOn T u X Y)
    (_htransport : ∀ i, Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (_h1 : ∀ i, MemLp (μ₀ i) 1 volume) (_hTop : ∀ i, MemLp (μ₀ i) ⊤ volume)
    (_hpos : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ i x)
    (_hheight : ∀ i, ∀ᵐ x ∂(volume : Measure Plane), μ₀ i x ≤ (Real.pi * η ^ 2)⁻¹)
    (_hmass : ∀ i, (∫ x : Plane, μ₀ i x) = 1)
    (_hinit : ∀ i, variance (μ₀ i) + deficit η (μ₀ i) ≤ Cinit * η ^ 2)
    (_hinit24:∀i,(∫x:Plane,μ₀ i x*‖x-(∫y:Plane,μ₀ i y • y)‖^24)≤Cinit*(η*(1+spre))^8)
    (_hinitSupport:∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (∫y:Plane,μ₀ i y • y) (Cinit*SupportScale.polynomialRadius η spre)→μ₀ i x=0)
    (_hμ : ∀ i, AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (_hu : ContinuousOn (Function.uncurry u) (Icc (0:ℝ) T×ˢuniv))
    {U Ao Co:ℝ} (_hU:0≤U) (_hAo:0<Ao) (_hCo:0≤Co) (_hRange:1+2*U*T≤Ao)
    (_hspeed:∀t∈Icc (0:ℝ) T,∀x:Plane,‖u t x‖≤U)
    (_hmod:∀t∈Icc (0:ℝ) T,∀x y,‖x-y‖≤Ao→‖u t x-u t y‖≤Co*Osgood.osgoodModulus Ao ‖x-y‖)
    (_hs : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (centroid (μ i) t) R → μ i t x = 0)
    (_hsep : ∀ t ∈ Icc (0 : ℝ) T, ell ≤ ‖separation μ t‖)
    (_hUpper:∀t∈Icc (0:ℝ) T,‖separation μ t‖≤2*ellPlus)
    (_hVC : ∀ i, ContinuousOn (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hSlice : ∀ i t, t ∈ Icc (0 : ℝ) T →
      ContDiffOn ℝ (⊤ : ℕ∞) (exterior μ u t) (Metric.ball (centers μ i t) (4*r)))
    (_hGC : ∀ i, ContinuousOn
      (fun p : ℝ × Plane => fderiv ℝ (exterior μ u p.1) p.2)
      {p : ℝ × Plane | p.1 ∈ Icc (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (4*r)})
    (_hDiv : ∀ i t, t ∈ Icc (0 : ℝ) T → ∀ x ∈ Metric.ball (centers μ i t) (4*r),
      LinearMap.trace ℝ Plane (fderiv ℝ (exterior μ u t) x).toLinearMap = 0)
    (_hV : ∀ i, ContDiffOn ℝ 1 (Function.uncurry (exterior μ u))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (_hG : ∀ i, ContDiffOn ℝ 1 (MaterialStreamHessian.spatialJacobian (Function.uncurry (exterior μ u)))
      {p : ℝ × Plane | p.1 ∈ Ioo (0 : ℝ) T ∧ p.2 ∈ Metric.ball (centers μ i p.1) (3*r)})
    (A B H : ℝ → ℝ)
    (_hA : AEStronglyMeasurable A ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hB : AEStronglyMeasurable B ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hA0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ A t)
    (_hB0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ B t)
    (_hH0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ H t)
    (_hsup : ∀ t ∈ Icc (0 : ℝ) T, A t ≤ A₀)
    (_hDA : ∀ t ∈ Icc (0 : ℝ) T, ∀ i x, ‖x - centroid (μ i) t‖ < 2 * r →
      ‖fderiv ℝ (exterior μ u t) x‖ ≤ A t)
    (_hDB : ∀ t ∈ Ioo (0 : ℝ) T, ∀ i j x, ‖x - centroid (μ j) t‖ < 2 * r →
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry (exterior μ u))
        (pointVelocity μ u t i) (t, x)‖ ≤ B t)
    (_hDH:∀t∈Icc (0:ℝ) T,∀i x,‖x-centroid (μ i) t‖<2*r→
      ‖fderiv ℝ (fderiv ℝ (exterior μ u t)) x‖≤H t)
    (_hHm:AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 T)))
    (_hcross : ∀ t ∈ Icc (0 : ℝ) T,
      ‖exterior μ u t (centroid (μ 0) t) - exterior μ u t (centroid (μ 1) t)‖ ≤ A t * ‖separation μ t‖)
    (_hbudgeti : Integrable (NeutralPairVarianceConcentration.budget A B H) ((volume : Measure ℝ).restrict (Icc 0 T)))
    (_hbudget : (∫ t in 0..T, NeutralPairVarianceConcentration.budget A B H t) ≤ δ),
      ∃(P:ℝ×Plane→ℝ) (Bspace:Set Plane),Properties r R C η T spre μ u P Bspace :=by
  obtain ⟨δ,hδ,hδ1,hAll⟩:=
    UniformInitialMomentSupportBudgetHelper.uniform_budget hr hell hrl hPlus hA₀
  refine ⟨δ,hδ,hδ1,?_⟩
  intro Cinit hCinit
  obtain ⟨R,hR,hRr,hRl,η₀,hη₀,hη01,hη0R,C,hC,hGiven⟩:=hAll Cinit hCinit
  refine ⟨R,hR,hRr,hRl,η₀,hη₀,hη01,hη0R,C,hC,?_⟩
  intro η T spre hη hηη hT hpre htime μ μ₀ u X Y hflow htransport h1 hTop hpos hheight hmass
    hinit hinit24 hinitSupport hμ hu U Ao Co hU hAo hCo hRange hspeed hmod hs hsep hUpper
    hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB hDH hHm hcross hbudgeti hbudget
  classical
  let b₀ (i:Fin 2):Plane:=∫y:Plane,μ₀ i y • y
  let K (i:Fin 2):Set Plane:=Metric.closedBall (b₀ i) (Cinit*SupportScale.polynomialRadius η spre)
  let ν₀ (i:Fin 2):Plane→ℝ:=SourceInitialRearrangement.compactRepresentative (K i) (μ₀ i)
  have hEq (i:Fin 2):ν₀ i=ᵐ[volume]μ₀ i:=
    SourceInitialRearrangement.compactRepresentative_ae_eq (hinitSupport i)
  have hCompact (i:Fin 2):HasCompactSupport (ν₀ i):=
    SourceInitialRearrangement.hasCompactSupport_compactRepresentative (isCompact_closedBall _ _) (μ₀ i)
  have hCenter (i:Fin 2):(∫y:Plane,ν₀ i y • y)=b₀ i:=
    integral_congr_ae ((hEq i).mono fun _ hx=>by simp only [hx])
  have hν1 (i:Fin 2):MemLp (ν₀ i) 1 volume:=(memLp_congr_ae (hEq i)).mpr (h1 i)
  have hνTop (i:Fin 2):MemLp (ν₀ i) ⊤ volume:=(memLp_congr_ae (hEq i)).mpr (hTop i)
  have hνpos (i:Fin 2):∀ᵐx∂(volume:Measure Plane),0≤ν₀ i x:=by
    filter_upwards [hEq i,hpos i] with x he hp
    rwa [he]
  have hνheight (i:Fin 2):∀ᵐx∂(volume:Measure Plane),ν₀ i x≤(Real.pi*η^2)⁻¹:=by
    filter_upwards [hEq i,hheight i] with x he hh
    rwa [he]
  have hνmass (i:Fin 2):(∫x:Plane,ν₀ i x)=1:=(integral_congr_ae (hEq i)).trans (hmass i)
  have hνtransport (i:Fin 2):Flow.ExactTransportOn T (μ i) (ν₀ i) X:=
    (SourceInitialRearrangement.exactTransportOn_congr_initial (hEq i).symm).mp (htransport i)
  have hνinit (i:Fin 2):variance (ν₀ i)+deficit η (ν₀ i)≤Cinit*η^2:=by
    have hh:=VarianceConcentration.variance_deficit_congr (hEq i) η
    rw [hh.1,hh.2]
    exact hinit i
  have hνinit24 (i:Fin 2):(∫x:Plane,ν₀ i x*‖x-(∫y:Plane,ν₀ i y • y)‖^24)≤Cinit*(η*(1+spre))^8:=by
    rw [hCenter i]
    exact (integral_congr_ae ((hEq i).mono fun _ hx=>by simp only [hx,b₀])).trans_le (hinit24 i)
  have hνsupport (i:Fin 2):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (∫y:Plane,ν₀ i y • y) (Cinit*SupportScale.polynomialRadius η spre)→ν₀ i x=0:=by
    rw [hCenter i]
    filter_upwards [hEq i,hinitSupport i] with x he hs
    exact fun hn=>he.trans (hs hn)
  exact hGiven hη hηη hT hpre htime μ ν₀ hflow hνtransport hν1 hνTop hνpos hνheight hνmass hCompact
    hνinit hνinit24 hνsupport hμ hu hU hAo hCo hRange hspeed hmod hs hsep hUpper
    hVC hSlice hGC hDiv hV hG A B H hAm hBm hA0 hB0 hH0 hsup hDA hDB hDH hHm hcross hbudgeti hbudget

end EulerLean.Patch.UniformEssentialInitialMomentSupportBudgetHelper
