import EulerLean.Patch.ReferenceHierarchyVelocityC1
import EulerLean.Patch.SourceProbabilityCentroidBall
import EulerLean.Patch.SourceExteriorNormIdentification
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.HierarchyMaterialFiniteRate
import EulerLean.Euler.ActiveTransportTransfer

/-!
# The actual whole-cluster remote material rate in any frozen patch frame

Source PDF30--32 and25--26. A fixed frozen set P can be either neutral
pair: its complement remains the ACTUAL canonical patch field in the
frozen observer velocity. The differentiated remote still removes the
WHOLE four-tag cluster; this is the remote part of a pair budget, not a
false identification with the pair exterior. Frozen i in P and receiving
j remain independent, and all four receiver balls are covered.

Original canonical transport supplies current probability and weighted
first integrability before actual centroid localization and the genuine
C1 directional material identity. Every source row is integrable before
its numerical bound. No assigned material law, current centroid/velocity
certificate, reference derivative or joint temporal infinity is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.ReferenceHierarchyFrozenMaterialBoundC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open scoped ENNReal Topology

theorem material_bound {T q L δ c r : ℝ} (hT : 0<T) (hq : 3≤q)
    (hL : Real.log 8≤L) (hScale : Real.log 2≤3*Scales.alpha q*L)
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hc : 0<c) (hc1 : c≤1) (hr : 0<r)
    {n N : ℕ} (hnN : n≤N) (hrmax : r≤δ*Scales.R L n)
    (ε : Fin 4→ℝ) (hε : ∀ j, |ε j|=1) (P:Finset (Fin 4))
    {Z : ℝ→Plane} (hZ : ContinuousOn Z (Icc (0:ℝ) T))
    {Ω : ℝ→Plane→ℝ} {Ω₀ : Plane→ℝ} {X Y : ℝ→Plane→Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀ : ℕ→Fin 4→Plane→ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k≤N, ∀ j, ∀ᵐ y ∂(volume:Measure Plane), 0≤μ₀ k j y)
    (hmass : ∀ k≤N, ∀ j, (∫ y:Plane,μ₀ k j y)=1)
    (hCS : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier : ∀ t∈Icc (0:ℝ) T, ∀ k≤N, ∀ j, ∀ᵐ y ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t y=0)
    (hPoint : ∀ t∈Ioo (0:ℝ) T, ∀ i∈P, ∀ j∈P.erase i,
      c*Scales.d q L n≤‖centers (μ n) i t-centers (μ n) j t‖)
    (hPatch : ∀ t∈Ioo (0:ℝ) T, ∀ i∈P, ∀ j∈Finset.univ\P,
      ∀ᵐ y∂(volume:Measure Plane), μ n j t y≠0 →
        c*Scales.d q L n≤‖centers (μ n) i t-y‖)
    (hSame : ∀ t∈Ioo (0:ℝ) T, ∀ k∈(Finset.range (N+1)).erase n, ∀ l:Fin 4,
      ∀ᵐ y ∂(volume:Measure Plane), μ k l t y≠0 →
        ∀ j∈Finset.univ.erase l, ∀ᵐ z ∂(volume:Measure Plane),
          μ k j t z≠0 → c*Scales.d q L k≤‖y-z‖) :
    let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
    let b:=centers (μ n)
    let frozen:=fun t i=>FrozenComponentVelocity.physical q L N n ε
      (fun k l=>μ k l t) (fun l=>b l t) P i
    ∀ t∈Ioo (0:ℝ) T, ∀ i∈P, ∀ j x, x∈Metric.ball (b j t) r →
      (∀ k∈(Finset.range (N+1)).erase n, ∀ l,
        Integrable (ExteriorMaterialRate.materialDensity
          (fun z=>(Scales.Gamma q L k*ε l)*μ k l t z) x
          (frozen t i)
          (canonicalVelocity (Ω t))) volume) ∧
      ‖MaterialStreamHessian.materialJacobian (Function.uncurry V)
        (frozen t i) (t,x)‖≤
          (131072/c)*Scales.h L^(2*Scales.beta q-1) := by
  dsimp only
  let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
  let b:=centers (μ n)
  let frozen:=fun t i=>FrozenComponentVelocity.physical q L N n ε
    (fun k l=>μ k l t) (fun l=>b l t) P i
  have hCent (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):
      Integrable (fun y:Plane=>μ n j t y • y) volume ∧
      b j t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have hC1:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j)
      (h1 n hnN j) t ht).1
    have hCTop:=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j)
      (hTop n hnN j) t ht).1
    have hp:=ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr n hnN j t ht) (memLp_one_iff_integrable.mp (h1 n hnN j)) (hpos n hnN j)
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall hC1 hCTop hp.2.1
      (hp.2.2.trans (hmass n hnN j)) (mul_nonneg hδ (Scales.R_pos L n).le) (hcarrier t ht n hnN j)
    exact ⟨hh.1,hh.2.2⟩
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (j:Fin 4):
      b j t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n):=(hCent t ht j).2
  have hActual (j:Fin 4):=ReferenceHierarchyVelocityC1.velocity_gradient_c1 hT hL hδ hδmax hr
    q N n hnN j ε hrmax hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hCS hμ
    (fun t ht=>hCenters t ht j) hcarrier
  intro t ht i hi j x hx
  have htC:=Ioo_subset_Icc_self ht
  have hCurrent1 (k:ℕ) (hk:k≤N) (l:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (h1 k hk l) t htC).1
  have hCurrentTop (k:ℕ) (hk:k≤N) (l:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk l) (hTop k hk l) t htC).1
  have hProb (k:ℕ) (hk:k≤N) (l:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t htC)
      (htr k hk l t htC) (memLp_one_iff_integrable.mp (h1 k hk l)) (hpos k hk l)
  have hMass (k:ℕ) (hk:k≤N) (l:Fin 4) : (∫ y:Plane,μ k l t y)=1:=
    (hProb k hk l).2.2.trans (hmass k hk l)
  have hbi : b i t∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=
    Metric.closedBall_subset_closedBall
      (by nlinarith only [mul_nonneg hδ (Scales.R_pos L n).le]) (hCenters t htC i)
  have hxU : x∈Metric.closedBall (Z t+(Scales.R L n:Plane)) (2*δ*Scales.R L n):=by
    have htri:=dist_triangle x (b j t) (Z t+(Scales.R L n:Plane))
    have hbD:=Metric.mem_closedBall.mp (hCenters t htC j)
    have hxD:=Metric.mem_ball.mp hx
    exact Metric.mem_closedBall.mpr (by linarith only [htri,hbD,hxD,hrmax])
  have hPoint' (l:Fin 4) (hl:l∈P.erase i):c*Scales.d q L n≤‖b i t-b l t‖:=
    hPoint t ht i hi l hl
  have hPatchQ (l:Fin 4) (hl:l∈Finset.univ\P):
      ∀ᵐ y∂(volume:Measure Plane),μ n l t y≠0→c*Scales.d q L n≤‖b i t-y‖:=
    hPatch t ht i hi l hl
  have hFinite:=HierarchyMaterialFiniteRate.bound hq hL hScale hδ hδmax hc hc1 hnN ε hε
    (fun k l=>μ k l t) (fun l=>b l t) P i (Z t) x hCurrent1 hCurrentTop
    (fun k hk l=>(hProb k hk l).2.1) hMass (hcarrier t htC) hbi hxU hPoint' hPatchQ (hSame t ht)
  have hCanonical : canonicalVelocity (Ω t)=
      canonicalVelocity (HierarchyVelocitySplitting.density q L N ε (fun k l=>μ k l t)):=by
    funext y
    exact (TransportedHierarchyIdentification.canonical_at q L N ε hflow hΩtr hΩ1 hΩTop
      μ μ₀ htr hInit h1 hTop t htC y).2.2.2.1
  have hJet:=((hActual j).2.2.2.2 (t,x) ⟨ht,hx⟩
    (frozen t i))
  refine ⟨hJet.1,?_⟩
  change ‖fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (t,x)
    (1,frozen t i)‖≤_
  have hID : fderiv ℝ (PhysicalHierarchyGradientC1.gradient q L N n ε μ) (t,x)
      (1,frozen t i)=
      PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (t,x)
        (frozen t i):=hJet.2
  rw [hID]
  have hRate : PhysicalHierarchyGradientC1.materialRate q L N n ε μ Ω (t,x)
      (frozen t i)=
      HierarchyMaterialFiniteRate.rate q L N n ε (fun k l=>μ k l t) (fun l=>b l t) P i x:=by
    simp only [PhysicalHierarchyGradientC1.materialRate,HierarchyMaterialFiniteRate.rate,hCanonical,frozen]
  rw [hRate]
  exact hFinite.2

end EulerLean.Patch.ReferenceHierarchyFrozenMaterialBoundC1
