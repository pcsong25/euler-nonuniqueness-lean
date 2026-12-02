import EulerLean.Patch.PhysicalHierarchyClosedSpatialContinuity
import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.SourceNormalizationRegularityC1
import EulerLean.Patch.NormalizedSourceReceiverGeometry
import EulerLean.Foundation.SpatialJetContinuity

/-!
# Actual normalized REMOTE source regularity on the same stopped slab

Source PDF pp.23--24,30--32. The original canonical-total/tag transports
and INITIAL finite partition identify the literal normalized hardcoded
exterior with the actual remote field of every OTHER index. The entire
observed four-tag configuration is removed; same-index companions are
not added to this exterior. Current kernel rows and genuine weighted
first moments precede field and raw-centroid identifications.

Existing actual physical velocity/gradient C1 and all closed spatial
jet continuity pull back through the unshifted source coordinates.
Whole spatial-slice equality FIRST gives the true spatial Jacobian and
Hessian equality at closed times. On the actual OPEN interior preimage,
true neighborhood equalities of the field and actual Jacobian precede
the joint C1 transfer. No endpoint material jet or joint time infinity
is inferred from spatial infinity.

The output supplies exactly the closed C0/spatially smooth/actual G,H C0
and div/curl data, open interior velocity/G C1, and all four 4r/3r receiver
inclusions used by the C1 concentration adapter. Honest stopped carriers,
raw-center localization and the strict receiving margin remain inputs;
the latter is supplied uniformly by the existing one-L producer. No Pe,
current norm, field/jet/centroid identity, regularity or budget oracle is
an input. This is a qualitative actual-data bridge, not concentration or
simultaneous stopped-history construction.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedSourceRegularityC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem properties {T q L δ r : ℝ} (hT : 0 < T) (hL : Real.log 8≤L)
    (hδ : 0≤δ) (hδmax : δ≤1/64) (hr : 0<r)
    {n N : ℕ} (hnN : n≤N) (hMargin : 4*(Scales.d q L n*r)<δ*Scales.R L n)
    (ε : Fin 4 → ℝ)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X)
    (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k≤N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1 : ∀ k≤N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k≤N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hc : ∀ k≤N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k≤N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZAC : AbsolutelyContinuousOnInterval Z 0 T)
    (hZ1 : ContDiffOn ℝ 1 Z (Ioo 0 T))
    (hcarrier : ∀ t∈Icc (0:ℝ) T, ∀ k≤N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t∈Icc (0:ℝ) T, ∀ j, centers (μ n) j t∈
      Metric.closedBall (Z t+(Scales.R L n:Plane)) (δ*Scales.R L n)) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let S:=T/τ
    let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
    let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
    let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
    let D:=fun s=>{y:Plane | d • y∈Metric.ball (Z (time 0 τ s)+(Scales.R L n:Plane))
      (2*δ*Scales.R L n)}
    let Cn:={p:ℝ×Plane | p.1∈Icc (0:ℝ) S ∧ p.2∈D p.1}
    let Un:=(point 0 τ d) ⁻¹' PhysicalCanonicalGradientC1.domain T L δ n Z
    ContinuousOn (Function.uncurry Vn) (Icc (0:ℝ) S ×ˢ univ) ∧
      (∀ s∈Icc (0:ℝ) S, IsOpen (D s) ∧ ContDiffOn ℝ (⊤:ℕ∞) (Vn s) (D s)) ∧
      ContinuousOn (spatialJacobian (Function.uncurry Vn)) Cn ∧
      ContinuousOn (spatialHessian (Function.uncurry Vn)) Cn ∧
      (∀ p∈Cn, LinearMap.trace ℝ Plane (spatialJacobian (Function.uncurry Vn) p).toLinearMap=0 ∧
        PlanarConvection.curlMap (spatialJacobian (Function.uncurry Vn) p)=0) ∧
      (∀ s∈Icc (0:ℝ) S, ∀ i x, x∈Metric.ball (centers ν i s) (4*r) → x∈D s) ∧
      IsOpen Un ∧ ContDiffOn ℝ 1 (Function.uncurry Vn) Un ∧
      ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) Un ∧
      ∀ s∈Ioo (0:ℝ) S, ∀ i x, x∈Metric.ball (centers ν i s) (3*r) → (s,x)∈Un := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity 0 τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  let Vp:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k j=>μ k j t)
  let W:=velocity 0 τ d Vp
  let D:=fun s=>{y:Plane | d • y∈Metric.ball (Z (time 0 τ s)+(Scales.R L n:Plane))
    (2*δ*Scales.R L n)}
  let Cp:={p:ℝ×Plane | p.1∈Icc (0:ℝ) T ∧
    p.2∈Metric.ball (Z p.1+(Scales.R L n:Plane)) (2*δ*Scales.R L n)}
  let Cn:={p:ℝ×Plane | p.1∈Icc (0:ℝ) S ∧ p.2∈D p.1}
  let Un:=(point 0 τ d) ⁻¹' PhysicalCanonicalGradientC1.domain T L δ n Z
  have hd : 0<d:=Scales.d_pos q L n
  have hτ : 0<τ:=Scales.tau_pos q L n
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S) : time 0 τ s∈Icc (0:ℝ) T:=by
    change 0+τ*s∈Icc (0:ℝ) T
    simpa only [zero_add] using
      (show τ*s∈Icc (0:ℝ) T from
        ⟨mul_nonneg hτ.le hs.1,by simpa only [mul_comm] using (le_div_iff₀ hτ).mp hs.2⟩)
  have hTimeOpen (s:ℝ) (hs:s∈Ioo (0:ℝ) S) : time 0 τ s∈Ioo (0:ℝ) T:=by
    simpa only [time,zero_add,mul_comm] using
      (show τ*s∈Ioo (0:ℝ) T from
        ⟨mul_pos hτ hs.1,by simpa only [mul_comm] using (lt_div_iff₀ hτ).mp hs.2⟩)
  have hSlice (s:ℝ) (hs:s∈Icc (0:ℝ) S) : Vn s=W s:=by
    funext x
    exact (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hnN ε hflow hΩtr
      μ μ₀ htr hInit h1 hTop 0 s (hTime s hs) x).2.2.2.2
  have hJG (s:ℝ) (hs:s∈Icc (0:ℝ) S) (x:Plane) :
      spatialJacobian (Function.uncurry Vn) (s,x)=spatialJacobian (Function.uncurry W) (s,x):=by
    change fderiv ℝ (Vn s) x=fderiv ℝ (W s) x
    rw [hSlice s hs]
  have hHG (s:ℝ) (hs:s∈Icc (0:ℝ) S) (x:Plane) :
      spatialHessian (Function.uncurry Vn) (s,x)=spatialHessian (Function.uncurry W) (s,x):=by
    change fderiv ℝ (fderiv ℝ (Vn s)) x=fderiv ℝ (fderiv ℝ (W s)) x
    rw [hSlice s hs]
  have hZC : ContinuousOn Z (Icc (0:ℝ) T):=hZAC.continuousOn.mono Icc_subset_uIcc
  have hPhysical:=PhysicalHierarchyVelocityC1.velocity_gradient_c1 hT hL hδ hδmax q N n ε
    hZAC hZ1 hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hTop hc hμ hcarrier
  have hClosed:=PhysicalHierarchyClosedSpatialContinuity.continuous_spatial_jets
    hT.le hL hδ hδmax q N n ε hZC hflow μ μ₀ htr h1 hTop hcarrier
  have hJets:=SpatialJetContinuity.continuousOn_field_gradient_hessian
    (f:=Function.uncurry Vp) hClosed.2
  have hJp : ContinuousOn (spatialJacobian (Function.uncurry Vp)) Cp:=hJets.2.1
  have hHp : ContinuousOn (spatialHessian (Function.uncurry Vp)) Cp:=hJets.2.2
  have hPointC : Continuous (point 0 τ d):=by unfold point time;fun_prop
  have hMapC (p:ℝ×Plane) (hp:p∈Cn) : point 0 τ d p∈Cp:=⟨hTime p.1 hp.1,hp.2⟩
  have hNormalizedClosed:=SourceNormalizationRegularityC1.continuous_spatial_data hd 0 τ
    hJets.1 hJp hHp
  have hWGlobal : ContinuousOn (Function.uncurry W) (Icc (0:ℝ) S ×ˢ univ):=
    (hPhysical.1.comp hPointC.continuousOn (fun p hp=>⟨hTime p.1 hp.1,mem_univ _⟩)).const_smul (τ/d)
  have hPreTime (p:ℝ×Plane) (hp:p∈Un) : p.1∈Ioo (0:ℝ) S:=by
    have ht : τ*p.1∈Ioo (0:ℝ) T:=by simpa only [Un,PhysicalCanonicalGradientC1.domain,point,time,zero_add] using hp.1
    exact ⟨(mul_pos_iff_of_pos_left hτ).mp ht.1,
      (lt_div_iff₀ hτ).mpr (by simpa only [mul_comm] using ht.2)⟩
  have hG1 : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vp))
      (PhysicalCanonicalGradientC1.domain T L δ n Z):=hPhysical.2.2.2.1
  have hNormalized1:=SourceNormalizationRegularityC1.contDiffOn_velocity_gradient (V:=Vp) hd 0 τ
    hPhysical.2.2.1 hG1
  have hOpen : IsOpen Un:=hPhysical.2.1.preimage hPointC
  have hValueGerm (p:ℝ×Plane) (hp:p∈Un) :
      Function.uncurry Vn=ᶠ[𝓝 p] Function.uncurry W:=by
    filter_upwards [hOpen.mem_nhds hp] with z hz
    exact congrFun (hSlice z.1 (Ioo_subset_Icc_self (hPreTime z hz))) z.2
  have hGradientGerm (p:ℝ×Plane) (hp:p∈Un) :
      spatialJacobian (Function.uncurry Vn)=ᶠ[𝓝 p] spatialJacobian (Function.uncurry W):=by
    filter_upwards [hOpen.mem_nhds hp] with z hz
    exact hJG z.1 (Ioo_subset_Icc_self (hPreTime z hz)) z.2
  have hVn1 : ContDiffOn ℝ 1 (Function.uncurry Vn) Un:=by
    intro p hp
    exact ((hNormalized1.1.contDiffAt (hOpen.mem_nhds hp)).congr_of_eventuallyEq
      (hValueGerm p hp)).contDiffWithinAt
  have hGn1 : ContDiffOn ℝ 1 (spatialJacobian (Function.uncurry Vn)) Un:=by
    intro p hp
    exact ((hNormalized1.2.contDiffAt (hOpen.mem_nhds hp)).congr_of_eventuallyEq
      (hGradientGerm p hp)).contDiffWithinAt
  have hReceive (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i:Fin 4) (x:Plane)
      (hx:x∈Metric.ball (centers ν i s) (4*r)) : x∈D s:=by
    have ht:=hTime s hs
    have hMom:=HierarchyNormalizedSourceIdentificationC1.normalized_centers_at q L hnN hflow
      μ μ₀ htr hTop 0 s ht (Z (time 0 τ s)) δ (hcarrier _ ht n hnN)
    have hC : centers ν i s=d⁻¹ • centers (μ n) i (time 0 τ s):=(hMom i).2.2
    exact NormalizedSourceReceiverGeometry.normalized_receiver_mem n (Z (time 0 τ s))
      (centers (μ n) i (time 0 τ s)) x hMargin (hCenters _ ht i)
      (by rw [←hC];exact Metric.ball_subset_closedBall hx)
  refine ⟨hWGlobal.congr (fun p hp=>congrFun (hSlice p.1 hp.1) p.2),?_,?_,?_,?_,hReceive,
    hOpen,hVn1,hGn1,?_⟩
  · intro s hs
    exact ⟨Metric.isOpen_ball.preimage (by fun_prop),
      (SourceNormalizationRegularityC1.spatially_smooth 0 τ d s (hClosed.1 _ (hTime s hs))).congr
        (fun x _=>congrFun (hSlice s hs) x)⟩
  · exact (hNormalizedClosed.2.1.mono hMapC).congr (fun p hp=>hJG p.1 hp.1 p.2)
  · exact (hNormalizedClosed.2.2.mono hMapC).congr (fun p hp=>hHG p.1 hp.1 p.2)
  · intro p hp
    have ht:=hTime p.1 hp.1
    have hCurrent (k:ℕ) (hk:k≤N) (j:Fin 4) : Integrable (μ k j (time 0 τ p.1)) volume:=
      memLp_one_iff_integrable.mp
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j) (h1 k hk j) _ ht).1
    have hDC:=(HierarchyExteriorSpatialRegularity.spatially_smooth (q:=q) hL hδ hδmax ε
      (fun k j=>μ k j (time 0 τ p.1)) (Z (time 0 τ p.1)) hCurrent (hcarrier _ ht)).2
      (d • p.2) hp.2
    have hJ : spatialJacobian (Function.uncurry Vn) p=
        τ • fderiv ℝ (Vp (time 0 τ p.1)) (d • p.2):=by
      exact (hJG p.1 hp.1 p.2).trans (spatialJacobian_velocity hd 0 τ Vp p)
    constructor
    · rw [←PlanarDivCurl.divergenceMap_apply,hJ,map_smul,hDC.1,smul_zero]
    · rw [hJ,map_smul,hDC.2,smul_zero]
  · intro s hs i x hx
    exact ⟨hTimeOpen s hs,hReceive s (Ioo_subset_Icc_self hs) i x
      ((Metric.ball_subset_ball (by linarith : 3*r≤4*r)) hx)⟩

end EulerLean.Patch.HierarchyNormalizedSourceRegularityC1
