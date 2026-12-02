import EulerLean.Patch.HierarchyQuietUnstableFacesC1
import EulerLean.Patch.CanonicalCentroidWithinDerivative

/-!
# Genuine initial right derivatives at the quiet unstable faces

Source PDF pp.33--34,(4.7), and p.69, Proposition6.7. The EXACT original
stopped-history data of the interior-face producer derive actual closed
centroid within jets and CLOSED continuity of their velocity averages.
True within-C1 calculus, affine source scaling and genuine first-moment
identities then make the actual normalized centroids C1 ON the slab.

The genuine axes/forward-chart composition gives actual angle-free A/U/V
C1 ON the closed interval, without theta continuity or phase selection.
Thus actual derivWithin U is continuous. Only at INTERIOR times is it
identified with the ordinary derivative. The genuine actual residual is
passed to zero by closure, with its ORIGINAL shared coefficient CV.

At an initial parameter face Uinit=sign*BRef*b, the original transported
disks derive U(0)=Uinit before applying the two signed bounds. UD is the
actual derivWithin on Icc(0,T/tau), not an assigned jet. Both closed-within
and genuine RIGHT Ici(0) jets have strict signed outward margin.
No global derivative of the original arbitrary outside-slab values,
endpoint material Jacobian, full-family exit-map or quiet selection is
claimed. Constants, signs, original time-zero clock and stopped geometry
are unchanged; no full unit Euler predicate or new certificate is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyQuietInitialUnstableFacesC1
open Set Filter MeasureTheory Euler ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem normalized_centroid_closed_c1 {T d τ S:ℝ}
    (hT:0<T) (hd:0<d) (hτ:0<τ) (hS:0≤S) (hEnd:0+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    {μ:ℝ→Plane→ℝ} {μ₀:Plane→ℝ} (htr:Flow.ExactTransportOn T μ μ₀ X)
    (h1:MemLp μ₀ 1 volume) (hTop:MemLp μ₀ ⊤ volume) (hc:HasCompactSupport μ₀)
    (hμ:AEStronglyMeasurable (Function.uncurry μ)
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    ContDiffOn ℝ 1 (TransportMoment.centroid (fun s=>CanonicalSpatialRescaling.density d 1 (μ (time 0 τ s)))) (Icc 0 S) := by
  have hRate:=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop htr
    (memLp_one_iff_integrable.mp h1) hc hμ
  have hWithin:=CanonicalCentroidWithinDerivative.at_closed_time hT hflow hΩtr hΩ1 hΩTop htr
    (memLp_one_iff_integrable.mp h1) hc hμ
  have hPhysical:ContDiffOn ℝ 1 (TransportMoment.centroid μ) (Icc 0 T):=
    (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr
      ⟨fun t ht=>(hWithin t ht).2.1.differentiableWithinAt,
        hRate.1.congr (fun t ht=>(hWithin t ht).2.2)⟩
  have hMom:=SourceNormalizedCentroidC1.source_data hT hd hτ hS (by norm_num : (0:ℝ)≤0) hEnd
    hflow hΩtr hΩ1 hΩTop htr h1 hTop hc hμ
  have hTime:ContDiff ℝ 1 (time 0 τ):=by unfold time;fun_prop
  have hMap:MapsTo (time 0 τ) (Icc 0 S) (Icc 0 T):=by
    intro s hs
    dsimp only [time]
    exact ⟨add_nonneg le_rfl (mul_nonneg hτ.le hs.1),
      by linarith only [mul_le_mul_of_nonneg_left hs.2 hτ.le,hEnd]⟩
  apply ((hPhysical.comp hTime.contDiffOn hMap).const_smul d⁻¹).congr
  intro s hs
  exact (hMom.2.2.1 s hs).2.2

private theorem coordinates_closed_c1 {S:ℝ} (y:ℝ→Configuration)
    (hy:ContDiffOn ℝ 1 y (Icc 0 S)) (A U V θ:ℝ→ℝ) (ξ:ℝ→Plane)
    (hA:∀s∈Icc (0:ℝ) S,|A s-1|≤1/16)
    (hU:∀s∈Icc (0:ℝ) S,|U s|≤1/16) (hV:∀s∈Icc (0:ℝ) S,|V s|≤1/16)
    (hchart:∀s∈Icc (0:ℝ) S,CenteredChart.axesCLM (y s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) :
    ContDiffOn ℝ 1 (fun s=>(A s,U s,V s)) (Icc 0 S) := by
  let γ:=fun s=>CenteredChart.axesCLM (y s)
  have hγ:ContDiffOn ℝ 1 γ (Icc 0 S):=CenteredChart.axesCLM.contDiff.comp_contDiffOn hy
  have hBox (s:ℝ) (hs:s∈Icc (0:ℝ) S):(A s,U s,V s)∈smallSaddleBox:=by
    refine ⟨?_,?_,?_⟩ <;> constructor <;>
      linarith only [(abs_le.mp (hA s hs)).1,(abs_le.mp (hA s hs)).2,
        (abs_le.mp (hU s hs)).1,(abs_le.mp (hU s hs)).2,
        (abs_le.mp (hV s hs)).1,(abs_le.mp (hV s hs)).2]
  have hIntrinsic:ContDiffOn ℝ 1 (fun s=>(Intrinsic.A (γ s).1.1 (γ s).1.2,
      ActualSaddle.U (γ s).1.1 (γ s).1.2,ActualSaddle.V (γ s).1.1 (γ s).1.2)) (Icc 0 S):=by
    intro s hs
    have hDom:γ s∈ForwardChart.domain (θ s):=by
      rw [show γ s=FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s)) from hchart s hs]
      exact LocalChart.physical_subset_forwardDomain (θ s)
        (LocalChart.inverseTuple_mem_physicalDomain (θ s) ((A s,U s,V s),(θ s,ξ s))
          (LocalChart.source_box_mem_parameterDomain (θ s) _ (hBox s hs)
            (by simp only [sub_self,abs_zero];positivity)))
    have hF:ContDiffAt ℝ 1 (fun q:FullChartSmooth.AxesOffset=>
        (Intrinsic.A q.1.1 q.1.2,ActualSaddle.U q.1.1 q.1.2,ActualSaddle.V q.1.1 q.1.2)) (γ s):=by
      simpa only [ForwardChart.forward] using
        ((ForwardChart.contDiffAt_forward (θ s) (γ s) hDom).fst.of_le (by simp))
    exact hF.comp_contDiffWithinAt s (hγ s hs)
  apply hIntrinsic.congr
  intro s hs
  have hh:=SourceShapePathRegularity.coordinates_eq ((A s,U s,V s),(θ s,ξ s)) (hBox s hs) (hchart s hs)
  exact Prod.ext hh.1.symm (Prod.ext hh.2.1.symm hh.2.2.symm)

private theorem residual_at_zero {S K:ℝ} {U a:ℝ→ℝ} (hS:0<S)
    (hU:ContDiffOn ℝ 1 U (Icc 0 S)) (ha:ContinuousOn a (Icc 0 S))
    (hBound:∀s∈Ioo (0:ℝ) S,|deriv U s-a s*U s|≤K) :
    |derivWithin U (Icc 0 S) 0-a 0*U 0|≤K := by
  have hD:ContinuousOn (derivWithin U (Icc 0 S)) (Icc 0 S):=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hS)).mp hU).2
  have hR:ContinuousOn (fun s=>|derivWithin U (Icc 0 S) s-a s*U s|) (Icc 0 S):=
    (hD.sub (ha.mul hU.continuousOn)).abs
  apply le_on_closure (s:=Ioo (0:ℝ) S)
    (f:=fun s=>|derivWithin U (Icc 0 S) s-a s*U s|) (g:=fun _=>K) (x:=(0:ℝ))
    (fun s hs=>by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)];exact hBound s hs)
    (by simpa only [closure_Ioo hS.ne] using hR) continuousOn_const
  simpa only [closure_Ioo hS.ne] using (show (0:ℝ)∈Icc 0 S from ⟨le_rfl,hS.le⟩)

theorem initial_faces {T q L δ Cvar r : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (hScale : Real.log 2 ≤ 3*Scales.alpha q*L)
    (hδ : 0 < δ) (hδmax : δ ≤ 1/64) (hCvar : 0 ≤ Cvar) (hr : 0 < r) (hrmax : r ≤ 1/16)
    {n N : ℕ} (hnN : n ≤ N) (hMargin : 4*(Scales.d q L n*r) < δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (hInit : Ω₀ =ᵐ[volume] HierarchyVelocitySplitting.density q L N strength μ₀)
    (h1 : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) 1 volume)
    (hTop : ∀ k ≤ N, ∀ j, MemLp (μ₀ k j) ⊤ volume)
    (hpos : ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane), 0 ≤ μ₀ k j x)
    (hmass : ∀ k ≤ N, ∀ j, (∫ x : Plane, μ₀ k j x)=1)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.closedBall (Z t+(Scales.R L k : Plane)) (δ*Scales.R L k) → μ k j t x=0)
    (hCenters : ∀ t ∈ Icc (0 : ℝ) T, ∀ j, centers (μ n) j t ∈
      Metric.closedBall (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hRadius : ∀ t ∈ Icc (0 : ℝ) T, ∀ j,
      ‖centers (μ n) j t-Vortex.centroid (centers (μ n) 0 t) (centers (μ n) 1 t)
        (centers (μ n) 2 t) (centers (μ n) 3 t)‖ ≤ 2*Scales.d q L n)
    (hVariance : ∀ t ∈ Icc (0 : ℝ) T, (∑ j, variance (μ n j t)) ≤ 4*Cvar*(Scales.a q L n)^2)
    (C : Plane) (Uinit θinit : ℝ) (hUinit : |Uinit| ≤ 1/16)
    (hDisk : ∀ i, μ₀ n i =ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (C+Scales.d q L n • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i)) :
    let d := Scales.d q L n
    let τ := Scales.tau q L n
    let S := T/τ
    let ν := SourceNormalizationExteriorC1.components 0 τ d (μ n)
    (∀ s ∈ Icc (0 : ℝ) S, ∀ j, ∀ᵐ x ∂(volume : Measure Plane),
      x ∉ Metric.ball (centers ν j s) r → ν j s x=0) →
    ∀ A U V θ : ℝ → ℝ, ∀ ξ : ℝ → Plane,
    (∀ s ∈ Icc (0 : ℝ) S, |A s-1| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |U s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, |V s| ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, ‖ξ s‖ ≤ 1/16) →
    (∀ s ∈ Icc (0 : ℝ) S, CenteredChart.axesCLM (fun j => centers ν j s)=
      FullChartSmooth.inverseTuple ((A s,U s,V s),(θ s,ξ s))) →
    let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
    let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
    let b:=Scales.ReferenceBox.width q L n
    let UD:=derivWithin U (Icc 0 S) 0
    0<b ∧ ∀ sign:ℝ, (sign=1 ∨ sign=-1) →Uinit=sign*BRef*b →
      HasDerivWithinAt U UD (Icc 0 S) 0 ∧HasDerivWithinAt U UD (Ici 0) 0 ∧
      ((3/2:ℝ)*BRef-CV)*b≤sign*UD ∧0<((3/2:ℝ)*BRef-CV)*b := by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let S:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let CV:=HierarchySourceStableBoundC1.stableConstant Cvar
  let BRef:=HierarchyQuietUnstableFacesC1.referenceConstant Cvar
  let b:=Scales.ReferenceBox.width q L n
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hS:0<S:=div_pos hT hτ
  have hEnd:(0:ℝ)+τ*S=T:=by dsimp only [S];field_simp [hτ.ne'];ring
  have hShape:0≤HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1.le
  have hOffset:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=
    (sq_nonneg _).trans (le_max_right _ _)
  have hCV:0≤CV:=by
    dsimp only [CV,HierarchySourceStableBoundC1.stableConstant]
    exact mul_nonneg hShape (by positivity)
  have hB:0<BRef:=by change 0<CV+1;linarith only [hCV]
  have hb:0<b:=add_pos_of_pos_of_nonneg
    (mul_pos hτ (Real.rpow_pos_of_pos (Scales.h_pos L) _)) (sq_nonneg _)
  have hMarginFace:0<((3/2:ℝ)*BRef-CV)*b:=by
    have hh:0<(3/2:ℝ)*BRef-CV:=by
      change 0<(3/2:ℝ)*(CV+1)-CV
      linarith only [hCV]
    exact mul_pos hh hb
  intro hSupp A U V θ ξ hA hU hV hξ hchart
  let UD:=derivWithin U (Icc 0 S) 0
  have hData:=HierarchySourceStableBoundC1.bound hT hT1 hq hL hScale hδ hδmax hCvar hr hrmax
    hnN hMargin hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hc hμ
    Z hZ hcarrier hCenters hRadius hVariance C Uinit θinit hUinit hDisk
    hSupp A U V θ ξ hA hU hV hξ hchart
  obtain ⟨hU0,_hV0,_hAAC,_hUAC,_hVAC,_hVI,hRate,_⟩:=hData
  have hy:ContDiffOn ℝ 1 (fun s j=>centers ν j s) (Icc 0 S):=by
    apply contDiffOn_pi.mpr
    intro j
    change ContDiffOn ℝ 1 (TransportMoment.centroid
      (fun s=>CanonicalSpatialRescaling.density d 1 (μ n j (time 0 τ s)))) (Icc 0 S)
    exact normalized_centroid_closed_c1 hT hd hτ hS.le hEnd.le
      hflow hΩtr hΩ1 hΩTop (htr n hnN j) (h1 n hnN j) (hTop n hnN j) (hc n hnN j) (hμ n hnN j)
  have hCoord:=coordinates_closed_c1 (fun s j=>centers ν j s) hy A U V θ ξ hA hU hV hchart
  have hUC1:ContDiffOn ℝ 1 U (Icc 0 S):=hCoord.snd.fst
  have hCoeff:ContinuousOn (fun s=>coordinateRate (A s,U s,V s)) (Icc 0 S):=by
    intro s hs
    exact ContinuousAt.comp_continuousWithinAt (f:=fun z:ℝ=>(A z,U z,V z)) (g:=coordinateRate)
      (coordinateRate_smallChart_smooth_pos (A s) (U s) (V s)
        (hA s hs) (hU s hs) (hV s hs)).1.continuousAt (hCoord.continuousOn s hs)
  have hR:|UD-coordinateRate (A 0,U 0,V 0)*U 0|≤CV*b:=by
    apply residual_at_zero hS hUC1 hCoeff
    intro s hs
    have hh:=hRate s hs
    change |deriv A s|+|deriv U s-coordinateRate (A s,U s,V s)*U s|+
      |deriv V s+coordinateRate (A s,U s,V s)*V s|≤CV*b at hh
    linarith only [hh,abs_nonneg (deriv A s),
      abs_nonneg (deriv V s+coordinateRate (A s,U s,V s)*V s)]
  have hZero:(0:ℝ)∈Icc (0:ℝ) S:=⟨le_rfl,hS.le⟩
  have hD:HasDerivWithinAt U UD (Icc 0 S) 0:=
    (hUC1.differentiableOn (by simp) 0 hZero).hasDerivWithinAt
  have hRight:HasDerivWithinAt U UD (Ici 0) 0:=hD.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hS)
  have hLower: (3/2:ℝ)≤coordinateRate (A 0,U 0,V 0):=
    SourceSaddleRateLowerBound.three_halves_le (A 0) (U 0) (V 0)
      (hA 0 hZero) (hU 0 hZero) (hV 0 hZero)
  have hLin:(3/2:ℝ)*(BRef*b)≤coordinateRate (A 0,U 0,V 0)*(BRef*b):=
    mul_le_mul_of_nonneg_right hLower (mul_nonneg hB.le hb.le)
  refine ⟨hb,?_⟩
  intro sign hsign hInitFace
  have hFace:U 0=sign*BRef*b:=hU0.trans hInitFace
  have hOut:((3/2:ℝ)*BRef-CV)*b≤sign*UD:=by
    have hLo:=(abs_le.mp hR).1
    have hHi:=(abs_le.mp hR).2
    rcases hsign with rfl | rfl
    · simp only [one_mul] at hFace ⊢
      rw [hFace] at hLo hLin
      nlinarith only [hLo,hLin]
    · simp only [neg_one_mul] at hFace ⊢
      rw [hFace] at hHi hLin
      nlinarith only [hHi,hLin]
  exact ⟨hD,hRight,hOut,hMarginFace⟩

end EulerLean.Patch.HierarchyQuietInitialUnstableFacesC1
