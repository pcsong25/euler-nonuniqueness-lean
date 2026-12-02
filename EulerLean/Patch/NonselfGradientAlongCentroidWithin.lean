import EulerLean.Patch.NonselfClosedMaterialRate
import EulerLean.Patch.OffSourceGradientWithinDerivative

/-!
# Original nonself gradient along the actual centroid: closed within jets

Source PDF pp.30--32. SAME canonical-total/tag transport derives the
observed centroid AC and its actual continuous velocity average. ONE
compact active tube per original source is constructed before all closed
queries. The original off-source operator FTC gives each source's
within jet with that derived average, and original DK/D2K rows are
integrable before scalar weights, spatial differentiation and finite sums.
The core permits any continuous geometric reference path Z, without a
reference ODE or derivative. The original canonical-reference result is
retained as a thin corollary of the same proof.
ALL remote indices and THREE companions remain; only the observed core
is omitted. No initial partition is needed for this EXPLICIT nonself sum.
The conclusion is only within the original closed time interval, without
a global endpoint derivative/material Jacobian or joint-time infinity.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.NonselfGradientAlongCentroidWithin
open Set Filter MeasureTheory Euler TransportMoment OffSourceGradientOperatorTransport
open scoped ENNReal Topology

private theorem sum_ftc {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (J:Finset ι) {T:ℝ} (_hT:0≤T) (G R:ι→ℝ→E)
    (hI:∀ j∈J,Integrable (R j) ((volume:Measure ℝ).restrict (Icc 0 T)))
    (hEq:∀ j∈J,∀ t∈Icc (0:ℝ) T,G j t=G j 0+∫ s in 0..t,R j s) :
    ∀ t∈Icc (0:ℝ) T,(∑ j∈J,G j t)=(∑ j∈J,G j 0)+∫ s in 0..t,∑ j∈J,R j s:=by
  intro t ht
  have hIt (j:ι) (hj:j∈J):IntervalIntegrable (R j) volume 0 t:=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((hI j hj).mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
  rw [intervalIntegral.integral_finsetSum hIt,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j hj=>hEq j hj t ht)

theorem with_reference {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (Z : ℝ → Plane) (hZ : ContinuousOn Z (Icc (0 : ℝ) T))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (Z t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (Z t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0)
    (z:Plane) (hz:‖z‖≤r) :
    let a:=fun t=>centroid (μ n i) t+z
    let G:=fun t=>NonselfPhysicalGradientC1.gradient q L N n i ε μ (t,a t)
    let R:=fun t=>NonselfClosedMaterialRate.rate q L N n i ε μ Ω (t,a t)
    ContinuousOn R (Icc 0 T) ∧ Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t∈Icc (0:ℝ) T,G t=G 0+∫ s in 0..t,R s) ∧
      ∀ t∈Icc (0:ℝ) T,
        (∀ k≤N,∀ j:Fin 4,k≠n ∨ j≠i →
          Integrable (fun y:Plane=>((Scales.Gamma q L k*ε j)*μ k j t y) • fderiv ℝ kernel (a t-y)) volume ∧
          Integrable (ExteriorMaterialRate.materialDensity
            (fun y=>(Scales.Gamma q L k*ε j)*μ k j t y) (a t)
            (centroidRate (μ n i) (fun s=>canonicalVelocity (Ω s)) t)
            (canonicalVelocity (Ω t))) volume) ∧
        HasDerivWithinAt G (R t) (Icc 0 T) t ∧ derivWithin G (Icc 0 T) t=R t:=by
  classical
  dsimp only
  let a:=fun t=>centroid (μ n i) t+z
  let w:=centroidRate (μ n i) (fun t=>canonicalVelocity (Ω t))
  let G:=fun t=>NonselfPhysicalGradientC1.gradient q L N n i ε μ (t,a t)
  let R:=fun t=>NonselfClosedMaterialRate.rate q L N n i ε μ Ω (t,a t)
  have hCentroid (j:Fin 4):=CanonicalCentroidC1.centroid_c1 hT hflow hΩtr hΩ1 hΩTop
    (htr n hnN j) (h1 n hnN j) (hc n hnN j) (hμ n hnN j)
  have hb (j:Fin 4):ContinuousOn (centroid (μ n j)) (Icc (0:ℝ) T):=
    (hCentroid j).2.1.continuousOn.mono Icc_subset_uIcc
  have ha:AbsolutelyContinuousOnInterval a 0 T:=
    (hCentroid i).2.1.add
      (contDiff_const:ContDiff ℝ 1 (fun _:ℝ=>z)).contDiffOn.absolutelyContinuousOnInterval
  have hw:ContinuousOn w (Icc 0 T):=(hCentroid i).1
  have hwa:∀ᵐ t ∂((volume:Measure ℝ).restrict (Ioo 0 T)),HasDerivAt a (w t) t:=
    (ae_restrict_mem measurableSet_Ioo).mono (fun t ht=>((hCentroid i).2.2.2.1 t ht).add_const z)
  have hTubes:=NonselfGradientMixedDerivatives.exists_tag_tubes hL hδ hδmax hmargin i hr
    hZ (fun j=>centroid (μ n j)) hb hlocal hsep μ hcarrier hCompCarrier
  choose K hK hgap hTube using hTubes
  have hu0:=TransportedClusterCanonicalRegularity.source_field_inputs (ι:=Unit) hT.le
    (fun _=>(1:ℝ)) (μ:=fun _=>Ω) (μ₀:=fun _=>Ω₀) hflow
    (fun _=>hΩtr) (fun _=>hΩ1) (fun _=>hΩTop)
  have hTotal:ClusterVarianceDynamics.clusterVorticity (fun _:Unit=>(1:ℝ)) (fun _=>Ω)=Ω:=by
    funext t x
    simp [ClusterVarianceDynamics.clusterVorticity,ClusterEnergy.vorticity]
  rw [hTotal] at hu0
  obtain ⟨hu,U,hU,Ao,hAo,Co,hCo,hRange,hspeed,hmod⟩:=hu0
  have hReceiver (t:ℝ) : a t∈Metric.closedBall (centroid (μ n i) t) r:=by
    simpa only [a,Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left] using hz
  have hEach (k:ℕ) (hk:k≤N) (j:Fin 4) (hne:k≠n ∨ j≠i):=
    OffSourceGradientWithinDerivative.properties hT (hK k hk j hne) (hgap k hk j hne) ha
      hflow (htr k hk j) (h1 k hk j) (hc k hk j) (hμ k hk j) hu hU hspeed w hw hwa
      (fun t ht=>hTube k hk j hne t ht (a t) (hReceiver t))
  have hSignedRows (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (j:Fin 4) (hne:k≠n ∨ j≠i) :
      Integrable (fun y:Plane=>((Scales.Gamma q L k*ε j)*μ k j t y) • fderiv ℝ kernel (a t-y)) volume ∧
      Integrable (ExteriorMaterialRate.materialDensity
        (fun y=>(Scales.Gamma q L k*ε j)*μ k j t y) (a t) (w t) (canonicalVelocity (Ω t))) volume:=by
    have hh:=(hEach k hk j hne).2.2.2 t ht
    constructor
    · exact ((hh.1).smul (Scales.Gamma q L k*ε j)).congr
        (Eventually.of_forall fun y=>by simp only [Pi.smul_apply,mul_smul])
    · exact ((hh.2.1).smul (Scales.Gamma q L k*ε j)).congr
        (Eventually.of_forall fun y=>by simp only [Pi.smul_apply,ExteriorMaterialRate.materialDensity,mul_smul])
  let J:Finset ℕ:=(Finset.range (N+1)).erase n
  have hkN (k:ℕ) (hk:k∈J):k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
  have hkn (k:ℕ) (hk:k∈J):k≠n:=(Finset.mem_erase.mp hk).1
  let Gk:=fun k j t=>(Scales.Gamma q L k*ε j) • gradientMoment a (μ k j) t
  let Rk:=fun k j t=>(Scales.Gamma q L k*ε j) • OffSourceGradientWithinDerivative.rate a w (μ k j)
    (fun s=>canonicalVelocity (Ω s)) t
  have hRI (k:ℕ) (hk:k≤N) (j:Fin 4) (hne:k≠n ∨ j≠i):
      Integrable (Rk k j) ((volume:Measure ℝ).restrict (Icc 0 T)):=
    (hEach k hk j hne).2.1.smul (Scales.Gamma q L k*ε j)
  have hREq (k:ℕ) (hk:k≤N) (j:Fin 4) (hne:k≠n ∨ j≠i) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      Gk k j t=Gk k j 0+∫ s in 0..t,Rk k j s:=by
    dsimp only [Gk,Rk]
    rw [(hEach k hk j hne).2.2.1 t ht,smul_add,intervalIntegral.integral_smul]
  let Gsum:=fun t=>(∑ k∈J,∑ j:Fin 4,Gk k j t)+(∑ j∈Finset.univ.erase i,Gk n j t)
  let Rsum:=fun t=>(∑ k∈J,∑ j:Fin 4,Rk k j t)+(∑ j∈Finset.univ.erase i,Rk n j t)
  have hRC:ContinuousOn Rsum (Icc 0 T):=
    (continuousOn_finsetSum _ (fun k hk=>continuousOn_finsetSum _ (fun j _=>
      ((hEach k (hkN k hk) j (Or.inl (hkn k hk))).1.const_smul (Scales.Gamma q L k*ε j))))).add
      (continuousOn_finsetSum _ (fun j hj=>((hEach n hnN j
        (Or.inr (Finset.mem_erase.mp hj).1)).1.const_smul (Scales.Gamma q L n*ε j))))
  have hInnerI (k:ℕ) (hk:k∈J):Integrable (fun t=>∑ j:Fin 4,Rk k j t)
      ((volume:Measure ℝ).restrict (Icc 0 T)):=by
    apply integrable_finsetSum (Finset.univ:Finset (Fin 4)) (f:=fun j t=>Rk k j t)
    intro j _
    exact hRI k (hkN k hk) j (Or.inl (hkn k hk))
  have hRemI:Integrable (fun t=>∑ k∈J,∑ j:Fin 4,Rk k j t) ((volume:Measure ℝ).restrict (Icc 0 T)):=by
    exact integrable_finsetSum J (f:=fun k t=>∑ j:Fin 4,Rk k j t) hInnerI
  have hCompI:Integrable (fun t=>∑ j∈Finset.univ.erase i,Rk n j t) ((volume:Measure ℝ).restrict (Icc 0 T)):=by
    exact integrable_finsetSum (Finset.univ.erase i) (f:=fun j t=>Rk n j t)
      (fun j hj=>hRI n hnN j (Or.inr (Finset.mem_erase.mp hj).1))
  have hInner (k:ℕ) (hk:k∈J):=sum_ftc Finset.univ hT.le (Gk k) (Rk k)
    (fun j _=>hRI k (hkN k hk) j (Or.inl (hkn k hk)))
    (fun j _=>hREq k (hkN k hk) j (Or.inl (hkn k hk)))
  have hOuter:=sum_ftc J hT.le (fun k t=>∑ j:Fin 4,Gk k j t) (fun k t=>∑ j:Fin 4,Rk k j t)
    hInnerI hInner
  have hComp:=sum_ftc (Finset.univ.erase i) hT.le (Gk n) (Rk n)
    (fun j hj=>hRI n hnN j (Or.inr (Finset.mem_erase.mp hj).1))
    (fun j hj=>hREq n hnN j (Or.inr (Finset.mem_erase.mp hj).1))
  have hRsum:Rsum=R:=by
    funext t
    simp only [Rsum,Rk,R,J,NonselfClosedMaterialRate.rate,PhysicalHierarchyGradientC1.materialRate,
      CompanionPhysicalGradientC1.materialRate,OffSourceGradientWithinDerivative.rate,
      ExteriorMaterialRate.materialDensity,mul_smul,integral_smul,w]
  have hSpatial (t:ℝ) (ht:t∈Icc (0:ℝ) T):G t=Gsum t:=by
    have hTag (k:ℕ) (hk:k≤N) (j:Fin 4) (hne:k≠n ∨ j≠i):
        HasFDerivAt (canonicalVelocity (μ k j t)) (gradientMoment a (μ k j) t) (a t):=by
      have hcur:Integrable (μ k j t) volume:=memLp_one_iff_integrable.mp
        (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k hk j)
          (memLp_one_iff_integrable.mpr (h1 k hk j)) t ht).1
      obtain ⟨d,hd,hKd⟩:=OffSourceGradientOperatorRows.exists_uniform_gap (hK k hk j hne) (hgap k hk j hne)
      have hsepTag:∀ᵐ y ∂(volume:Measure Plane),μ k j t y≠0 → d≤‖a t-y‖:=
        (hTube k hk j hne t ht (a t) (hReceiver t)).mono (fun y hy hn=>hKd (a t,y) (hy hn))
      rw [(hEach k hk j hne).2.2.2 t ht |>.2.2.1]
      exact (OffSourceKernelIntegral.hasFDerivAt hcur aemeasurable_id hd hsepTag).2.2.differentiableAt.hasFDerivAt
    exact ((HasFDerivAt.fun_sum (fun k hk=>HasFDerivAt.fun_sum (fun j (_:j∈Finset.univ)=>
      (hTag k (hkN k hk) j (Or.inl (hkn k hk))).const_smul (Scales.Gamma q L k*ε j)))).add
      (HasFDerivAt.fun_sum (fun j hj=>(hTag n hnN j (Or.inr (Finset.mem_erase.mp hj).1)).const_smul
        (Scales.Gamma q L n*ε j)))).fderiv
  have hFTC (t:ℝ) (ht:t∈Icc (0:ℝ) T):G t=G 0+∫ s in 0..t,R s:=by
    have hRemIt:IntervalIntegrable (fun s=>∑ k∈J,∑ j:Fin 4,Rk k j s) volume 0 t:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hRemI.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
    have hCompIt:IntervalIntegrable (fun s=>∑ j∈Finset.univ.erase i,Rk n j s) volume 0 t:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hCompI.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl))
    rw [hSpatial t ht,hSpatial 0 ⟨le_rfl,hT.le⟩,←hRsum]
    dsimp only [Gsum,Rsum]
    rw [hOuter t ht,hComp t ht,intervalIntegral.integral_add hRemIt hCompIt]
    exact add_add_add_comm _ _ _ _
  have hRc:ContinuousOn R (Icc 0 T):=hRsum ▸ hRC
  have hWithin:=ClosedIntervalDerivative.of_integral_eq hT.le hRc hFTC
  refine ⟨hRc,hRc.integrableOn_compact isCompact_Icc,hFTC,?_⟩
  intro t ht
  exact ⟨hSignedRows t ht,hWithin t ht,(hWithin t ht).derivWithin (uniqueDiffOn_Icc hT t ht)⟩

theorem properties {T L δ r s ell : ℝ} (hT : 0 < T) (hL : Real.log 8 ≤ L)
    (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/64) (hmargin : r+s < ell)
    (q : ℝ) (N n : ℕ) (hnN : n ≤ N) (i : Fin 4) (ε : Fin 4 → ℝ)
    (hr : r ≤ δ*Scales.R L n)
    {Ω : ℝ → Plane → ℝ} {Ω₀ : Plane → ℝ} {X Y : ℝ → Plane → Plane}
    (hflow : Flow.IsInvertibleRegularLagrangianFlowOn T (fun t => canonicalVelocity (Ω t)) X Y)
    (hΩtr : Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1 : MemLp Ω₀ 1 volume) (hΩTop : MemLp Ω₀ ⊤ volume)
    (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (μ₀ : ℕ → Fin 4 → Plane → ℝ)
    (htr : ∀ k ≤ N, ∀ j, Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (h1 : ∀ k ≤ N, ∀ j, Integrable (μ₀ k j) volume)
    (hc : ∀ k ≤ N, ∀ j, HasCompactSupport (μ₀ k j))
    (hμ : ∀ k ≤ N, ∀ j, AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume : Measure ℝ).restrict (Icc 0 T)).prod (volume : Measure Plane)))
    (hlocal : ∀ t ∈ Icc (0 : ℝ) T, centroid (μ n i) t ∈ Metric.closedBall
      (TransportedCanonicalReference.reference T Ω t+(Scales.R L n : Plane)) (δ*Scales.R L n))
    (hsep : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ell ≤ ‖centroid (μ n i) t-centroid (μ n j) t‖)
    (hcarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ k ≤ N, ∀ j, ∀ᵐ y ∂(volume : Measure Plane),
      y ∉ Metric.closedBall (TransportedCanonicalReference.reference T Ω t+(Scales.R L k : Plane))
        (δ*Scales.R L k) → μ k j t y=0)
    (hCompCarrier : ∀ t ∈ Icc (0 : ℝ) T, ∀ j ∈ Finset.univ.erase i,
      ∀ᵐ y ∂(volume : Measure Plane), y ∉ Metric.closedBall (centroid (μ n j) t) s → μ n j t y=0)
    (z:Plane) (hz:‖z‖≤r) :
    let a:=fun t=>centroid (μ n i) t+z
    let G:=fun t=>NonselfPhysicalGradientC1.gradient q L N n i ε μ (t,a t)
    let R:=fun t=>NonselfClosedMaterialRate.rate q L N n i ε μ Ω (t,a t)
    ContinuousOn R (Icc 0 T) ∧ Integrable R ((volume:Measure ℝ).restrict (Icc 0 T)) ∧
      (∀ t∈Icc (0:ℝ) T,G t=G 0+∫ s in 0..t,R s) ∧
      ∀ t∈Icc (0:ℝ) T,
        (∀ k≤N,∀ j:Fin 4,k≠n ∨ j≠i →
          Integrable (fun y:Plane=>((Scales.Gamma q L k*ε j)*μ k j t y) • fderiv ℝ kernel (a t-y)) volume ∧
          Integrable (ExteriorMaterialRate.materialDensity
            (fun y=>(Scales.Gamma q L k*ε j)*μ k j t y) (a t)
            (centroidRate (μ n i) (fun s=>canonicalVelocity (Ω s)) t)
            (canonicalVelocity (Ω t))) volume) ∧
        HasDerivWithinAt G (R t) (Icc 0 T) t ∧ derivWithin G (Icc 0 T) t=R t:=by
  have hRef:=TransportedCanonicalReference.bounds (q:=3)
    (M:=(eLpNorm Ω₀ 1 volume).toReal+(eLpNorm Ω₀ 3 volume).toReal)
    hT (by norm_num) hflow hΩtr hΩ1 hΩTop (by simp)
  exact with_reference hT hL hδ hδmax hmargin q N n hnN i ε hr
    hflow hΩtr hΩ1 hΩTop μ μ₀ htr h1 hc hμ
    (TransportedCanonicalReference.reference T Ω) hRef.1.continuous.continuousOn
    hlocal hsep hcarrier hCompCarrier z hz

end EulerLean.Patch.NonselfGradientAlongCentroidWithin
