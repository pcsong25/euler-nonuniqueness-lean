import EulerLean.Patch.CanonicalPairExteriorSpatialBoundsC1
import EulerLean.Patch.HierarchyOutgoingPairMacroRegionC1

/-!
# Actual outgoing pair spatial caps on the derived whole convex region

Source PDF25,31--32,41--42. The SAME original canonical total/tag
transports, initial partition/probabilities and current macrocarriers
derive actual weighted first moments and centroid localization FIRST.
The raw configuration is d_n^-1 times the actual physical centroids;
there is no moving translation or new normalization of the densities.

Outgoing pair guards and actual centered closed cores derive the ENTIRE
physical midpoint ball, its convexity, all receiving inclusions and true
active companion gaps. Its macro inclusion follows from2d_n<=delta R_n.
Only afterward does the actual full-pair spatial theorem give the literal
TOTAL-minus-PAIR field identity, original kernel integrability, genuine
ambient first/second derivatives, whole-region MVT quotient and raw
finite norms BEFORE toReal. No region/gap/field/norm certificate is input.

This is a closed-time query result. There is no time/material derivative,
cost integral, concentration, nonexit or additional scale choice.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyOutgoingPairSpatialBoundsC1
open Set Filter MeasureTheory Euler Vortex ConfigurationField GeneralPairs
open SourceOutgoingWholePairGeometry
open scoped Topology ENNReal

private theorem midpoint_scale {d:ℝ} (hd:d≠0) (b:Configuration)
    (P:Finset (Fin 4)) :
    d • pairMidpoint (fun j=>d⁻¹ • b j) P=pairMidpoint b P:=by
  have hMid (i j:Fin 4):d • ((d⁻¹ • b i+d⁻¹ • b j)/2)=(b i+b j)/2:=by
    rw [←smul_div_assoc,smul_add]
    simp only [smul_smul,mul_inv_cancel₀ hd,one_smul]
  by_cases he:P={0,2}
  · simpa only [pairMidpoint,if_pos he,m₁] using hMid 0 2
  · simpa only [pairMidpoint,if_neg he,m₂] using hMid 1 3

theorem at_time {T q L δ D r:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0<δ) (hδmax:δ≤1/64)
    (hr:0<r) (hrmax:r≤1/4) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀l,|ε l|=1) (P:Finset (Fin 4))
    (hP:P={0,2}∨P={1,3}) (e:Fin 2→P)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀l,Flow.ExactTransportOn T (μ k l) (μ₀ k l) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀l,MemLp (μ₀ k l) 1 volume)
    (hTop:∀k≤N,∀l,MemLp (μ₀ k l) ⊤ volume)
    (hpos:∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k l y)
    (hmass:∀k≤N,∀l,(∫y:Plane,μ₀ k l y)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z:Plane)
    (hcarrier:∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k l t y=0)
    (hCore:∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (TransportMoment.centroid (μ n l) t) (Scales.d q L n*r)→μ n l t y=0)
    (hMargin:2*Scales.d q L n≤δ*Scales.R L n) :
    let d:=Scales.d q L n
    let BN:Configuration:=fun j=>d⁻¹ • TransportMoment.centroid (μ n j) t
    ∀(_hD:4≤D) (_hQ:D≤‖GeneralPairs.q BN‖)
      (_hFirst:‖d₁ BN‖≤2) (_hSecond:‖d₂ BN‖≤2),
    let Γ:=Scales.Gamma q L n
    let ell:=d*(D/4)
    let b:Fin 2→ℝ→Plane:=fun j s=>TransportMoment.centroid (μ n (e j).val) s
    let S:=Metric.closedBall (pairMidpoint (fun j=>TransportMoment.centroid (μ n j) t) P) (d*(1+2*r))
    let F:=CanonicalPairExteriorMaterialC1.field Γ ε (μ n) Ω P
    let A:=2*Γ/ell^2+64*Scales.h L^Scales.beta q
    let H:=4*Γ/ell^3+HierarchyRemoteClockCapsC1.hessianCap q L n
    let B:=SourceExteriorNormIdentification.neighborhood (2*(d*r)) b t
    let Araw:=eLpNorm (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict B)
    let Hraw:=eLpNorm (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict B)
    (∀j,Integrable (fun y:Plane=>μ n j t y • y) volume ∧
      TransportMoment.centroid (μ n j) t∈Metric.closedBall (Z+(Scales.R L n:Plane)) (δ*Scales.R L n)) ∧
    Convex ℝ S ∧ S⊆Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n) ∧
    (∀j∈P,Metric.closedBall (TransportMoment.centroid (μ n j) t) (2*(d*r))⊆S) ∧
    (∀j,Metric.closedBall (b j t) (2*(d*r))⊆S) ∧
    (∀i∈P,∀l∈Finset.univ\P,∀x∈S,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
      ell≤‖x-y‖ ∧ ‖TransportMoment.centroid (μ n i) t-y‖≤4*‖x-y‖) ∧
    (∀z:Plane,
      (∀k≤N,∀l,Integrable (fun y:Plane=>μ k l t y • kernel (z-y)) volume) ∧
      Integrable (fun y:Plane=>(∑l∈P,(Γ*ε l)*μ n l t y) • kernel (z-y)) volume ∧
      F t z=HierarchyExteriorFiniteGradient.field q L N n ε (fun k l=>μ k l t) z+
        CanonicalPairCompanionMaterialC1.field Γ ε (μ n) P t z) ∧
    (∀x∈S,ContDiffAt ℝ 2 (F t) x ∧ HasFDerivAt (F t) (fderiv ℝ (F t) x) x ∧
      HasFDerivAt (fderiv ℝ (F t)) (fderiv ℝ (fderiv ℝ (F t)) x) x ∧
      ‖fderiv ℝ (F t) x‖≤A ∧ ‖fderiv ℝ (fderiv ℝ (F t)) x‖≤H) ∧
    (∀x∈S,∀y∈S,‖F t x-F t y‖≤A*‖x-y‖) ∧
    MemLp (fderiv ℝ (F t)) ⊤ ((volume:Measure Plane).restrict B) ∧
    MemLp (fderiv ℝ (fderiv ℝ (F t))) ⊤ ((volume:Measure Plane).restrict B) ∧
    Araw<⊤ ∧ Hraw<⊤ ∧ Araw≤ENNReal.ofReal A ∧ Hraw≤ENNReal.ofReal H ∧
    Araw.toReal≤A ∧ Hraw.toReal≤H ∧
    NeutralPairSourceNorms.spatialNorm (d*r) b F t≤A ∧
      NeutralPairSourceNorms.hessianNorm (d*r) b F t≤H := by
  dsimp only
  intro hD hQ hFirst hSecond
  let d:=Scales.d q L n
  let BN:Configuration:=fun j=>d⁻¹ • TransportMoment.centroid (μ n j) t
  let b:Fin 2→ℝ→Plane:=fun j s=>TransportMoment.centroid (μ n (e j).val) s
  let S:=Metric.closedBall (pairMidpoint (fun j=>TransportMoment.centroid (μ n j) t) P) (d*(1+2*r))
  have hd:0<d:=Scales.d_pos q L n
  have hMacro:=HierarchyOutgoingPairMacroRegionC1.at_time hflow (μ n) (μ₀ n) (htr n hnN)
    (h1 n hnN) (hTop n hnN) (hpos n hnN) (hmass n hnN) t ht Z hδ.le hrmax hMargin
    (hcarrier n hnN) P hP
  have hCenter (j:Fin 4):d • BN j=TransportMoment.centroid (μ n j) t:=smul_inv_smul₀ hd.ne' _
  have hMid:d • pairMidpoint BN P=pairMidpoint (fun j=>TransportMoment.centroid (μ n j) t) P:=
    midpoint_scale hd.ne' _ P
  have hGeometry:Convex ℝ S ∧
      (∀j∈P,Metric.closedBall (TransportMoment.centroid (μ n j) t) (2*(d*r))⊆S) ∧
      ∀i∈P,∀l∈Finset.univ\P,∀x∈S,∀y∈Metric.closedBall (TransportMoment.centroid (μ n l) t) (d*r),
        d*(D/4)≤‖x-y‖ ∧ ‖TransportMoment.centroid (μ n i) t-y‖≤4*‖x-y‖:=by
    simpa only [zero_add,hCenter,hMid] using
      scaled_regions BN hd hD hQ hFirst hSecond hr hrmax (0:Plane) P hP
  have hActive:∀i∈P,∀l∈Finset.univ\P,∀x∈S,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→
      d*(D/4)≤‖x-y‖ ∧ ‖TransportMoment.centroid (μ n i) t-y‖≤4*‖x-y‖:=by
    intro i hi l hl x hx
    filter_upwards [hCore l] with y hy hn
    have hyB:y∈Metric.closedBall (TransportMoment.centroid (μ n l) t) (d*r):=by
      by_contra hnB
      exact hn (hy hnB)
    exact hGeometry.2.2 i hi l hl x hx y hyB
  have hgap:∀x∈S,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),μ n l t y≠0→d*(D/4)≤‖x-y‖:=by
    intro x hx l hl
    exact (hActive (e 0).val (e 0).property l hl x hx).mono (fun y hy hn=>(hy hn).1)
  have hTube (j:Fin 2):Metric.closedBall (b j t) (2*(d*r))⊆S:=
    hGeometry.2.1 (e j).val (e j).property
  have hell:0<d*(D/4):=mul_pos hd (div_pos (lt_of_lt_of_le (by norm_num) hD) (by norm_num))
  have hData:=CanonicalPairExteriorSpatialBoundsC1.at_time hq hL hScale hδ hδmax hell
    (mul_pos hd hr) hnN ε hε P hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass
    t ht Z hcarrier S hGeometry.1 hMacro.2.2 hgap b hTube
  have hCard:((Finset.univ\P).card:ℝ)=2:=by
    have hn:(Finset.univ\P).card=2:=by rcases hP with rfl|rfl <;> decide
    exact_mod_cast hn
  refine ⟨hMacro.1,hGeometry.1,hMacro.2.2,hGeometry.2.1,hTube,hActive,?_⟩
  simpa only [hCard,show (2:ℝ)*(2*Scales.Gamma q L n)=4*Scales.Gamma q L n by ring] using hData

end EulerLean.Patch.HierarchyOutgoingPairSpatialBoundsC1
