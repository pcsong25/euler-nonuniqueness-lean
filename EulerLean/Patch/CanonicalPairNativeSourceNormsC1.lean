import EulerLean.Patch.CanonicalPairLiteralRegularityC1
import EulerLean.Patch.CanonicalPairNormalizedNormRegularityC1
import EulerLean.Patch.NeutralPairSourceNorms
import EulerLean.Patch.NeutralPairEnergyTransport

/-!
# Literal native neutral-pair coefficient certificates

Original canonical transports first give BOTH physical/normalized first
integrals and exact actual centroid scaling. The literal native exterior
and receiving centers then identify A/H with the actual normalized
coefficients. Closed receiver continuity gives finite raw spatial norms
BEFORE pointwise real bounds. Genuine native G C1 gives B interior C0,
raw finite norms and ALL independent frozen/receiving bounds. No current
certificate, B L1, endpoint material jet, time infinity or numerical cap
is supplied. The baseline pair gap is honest on the original interval.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalPairNativeSourceNormsC1
open Set Filter MeasureTheory Euler TransportMoment MaterialStreamHessian
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem spatial_fields {E:Type*} [NormedAddCommGroup E]
    {ρ:ℝ} (hρ:0<ρ) (b:Fin 2→Plane) (F:Plane→E)
    (hF:∀i,ContinuousOn F (Metric.closedBall (b i) ρ)) :
    MemLp F ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i) ρ)) ∧
    eLpNorm F ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i) ρ))<⊤ ∧
    ∀i x,x∈Metric.closedBall (b i) ρ→
      ‖F x‖≤(eLpNorm F ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i) ρ))).toReal := by
  have he:=CompactBallEssentialNorm.eLpNorm_top_iUnion_balls_eq hρ hF
  have hFinite:eLpNorm F ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i) ρ))<⊤:=by
    rw [he]
    exact ENNReal.coe_lt_top
  have hC:ContinuousOn F (⋃i,Metric.ball (b i) ρ):=
    ContinuousOn.iUnion_of_isOpen (fun i=>(hF i).mono Metric.ball_subset_closedBall)
      (fun _=>Metric.isOpen_ball)
  refine ⟨⟨hC.aestronglyMeasurable (isOpen_iUnion (fun _=>Metric.isOpen_ball)).measurableSet,hFinite⟩,
    hFinite,?_⟩
  intro i x hx
  rw [he,ENNReal.coe_toReal]
  exact_mod_cast (CompactBallEssentialNorm.nnnorm_le_closedBallNorm (hF i) hx).trans
    (Finset.le_sup (f:=fun j=>CompactBallEssentialNorm.closedBallNorm (b j) ρ F) (Finset.mem_univ i))

private theorem spatial_bounds {rn a:ℝ} (hrn:0<rn)
    (b:Fin 2→ℝ→Plane) (Vn:ℝ→Plane→Plane)
    (hG:∀i,ContinuousOn (fderiv ℝ (Vn a)) (Metric.closedBall (b i a) (3*rn)))
    (hH:∀i,ContinuousOn (fderiv ℝ (fderiv ℝ (Vn a))) (Metric.closedBall (b i a) (3*rn)))
    (hSep:b 0 a-b 1 a≠0):
      MemLp (fderiv ℝ (Vn a)) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn))) ∧
      MemLp (fderiv ℝ (fderiv ℝ (Vn a))) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn))) ∧
      eLpNorm (fderiv ℝ (Vn a)) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn)))<⊤ ∧
      eLpNorm (fderiv ℝ (fderiv ℝ (Vn a))) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn)))<⊤ ∧
      ‖Vn a (b 0 a)-Vn a (b 1 a)‖≤NeutralPairSourceNorms.spatialNorm rn b Vn a*‖b 0 a-b 1 a‖ ∧
      ∀j x,x∈Metric.closedBall (b j a) (2*rn)→
        ‖fderiv ℝ (Vn a) x‖≤NeutralPairSourceNorms.spatialNorm rn b Vn a ∧ ‖fderiv ℝ (fderiv ℝ (Vn a)) x‖≤NeutralPairSourceNorms.hessianNorm rn b Vn a:=by
    have hRad:2*rn≤3*rn:=by
      calc 2*rn≤2*rn+rn:=le_add_of_nonneg_right hrn.le
           _=3*rn:=by ring
    have hCG (i:Fin 2):ContinuousOn (fderiv ℝ (Vn a)) (Metric.closedBall (b i a) (2*rn)):=
      (hG i).mono (Metric.closedBall_subset_closedBall hRad)
    have hCH (i:Fin 2):ContinuousOn (fderiv ℝ (fderiv ℝ (Vn a))) (Metric.closedBall (b i a) (2*rn)):=
      (hH i).mono (Metric.closedBall_subset_closedBall hRad)
    have hNG:=spatial_fields (mul_pos (by norm_num:(0:ℝ)<2) hrn) (fun i=>b i a) (fderiv ℝ (Vn a)) hCG
    have hNH:=spatial_fields (mul_pos (by norm_num:(0:ℝ)<2) hrn) (fun i=>b i a) (fderiv ℝ (fderiv ℝ (Vn a))) hCH
    refine ⟨hNG.1,hNH.1,hNG.2.1,hNH.2.1,?_,?_⟩
    · exact NeutralPairSourceNorms.cross_bound Vn hSep
    · intro j x hx
      exact ⟨(hNG.2.2 j x hx).trans (le_max_left _ _),hNH.2.2 j x hx⟩

private theorem spatial_time {rn a S:ℝ} (hrn:0<rn)
    (b:Fin 2→ℝ→Plane) (Vn:ℝ→Plane→Plane)
    (hG:∀i,ContinuousOn (spatialJacobian (Function.uncurry Vn))
      {p:ℝ×Plane|p.1∈Icc (0:ℝ) S ∧ p.2∈Metric.closedBall (b i p.1) (3*rn)})
    (hH:∀i,ContinuousOn (spatialHessian (Function.uncurry Vn))
      {p:ℝ×Plane|p.1∈Icc (0:ℝ) S ∧ p.2∈Metric.closedBall (b i p.1) (3*rn)})
    (ha:a∈Icc (0:ℝ) S) (hSep:b 0 a-b 1 a≠0):
      MemLp (fderiv ℝ (Vn a)) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn))) ∧
      MemLp (fderiv ℝ (fderiv ℝ (Vn a))) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn))) ∧
      eLpNorm (fderiv ℝ (Vn a)) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn)))<⊤ ∧
      eLpNorm (fderiv ℝ (fderiv ℝ (Vn a))) ⊤ ((volume:Measure Plane).restrict (⋃i,Metric.ball (b i a) (2*rn)))<⊤ ∧
      ‖Vn a (b 0 a)-Vn a (b 1 a)‖≤NeutralPairSourceNorms.spatialNorm rn b Vn a*‖b 0 a-b 1 a‖ ∧
      ∀j x,x∈Metric.closedBall (b j a) (2*rn)→
        ‖fderiv ℝ (Vn a) x‖≤NeutralPairSourceNorms.spatialNorm rn b Vn a ∧ ‖fderiv ℝ (fderiv ℝ (Vn a)) x‖≤NeutralPairSourceNorms.hessianNorm rn b Vn a :=by
  exact spatial_bounds (a:=a) hrn b Vn
    (fun i=>(hG i).comp (continuousOn_const.prodMk continuousOn_id) (fun x hx=>⟨ha,hx⟩))
    (fun i=>(hH i).comp (continuousOn_const.prodMk continuousOn_id) (fun x hx=>⟨ha,hx⟩)) hSep

private theorem spatial_congr {r t:ℝ} {b c:Fin 2→ℝ→Plane} {V W:ℝ→Plane→Plane}
    (hb:∀i,b i t=c i t) (hV:V t=W t):
    NeutralPairSourceNorms.spatialNorm r b V t=NeutralPairSourceNorms.spatialNorm r c W t ∧
    NeutralPairSourceNorms.hessianNorm r b V t=NeutralPairSourceNorms.hessianNorm r c W t:=by
  dsimp only [NeutralPairSourceNorms.spatialNorm,SourceExteriorNormIdentification.spatialNorm,
    NeutralPairSourceNorms.crossRatio,NeutralPairSourceNorms.hessianNorm,
    SourceExteriorNormIdentification.hessianNorm,SourceExteriorNormIdentification.neighborhood,
    spatialJacobian,spatialHessian,Function.uncurry]
  simp only [hV,hb,and_self]

/-- Literal native coefficient conclusions, an OUTPUT of original transport. -/
def Properties (rn S:ℝ) (ν:Fin 2→ℝ→Plane→ℝ) (un:ℝ→Plane→Plane):Prop:=
  let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
  let b:=ClusterCorrectedTransport.centers ν
    let A:=NeutralPairSourceNorms.spatialNorm rn b Vn
    let B:=NeutralPairSourceNorms.materialNorm rn b Vn
    let H:=NeutralPairSourceNorms.hessianNorm rn b Vn
    (∀i,AbsolutelyContinuousOnInterval (b i) 0 S ∧ ContinuousOn (b i) (Icc (0:ℝ) S)) ∧
    ContinuousOn A (Icc (0:ℝ) S) ∧ ContinuousOn H (Icc (0:ℝ) S) ∧ ContinuousOn B (Ioo (0:ℝ) S) ∧
    AEStronglyMeasurable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    AEStronglyMeasurable B ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    AEStronglyMeasurable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable A ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable H ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    Integrable (fun a=>H a^2) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀a:ℝ,0≤A a ∧ 0≤B a ∧ 0≤H a) ∧
    (∀a∈Icc (0:ℝ) S,
      let Nn:=SourceExteriorNormIdentification.neighborhood (2*rn) b a
      MemLp (fderiv ℝ (Vn a)) ⊤ ((volume:Measure Plane).restrict Nn) ∧
      MemLp (fderiv ℝ (fderiv ℝ (Vn a))) ⊤ ((volume:Measure Plane).restrict Nn) ∧
      eLpNorm (fderiv ℝ (Vn a)) ⊤ ((volume:Measure Plane).restrict Nn)<⊤ ∧
      eLpNorm (fderiv ℝ (fderiv ℝ (Vn a))) ⊤ ((volume:Measure Plane).restrict Nn)<⊤ ∧
      ‖Vn a (b 0 a)-Vn a (b 1 a)‖≤A a*‖b 0 a-b 1 a‖ ∧
      ∀j x,x∈Metric.closedBall (b j a) (2*rn)→
        ‖fderiv ℝ (Vn a) x‖≤A a ∧ ‖fderiv ℝ (fderiv ℝ (Vn a)) x‖≤H a) ∧
    ∀a∈Ioo (0:ℝ) S,
      SourceNormReindex.materialRaw (2*rn) NeutralPairCentroidDynamics.strengths b Vn a<⊤ ∧
      (∀i,MemLp (fun x=>materialJacobian (Function.uncurry Vn)
        (NeutralPairEnergyTransport.pointVelocity ν un a i) (a,x)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*rn) b a))) ∧
      ∀i j x,x∈Metric.closedBall (b j a) (2*rn)→
        ‖materialJacobian (Function.uncurry Vn) (NeutralPairEnergyTransport.pointVelocity ν un a i) (a,x)‖≤B a

theorem source_data {T q L δ r s ell ell₀:ℝ} (hT:0<T) (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) (hr:0<r) (hmargin:3*r+s<ell)
    {n N:ℕ} (hnN:n≤N) (hRmax:3*r≤δ*Scales.R L n)
    (ε:Fin 4→ℝ) (P:Finset (Fin 4))
    {Z:ℝ→Plane} (hZ:ContinuousOn Z (Icc (0:ℝ) T))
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
    (hCS:∀k≤N,∀l,HasCompactSupport (μ₀ k l))
    (hμ:∀k≤N,∀l,AEStronglyMeasurable (Function.uncurry (μ k l))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀l,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k l t y=0)
    (hlocal:∀t∈Icc (0:ℝ) T,∀l∈Finset.univ\P,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n l) t) s→μ n l t y=0)
    (hsep:∀t∈Icc (0:ℝ) T,∀j∈P,∀l∈Finset.univ\P,
      ell≤‖centroid (μ n j) t-centroid (μ n l) t‖)
    (e:Fin 2≃P) (hSigns:∀i,ε (e i)=NeutralPairCentroidDynamics.strengths i)
    (hell₀:0<ell₀)
    (hPair:∀t∈Icc (0:ℝ) T,ell₀≤‖centroid (μ n (e 0)) t-centroid (μ n (e 1)) t‖)
    (tin S:ℝ) (htin:0≤tin) (hS:0≤S) (hEnd:tin+Scales.tau q L n*S≤T) :
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let rn:=r/d
    let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    (∀a∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ n (e i) (time tin τ a) x • x) volume ∧
      Integrable (fun y:Plane=>ν i a y • y) volume ∧
      centroid (ν i) a=d⁻¹ • centroid (μ n (e i)) (time tin τ a)) ∧
    Properties rn S ν un := by
  dsimp only [Properties]
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let rn:=r/d
  let ν:=SourceNormalizationExteriorC1.components tin τ d (fun i:Fin 2=>μ n (e i))
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let Vn:=ClusterVarianceDynamics.exteriorField NeutralPairCentroidDynamics.strengths ν un
  let b:=ClusterCorrectedTransport.centers ν
  let A:=NeutralPairSourceNorms.spatialNorm rn b Vn
  let B:=NeutralPairSourceNorms.materialNorm rn b Vn
  let H:=NeutralPairSourceNorms.hessianNorm rn b Vn
  let bp:=fun i:Fin 2=>centroid (μ n (e i))
  let bn:=centers tin τ d bp
  let Fn:=velocity tin τ d (CanonicalPairExteriorMaterialC1.field (Scales.Gamma q L n) ε (μ n) Ω P)
  let Ap:=NeutralPairSourceNorms.spatialNorm rn bn Fn
  let Hp:=NeutralPairSourceNorms.hessianNorm rn bn Fn
  let Sn:={p:ℝ×Plane|p.1∈Ioo (0:ℝ) S}∩(point tin τ d) ⁻¹' CanonicalPairCompanionMaterialC1.domain T (3*r) (μ n) P
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hrn:0<rn:=div_pos hr hd
  have hTime (a:ℝ) (ha:a∈Icc (0:ℝ) S):time tin τ a∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le ha.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left ha.2 hτ.le)).trans hEnd⟩
  have hMom (i:Fin 2):=SourceNormalizedCentroidC1.source_data hT hd hτ hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr n hnN (e i)) (h1 n hnN (e i)) (hTop n hnN (e i))
      (hCS n hnN (e i)) (hμ n hnN (e i))
  have hCenter (a:ℝ) (ha:a∈Icc (0:ℝ) S) (i:Fin 2):b i a=bn i a:=((hMom i).2.2.1 a ha).2.2
  have hFields (a:ℝ) (ha:a∈Icc (0:ℝ) S):Vn a=Fn a:=by
    funext y
    exact (CanonicalPairNormalizedExteriorC1.transported_exterior (τ:=τ) hd (Scales.Gamma_pos q L n) rfl
      tin ε P e hSigns hflow (μ n) (μ₀ n) (fun l _=>htr n hnN l)
      (fun l _=>h1 n hnN l) (fun l _=>hTop n hnN l) a (hTime a ha) y).2.2
  have hAeq (a:ℝ) (ha:a∈Icc (0:ℝ) S):A a=Ap a:=
    (spatial_congr (hCenter a ha) (hFields a ha)).1
  have hHeq (a:ℝ) (ha:a∈Icc (0:ℝ) S):H a=Hp a:=
    (spatial_congr (hCenter a ha) (hFields a ha)).2
  have hReg:=CanonicalPairNormalizedNormRegularityC1.source_data hT hL hδ hδmax hr hmargin hnN hRmax
    ε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
    e hell₀ hPair tin S htin hS hEnd
  have hAC:ContinuousOn A (Icc (0:ℝ) S):=hReg.1.congr (fun a ha=>hAeq a ha)
  have hHC:ContinuousOn H (Icc (0:ℝ) S):=hReg.2.1.congr (fun a ha=>hHeq a ha)
  have hData:=CanonicalPairLiteralRegularityC1.source_data hT hL hδ hδmax hr hmargin hnN hRmax
    ε P hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ hcarrier hlocal hsep
    e hSigns tin S htin hS hEnd
  have hSepN (a:ℝ) (ha:a∈Icc (0:ℝ) S):ell₀/d≤‖b 0 a-b 1 a‖:=by
    rw [hCenter a ha 0,hCenter a ha 1]
    change ell₀/d≤‖d⁻¹ • bp 0 (time tin τ a)-d⁻¹ • bp 1 (time tin τ a)‖
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_left (hPair _ (hTime a ha)) (inv_pos.mpr hd).le
  have hBp:=SourceExteriorMaterialNormC1.properties (mul_pos (by norm_num:(0:ℝ)<2) hrn)
    (div_pos hell₀ hd) NeutralPairCentroidDynamics.strengths (fun i=>(hData.1 i).2)
    (NeutralPairSourceNorms.pair_separation hSepN) hData.2.1
    (fun a ha _=>⟨ha,mem_univ _⟩) hData.2.2.2.1 hData.2.2.2.2.2.1
    (fun a ha i x hx=>hData.2.2.2.2.2.2 a ha i x
      (Metric.closedBall_subset_ball (by
        calc 2*rn<2*rn+rn:=lt_add_of_pos_right _ hrn
             _=3*rn:=by ring) hx))
  have hSpatial (a:ℝ) (ha:a∈Icc (0:ℝ) S):=spatial_time (a:=a) hrn b Vn
    (fun i=>(hData.2.2.1 i).2.1) (fun i=>(hData.2.2.1 i).2.2.1) ha
    (norm_pos_iff.mp ((div_pos hell₀ hd).trans_le (hSepN a ha)))
  have hPoint (a:ℝ) (i:Fin 2):PrescribedExteriorTransport.sourcePointVelocity
      NeutralPairCentroidDynamics.strengths b Vn a i=NeutralPairEnergyTransport.pointVelocity ν un a i:=by
    rw [NeutralPairSourceNorms.sourcePointVelocity_eq]
    rfl
  refine ⟨(fun a ha i=>(hMom i).2.2.1 a ha),hData.1,hAC,hHC,hBp.1,
    hAC.aestronglyMeasurable measurableSet_Icc,hBp.2.1,hHC.aestronglyMeasurable measurableSet_Icc,
    hAC.integrableOn_compact isCompact_Icc,hHC.integrableOn_compact isCompact_Icc,
    (hHC.pow 2).integrableOn_compact isCompact_Icc,?_,hSpatial,?_⟩
  · intro a
    exact NeutralPairSourceNorms.norms_nonneg rn b Vn a
  · intro a ha
    have hp:=hBp.2.2 a ha
    refine ⟨hp.1,?_,?_⟩
    · intro i
      change MemLp (fun x=>materialJacobian (Function.uncurry Vn)
        (NeutralPairEnergyTransport.pointVelocity ν un a i) (a,x)) ⊤
        ((volume:Measure Plane).restrict (SourceExteriorNormIdentification.neighborhood (2*rn) b a))
      rw [←hPoint a i]
      exact hp.2.2.2.1 i
    · intro i j x hx
      change ‖materialJacobian (Function.uncurry Vn)
        (NeutralPairEnergyTransport.pointVelocity ν un a i) (a,x)‖≤B a
      rw [←hPoint a i]
      exact hp.2.2.2.2 i j x hx

end EulerLean.Patch.CanonicalPairNativeSourceNormsC1
