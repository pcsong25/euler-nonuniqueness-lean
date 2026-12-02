import EulerLean.Patch.CanonicalClusterExteriorReferenceC1
import EulerLean.Patch.CanonicalFourTagCentroidErrorC1

/-!
# Actual translated pair-midpoint perturbations on the original clock

Source PDF41--42, the midpoint row of(5.6). SAME original total/tag
canonical transport and ordinary initial probability data give genuine
centroid derivatives and the actual component approximation error. The
reference is the unchanged CanonicalClusterExteriorReferenceC1 curve,
anchored at the actual arithmetic mean at physical tout; its true jet is
DERIVED internally, not supplied as an exterior-trajectory equation.

At the queried interior physical time one honest WHOLE convex region
contains ALL doubled observer balls AND the actual exterior reference
point. Actual ambient C2 and genuine gradient/Hessian caps hold at EVERY
point. Component-error averaging retains the shared mutual error through
1024*absGamma/ellSelf^3*SUMoriginalVariance, which is appropriate ONLY for
this MIDPOINT row. The external Taylor errors retain H/2 times BOTH
observer variances. Primary convex mean value and exact b_plus/minus=
midpoint plus/minus half-vector give A*(norm(midpoint-reference)+norm(d)/2).

Both actual translated-midpoint derivative witnesses and bounds are
returned with the physical Gamma point-midpoint field. No current
probability, reference ODE, assigned jet/error, covariance equality,
future reference confinement, phase, isolated trajectory, growth law or
clock/density-age reset is input. No endpoint ordinary jet or full5.6/5.7
conclusion is asserted. Gamma is arbitrary real and never divided out.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalFourTagMidpointPerturbationC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open scoped ENNReal Topology

private theorem average_split (u v p q a b z:Plane) :
    (u+v)/2-z-(p+q)/2=
      ((u-(p+a))+(v-(q+b)))/2+((a+b)/2-z) := by
  rw [←add_sub_add_comm,add_add_add_comm p a q b,←add_sub_assoc,←add_div,
    ←sub_sub,sub_add_cancel,sub_div,sub_right_comm]

private theorem remote_average_bound (F:Plane→Plane) (a b c:Plane) {A:ℝ} (hA:0≤A)
    (ha:‖F a-F c‖≤A*‖a-c‖) (hb:‖F b-F c‖≤A*‖b-c‖) :
    ‖(F a+F b)/2-F c‖≤A*(‖(a+b)/2-c‖+‖a-b‖/2) := by
  have he:(F a+F b)/2-F c=((F a-F c)+(F b-F c))/2:=by
    rw [←add_sub_add_comm,sub_div,add_self_div_two]
  have haEq:a-c=((a+b)/2-c)+(a-b)/2:=by
    rw [sub_add_eq_add_sub,←add_div,add_add_sub_cancel,add_self_div_two]
  have hbEq:b-c=((a+b)/2-c)-(a-b)/2:=by
    rw [sub_right_comm,←sub_div,add_sub_sub_cancel,add_self_div_two]
  have hna:‖a-c‖≤‖(a+b)/2-c‖+‖a-b‖/2:=by
    rw [haEq]
    simpa only [norm_div,Complex.norm_ofNat] using norm_add_le ((a+b)/2-c) ((a-b)/2)
  have hnb:‖b-c‖≤‖(a+b)/2-c‖+‖a-b‖/2:=by
    rw [hbEq]
    simpa only [norm_div,Complex.norm_ofNat] using norm_sub_le ((a+b)/2-c) ((a-b)/2)
  rw [he,norm_div]
  norm_num only [Complex.norm_ofNat]
  calc
    _≤(‖F a-F c‖+‖F b-F c‖)/2:=div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _≤(A*‖a-c‖+A*‖b-c‖)/2:=by gcongr
    _≤(A*(‖(a+b)/2-c‖+‖a-b‖/2)+A*(‖(a+b)/2-c‖+‖a-b‖/2))/2:=by gcongr
    _=_:=add_self_div_two _

theorem bound_at {T:ℝ} (hT:0<T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (Γ:ℝ) (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (hpos:∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ i x)
    (hmass:∀i,(∫x:Plane,μ₀ i x)=1)
    {tout:ℝ} (hout:tout∈Icc (0:ℝ) T)
    {t r ell A H:ℝ} (ht:t∈Ioo (0:ℝ) T) (hr:0<r) (hell:0<ell) (hrl:r≤ell/8)
    (hs:∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.ball (centroid (μ i) t) r→μ i t x=0)
    (hsep:∀i j:Fin 4,j≠i→ell≤‖centroid (μ i) t-centroid (μ j) t‖)
    {S:Set Plane} (hS:Convex ℝ S)
    (hObs:∀i:Fin 4,Metric.closedBall (centroid (μ i) t) (2*r)⊆S)
    (hRefMem:CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tout t∈S)
    (hC:∀x∈S,ContDiffAt ℝ 2
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t) x)
    (hA:∀x∈S,‖fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t) x‖≤A)
    (hH:∀x∈S,‖fderiv ℝ (fderiv ℝ
      (ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s)) t)) x‖≤H) :
    let y:=fun s i=>centroid (μ i) s
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tout
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s))
    let v:=fun i=>CorrectedEnergyStatic.variance (μ i t)
    let m₁:=fun s=>GeneralPairs.m₁ (y s)-c s
    let m₂:=fun s=>GeneralPairs.m₂ (y s)-c s
    HasDerivAt c (V t (c t)) t ∧
    HasDerivAt m₁ (deriv m₁ t) t ∧ HasDerivAt m₂ (deriv m₂ t) t ∧
    ‖deriv m₁ t-Γ • (-kernel (GeneralPairs.d₁ (y t))+
      GeneralPairs.midpointCorrection (GeneralPairs.q (y t)) (GeneralPairs.d₁ (y t)) (GeneralPairs.d₂ (y t)))‖≤
        (1024*|Γ|/ell^3)*(∑j,v j)+(H/2)*(v 0+v 2)+
          A*(‖m₁ t‖+‖GeneralPairs.d₁ (y t)‖/2) ∧
    ‖deriv m₂ t-Γ • (-kernel (GeneralPairs.d₂ (y t))+
      GeneralPairs.midpointCorrection (-GeneralPairs.q (y t)) (GeneralPairs.d₂ (y t)) (GeneralPairs.d₁ (y t)))‖≤
        (1024*|Γ|/ell^3)*(∑j,v j)+(H/2)*(v 1+v 3)+
          A*(‖m₂ t‖+‖GeneralPairs.d₂ (y t)‖/2) := by
  dsimp only
  let y:=fun s i=>centroid (μ i) s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tout
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun s=>canonicalVelocity (Ω s))
  let u:=fun i:Fin 4=>deriv (centroid (μ i)) t
  let v:=fun i=>CorrectedEnergyStatic.variance (μ i t)
  let B:ℝ:=(1024*|Γ|/ell^3)*(∑j,v j)
  have hRef:=CanonicalClusterExteriorReferenceC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ hout
  have hcD:HasDerivAt c (V t (c t)) t:=hRef.2.2.2.2.2.2.2.2 t ht
  have hDyn:=CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ
  have hb (i:Fin 4):HasDerivAt (centroid (μ i)) (u i) t:=
    ((hDyn.2.2 t ht).1 i).differentiableAt.hasDerivAt
  have hMD₁:HasDerivAt (fun s=>GeneralPairs.m₁ (y s)-c s) ((u 0+u 2)/2-V t (c t)) t:=by
    simpa only [GeneralPairs.m₁,y,Pi.add_apply,Pi.sub_apply] using! (((hb 0).add (hb 2)).div_const (2:Plane)).sub hcD
  have hMD₂:HasDerivAt (fun s=>GeneralPairs.m₂ (y s)-c s) ((u 1+u 3)/2-V t (c t)) t:=by
    simpa only [GeneralPairs.m₂,y,Pi.add_apply,Pi.sub_apply] using! (((hb 1).add (hb 3)).div_const (2:Plane)).sub hcD
  have hErr:=CanonicalFourTagCentroidErrorC1.bound_at hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀
    htr h1 hTop hc hμ hpos hmass ht hr hell hrl hs hsep
    (fun i x hx=>hC x (hObs i (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.le)))
    (fun i x hx=>hH x (hObs i (by simpa only [Metric.mem_closedBall,dist_eq_norm] using hx.le)))
  have hA0:0≤A:=(norm_nonneg (fderiv ℝ (V t) (c t))).trans (hA (c t) hRefMem)
  have hIn (i:Fin 4):y t i∈S:=hObs i (Metric.mem_closedBall_self (by positivity))
  have hCross (i:Fin 4):‖V t (y t i)-V t (c t)‖≤A*‖y t i-c t‖:=
    hS.norm_image_sub_le_of_norm_fderiv_le (fun x hx=>(hC x hx).differentiableAt (by norm_num)) hA hRefMem (hIn i)
  have hPair (i j:Fin 4):
      ‖(u i+u j)/2-V t (c t)-Γ • ((field (y t) i+field (y t) j)/2)‖≤
        B+(H/2)*(v i+v j)+A*(‖(y t i+y t j)/2-c t‖+‖y t i-y t j‖/2):=by
    rw [←smul_div_assoc,smul_add,average_split (u i) (u j)
      (Γ • field (y t) i) (Γ • field (y t) j) (V t (y t i)) (V t (y t j)) (V t (c t))]
    have hInternal:‖((u i-(Γ • field (y t) i+V t (y t i)))+
        (u j-(Γ • field (y t) j+V t (y t j))))/2‖≤B+(H/2)*(v i+v j):=by
      rw [norm_div]
      norm_num only [Complex.norm_ofNat]
      calc
        _≤(‖u i-(Γ • field (y t) i+V t (y t i))‖+
          ‖u j-(Γ • field (y t) j+V t (y t j))‖)/2:=
            div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
        _≤((B+H*v i)+(B+H*v j))/2:=by
          exact div_le_div_of_nonneg_right (add_le_add (hErr i).2 (hErr j).2) (by norm_num)
        _=_:=by ring
    exact (norm_add_le _ _).trans (add_le_add hInternal
      (remote_average_bound (V t) (y t i) (y t j) (c t) hA0 (hCross i) (hCross j)))
  refine ⟨hcD,hMD₁.differentiableAt.hasDerivAt,hMD₂.differentiableAt.hasDerivAt,?_,?_⟩
  · rw [hMD₁.deriv,←GeneralPairs.m₁_field,GeneralPairs.m₁]
    exact hPair 0 2
  · rw [hMD₂.deriv,←GeneralPairs.m₂_field,GeneralPairs.m₂]
    exact hPair 1 3

end EulerLean.Patch.CanonicalFourTagMidpointPerturbationC1
