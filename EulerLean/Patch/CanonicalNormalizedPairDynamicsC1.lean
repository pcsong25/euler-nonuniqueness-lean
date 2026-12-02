import EulerLean.Patch.CanonicalClusterExteriorReferenceC1
import EulerLean.Patch.SourceNormalizedCentroidC1
import EulerLean.Patch.SourceNormalizationExteriorC1

/-!
# Actual elapsed neutral-pair coordinates on the original source clock

Source PDF23--24,41--42. Original x=d*y, t=tin+tau*s and tau=d^2/Gamma
are retained. The actual normalized density centroids are RAW: only the
pair MIDPOINT coordinates subtract the actual whole-cluster exterior
reference anchored at the physical arithmetic mean at tin. Both genuine
first moments precede the density-centroid identities and true jets.
No current geometry, chosen pair ODE, error law or isolated orbit is input.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.CanonicalNormalizedPairDynamicsC1
open Set Filter MeasureTheory Euler TransportMoment Vortex ConfigurationField
open SourceNormalizationJetsC1
open scoped ENNReal Topology

private theorem field_dilation (d : ℝ) (b : Configuration) (i : Fin 4) :
    field (fun j=>d⁻¹ • b j) i=d • field b i := by
  classical
  simp only [field,←smul_sub]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji:j=i
  · simp only [if_pos hji,smul_zero]
  · simp only [if_neg hji]
    have hk:kernel (d⁻¹ • (b i-b j))=d • kernel (b i-b j):=by
      simpa only [Complex.real_smul,inv_inv] using kernel_real_dilation d⁻¹ (b i-b j)
    rw [hk,smul_comm]

private theorem clock_ac {T τ S tin : ℝ} (hT:0<T) (hτ:0<τ) (hS:0≤S)
    (htin:0≤tin) (hEnd:tin+τ*S≤T) {c:ℝ→Plane}
    (hc:AbsolutelyContinuousOnInterval c 0 T) :
    AbsolutelyContinuousOnInterval (fun s=>c (time tin τ s)) 0 S := by
  have hab:tin≤tin+τ*S:=le_add_of_nonneg_right (mul_nonneg hτ.le hS)
  have hPrefix:=hc.mono (show uIcc tin (tin+τ*S) ⊆ uIcc (0:ℝ) T by
    rw [uIcc_of_le hab,uIcc_of_le hT.le]
    exact Icc_subset_Icc htin hEnd)
  have hShift:AbsolutelyContinuousOnInterval (fun u=>c (tin+u)) 0 (τ*S):=by
    apply Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add
    simpa only [add_zero] using hPrefix
  exact ACTimeScaling.precomp_positive_mul (f:=fun u=>c (tin+u)) (a:=0) (b:=S) hτ
    (by simpa only [mul_zero] using hShift)

theorem source_data {T d Γ τ S tin : ℝ} (hT:0<T) (hd:0<d) (hΓ:0<Γ)
    (hτ:τ=d^2/Γ) (hS:0≤S) (htin:0≤tin) (hEnd:tin+τ*S≤T)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (hΩ1:MemLp Ω₀ 1 volume) (hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 4→Plane→ℝ)
    (htr:∀i,Flow.ExactTransportOn T (μ i) (μ₀ i) X)
    (h1:∀i,MemLp (μ₀ i) 1 volume) (hTop:∀i,MemLp (μ₀ i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ₀ i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane))) :
    let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t))
    let E:=fun t i=>ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i+
      (∫x:Plane,μ i t x • V t x)
    let ν:=SourceNormalizationExteriorC1.components tin τ d μ
    let y:=fun s i=>TransportMoment.centroid (ν i) s
    let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
    let cn:=fun s=>d⁻¹ • c (time tin τ s)
    let m₁:=fun s=>GeneralPairs.m₁ (y s)-cn s
    let m₂:=fun s=>GeneralPairs.m₂ (y s)-cn s
    (∀s∈Icc (0:ℝ) S,∀i,
      Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun z:Plane=>ν i s z • z) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ i) (time tin τ s)) ∧
    cn 0=d⁻¹ • SourceMeanCenter.center μ tin ∧
    (∀i,AbsolutelyContinuousOnInterval (fun s=>y s i) 0 S ∧
      ContDiffOn ℝ 1 (fun s=>y s i) (Ioo 0 S)) ∧
    (∀f∈({(fun s=>GeneralPairs.d₁ (y s)),(fun s=>GeneralPairs.d₂ (y s)),m₁,m₂}:Set (ℝ→Plane)),
      AbsolutelyContinuousOnInterval f 0 S ∧ ContDiffOn ℝ 1 f (Ioo 0 S)) ∧
    ∀s∈Ioo (0:ℝ) S,
      HasDerivAt (fun u=>GeneralPairs.d₁ (y u))
        (GeneralPairs.vectorRate (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))+
          (τ/d) • (E (time tin τ s) 0-E (time tin τ s) 2)) s ∧
      HasDerivAt (fun u=>GeneralPairs.d₂ (y u))
        (GeneralPairs.vectorRate (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))+
          (τ/d) • (E (time tin τ s) 1-E (time tin τ s) 3)) s ∧
      HasDerivAt m₁
        (-kernel (GeneralPairs.d₁ (y s))+
          GeneralPairs.midpointCorrection (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))+
          (τ/d) • ((E (time tin τ s) 0+E (time tin τ s) 2)/2-V (time tin τ s) (c (time tin τ s)))) s ∧
      HasDerivAt m₂
        (-kernel (GeneralPairs.d₂ (y s))+
          GeneralPairs.midpointCorrection (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))+
          (τ/d) • ((E (time tin τ s) 1+E (time tin τ s) 3)/2-V (time tin τ s) (c (time tin τ s)))) s := by
  dsimp only
  let V:=ClusterVarianceDynamics.exteriorField (fun j=>Γ*strength j) μ (fun t=>canonicalVelocity (Ω t))
  let E:=fun t i=>ClusterImpulse.internalError (fun j=>Γ*strength j) (fun j=>μ j t) i+
    (∫x:Plane,μ i t x • V t x)
  let ν:=SourceNormalizationExteriorC1.components tin τ d μ
  let y:=fun s i=>TransportMoment.centroid (ν i) s
  let c:=CanonicalClusterExteriorReferenceC1.reference T Ω Γ μ tin
  let cn:=fun s=>d⁻¹ • c (time tin τ s)
  let m₁:=fun s=>GeneralPairs.m₁ (y s)-cn s
  let m₂:=fun s=>GeneralPairs.m₂ (y s)-cn s
  have htau:0<τ:=by rw [hτ];exact div_pos (sq_pos_of_pos hd) hΓ
  have hTime (s:ℝ) (hs:s∈Icc (0:ℝ) S):time tin τ s∈Icc (0:ℝ) T:=by
    dsimp only [time]
    exact ⟨add_nonneg htin (mul_nonneg htau.le hs.1),by linarith only [mul_le_mul_of_nonneg_left hs.2 htau.le,hEnd]⟩
  have hOpen (s:ℝ) (hs:s∈Ioo (0:ℝ) S):time tin τ s∈Ioo (0:ℝ) T:=by
    have hl:=mul_pos htau hs.1
    have hu:=mul_lt_mul_of_pos_left hs.2 htau
    constructor <;> dsimp only [time] <;> linarith only [hl,hu,htin,hEnd]
  have hn (i:Fin 4):=SourceNormalizedCentroidC1.source_data hT hd htau hS htin hEnd
    hflow hΩtr hΩ1 hΩTop (htr i) (h1 i) (hTop i) (hc i) (hμ i)
  have hMom (s:ℝ) (hs:s∈Icc (0:ℝ) S) (i:Fin 4):
      Integrable (fun x:Plane=>μ i (time tin τ s) x • x) volume ∧
      Integrable (fun z:Plane=>ν i s z • z) volume ∧
      y s i=d⁻¹ • TransportMoment.centroid (μ i) (time tin τ s):=(hn i).2.2.1 s hs
  have hDyn:=CanonicalFourTagPairDynamicsC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ
  have hRef:=CanonicalClusterExteriorReferenceC1.source_data hT hflow hΩtr hΩ1 hΩTop Γ μ μ₀ htr h1 hTop hc hμ
    (show tin∈Icc (0:ℝ) T from ⟨htin,by linarith only [hEnd,mul_nonneg htau.le hS]⟩)
  rcases hRef with ⟨_,_,_,_,hAnchor,hCAC,_,hCC1,hCD⟩
  have hCnAC:AbsolutelyContinuousOnInterval cn 0 S:=(clock_ac hT htau hS htin hEnd hCAC).const_smul d⁻¹
  have hClockC1:ContDiff ℝ 1 (time tin τ):=by unfold time;fun_prop
  have hCnC1:ContDiffOn ℝ 1 cn (Ioo 0 S):=
    (hCC1.comp hClockC1.contDiffOn hOpen).const_smul d⁻¹
  have hCnD (s:ℝ) (hs:s∈Ioo (0:ℝ) S):HasDerivAt cn
      ((τ/d) • V (time tin τ s) (c (time tin τ s))) s:=by
    have hh:=((hCD _ (hOpen s hs)).scomp s (((hasDerivAt_id s).const_mul τ).const_add tin)).const_smul d⁻¹
    simpa only [Function.comp_def,time,smul_smul,mul_one,div_eq_mul_inv,mul_comm] using! hh
  have hYD (s:ℝ) (hs:s∈Ioo (0:ℝ) S) (i:Fin 4):HasDerivAt (fun u=>y u i)
      (field (y s) i+(τ/d) • E (time tin τ s) i) s:=by
    have hRate:centroidRate (μ i) (fun t=>canonicalVelocity (Ω t)) (time tin τ s)=
        Γ • field (fun j=>TransportMoment.centroid (μ j) (time tin τ s)) i+E (time tin τ s) i:=
      (hDyn.2.1 _ (Ioo_subset_Icc_self (hOpen s hs)) i).2.2.2
    have hScale:field (y s) i=d • field (fun j=>TransportMoment.centroid (μ j) (time tin τ s)) i:=by
      rw [show y s=(fun j=>d⁻¹ • TransportMoment.centroid (μ j) (time tin τ s)) by funext j;exact (hMom s (Ioo_subset_Icc_self hs) j).2.2]
      exact field_dilation d _ i
    have hcirc:(τ/d)*Γ=d:=by rw [hτ];field_simp
    have hh:=(hn i).2.2.2 s hs
    rw [hRate,smul_add,smul_smul,hcirc,←hScale] at hh
    exact hh
  have hyAC (i:Fin 4):AbsolutelyContinuousOnInterval (fun s=>y s i) 0 S:=(hn i).1
  have hyC1 (i:Fin 4):ContDiffOn ℝ 1 (fun s=>y s i) (Ioo 0 S):=(hn i).2.1
  have hmAC (i j:Fin 4):AbsolutelyContinuousOnInterval (fun s=>(y s i+y s j)/2-cn s) 0 S:=by
    have hh:=((hyAC i).add (hyAC j)).const_smul (1/2:ℝ)
    have he:(fun s=>(1/2:ℝ) • (y s i+y s j))=(fun s=>(y s i+y s j)/2):=by
      funext s;simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat];ring
    change AbsolutelyContinuousOnInterval (fun s=>(1/2:ℝ) • (y s i+y s j)) 0 S at hh
    rw [he] at hh
    exact hh.sub hCnAC
  have hmC1 (i j:Fin 4):ContDiffOn ℝ 1 (fun s=>(y s i+y s j)/2-cn s) (Ioo 0 S):=
    (((hyC1 i).add (hyC1 j)).div_const (2:Plane)).sub hCnC1
  refine ⟨hMom,?_,fun i=>⟨hyAC i,hyC1 i⟩,?_,?_⟩
  · change d⁻¹ • c (tin+τ*0)=_
    simpa only [mul_zero,add_zero] using congrArg (fun x:Plane=>d⁻¹ • x) hAnchor
  · intro f hf
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · exact ⟨(hyAC 0).sub (hyAC 2),(hyC1 0).sub (hyC1 2)⟩
    · exact ⟨(hyAC 1).sub (hyAC 3),(hyC1 1).sub (hyC1 3)⟩
    · exact ⟨hmAC 0 2,hmC1 0 2⟩
    · exact ⟨hmAC 1 3,hmC1 1 3⟩
  · intro s hs
    refine ⟨?_,?_,?_,?_⟩
    · have hh:=(hYD s hs 0).sub (hYD s hs 2)
      have he:(field (y s) 0+(τ/d) • E (time tin τ s) 0)-(field (y s) 2+(τ/d) • E (time tin τ s) 2)=
          GeneralPairs.vectorRate (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))+
          (τ/d) • (E (time tin τ s) 0-E (time tin τ s) 2):=by
        rw [←GeneralPairs.d₁_field]
        simp only [GeneralPairs.d₁,smul_sub];module
      exact hh.congr_deriv he
    · have hh:=(hYD s hs 1).sub (hYD s hs 3)
      have he:(field (y s) 1+(τ/d) • E (time tin τ s) 1)-(field (y s) 3+(τ/d) • E (time tin τ s) 3)=
          GeneralPairs.vectorRate (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))+
          (τ/d) • (E (time tin τ s) 1-E (time tin τ s) 3):=by
        rw [←GeneralPairs.d₂_field]
        simp only [GeneralPairs.d₂,smul_sub];module
      exact hh.congr_deriv he
    · have hh:=(((hYD s hs 0).add (hYD s hs 2)).div_const (2:Plane)).sub (hCnD s hs)
      have he:((field (y s) 0+(τ/d) • E (time tin τ s) 0)+(field (y s) 2+(τ/d) • E (time tin τ s) 2))/2-
          (τ/d) • V (time tin τ s) (c (time tin τ s))=
          -kernel (GeneralPairs.d₁ (y s))+
          GeneralPairs.midpointCorrection (GeneralPairs.q (y s)) (GeneralPairs.d₁ (y s)) (GeneralPairs.d₂ (y s))+
          (τ/d) • ((E (time tin τ s) 0+E (time tin τ s) 2)/2-V (time tin τ s) (c (time tin τ s))):=by
        rw [←GeneralPairs.m₁_field]
        simp only [GeneralPairs.m₁,Complex.real_smul];ring
      exact hh.congr_deriv he
    · have hh:=(((hYD s hs 1).add (hYD s hs 3)).div_const (2:Plane)).sub (hCnD s hs)
      have he:((field (y s) 1+(τ/d) • E (time tin τ s) 1)+(field (y s) 3+(τ/d) • E (time tin τ s) 3))/2-
          (τ/d) • V (time tin τ s) (c (time tin τ s))=
          -kernel (GeneralPairs.d₂ (y s))+
          GeneralPairs.midpointCorrection (-GeneralPairs.q (y s)) (GeneralPairs.d₂ (y s)) (GeneralPairs.d₁ (y s))+
          (τ/d) • ((E (time tin τ s) 1+E (time tin τ s) 3)/2-V (time tin τ s) (c (time tin τ s))):=by
        rw [←GeneralPairs.m₂_field]
        simp only [GeneralPairs.m₂,Complex.real_smul];ring
      exact hh.congr_deriv he

end EulerLean.Patch.CanonicalNormalizedPairDynamicsC1
