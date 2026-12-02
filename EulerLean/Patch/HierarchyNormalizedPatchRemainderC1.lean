import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.SourceCentroidRateScaling

/-! Exact normalization of the WHOLE actual patch remainder, source23/53--54.
The physical remainder below is explicitly the genuine centroid derivative
minus the full remote-plus-point row. The interior clause of physical
PointRemainderData identifies this with its integral-defined remainder;
that later application is not a definitional equality asserted here.
Original transport derives actual moments and both genuine jets first.
Any event age is allowed when its physical time lies in the original
open slab; no event-positive jet is extrapolated to negative ages. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyNormalizedPatchRemainderC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport
open SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem identity_at {H q L tin s:ℝ} (hH:0<H) {n N:ℕ} (hn:n≤N)
    (ε:Fin 4→ℝ)
    {Ω:ℝ→Plane→ℝ} {Ω0:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn H Ω Ω0 X) (hΩ1:MemLp Ω0 1 volume) (hΩTop:MemLp Ω0 ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn H (μ k i) (μ0 k i) X)
    (hInit:Ω0=ᵐ[volume] HierarchyVelocitySplitting.density q L N ε μ0)
    (h1:∀k≤N,∀i,MemLp (μ0 k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ0 k i) ⊤ volume)
    (hc:∀i,HasCompactSupport (μ0 n i))
    (hμ:∀i,AEStronglyMeasurable (Function.uncurry (μ n i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane)))
    (ht:time tin (Scales.tau q L n) s∈Ioo (0:ℝ) H):
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let t:=time tin τ s
    let u:=fun t=>canonicalVelocity (Ω t)
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d u
    let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
    let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k i=>μ k i t)
    (∀y,Vn s y=velocity tin τ d V s y) ∧
    ∀i:Fin 4,
      Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun y:Plane=>ν i s y • y) volume ∧
      centers ν i s=d⁻¹ • centers (μ n) i t ∧
      Integrable (fun x:Plane=>μ n i t x • u t x) volume ∧
      Integrable (fun y:Plane=>ν i s y • un s y) volume ∧
      HasDerivAt (centroid (μ n i)) (centroidRate (μ n i) u t) t ∧
      HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s ∧
      centroidRate (ν i) un s=(τ/d) • centroidRate (μ n i) u t ∧
      deriv (centroid (ν i)) s-
        PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i=
      (τ/d) • (deriv (centroid (μ n i)) t-V t (centers (μ n) i t)-
        ∑l∈Finset.univ.erase i,(Scales.Gamma q L n*ε l) •
          kernel (centers (μ n) i t-centers (μ n) l t)):=by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let t:=time tin τ s
  let u:=fun t=>canonicalVelocity (Ω t)
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let ν0:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let un:=velocity tin τ d u
  let Vn:=ClusterVarianceDynamics.exteriorField ε ν un
  let V:=fun t=>HierarchyExteriorFiniteGradient.field q L N n ε (fun k i=>μ k i t)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hShift (z:ℝ):time 0 τ (z+tin/τ)=time tin τ z:=by
    simp only [time,zero_add,mul_add,mul_div_cancel₀ _ hτ.ne',add_comm]
  have hs0:s+tin/τ∈Ioo (0:ℝ) (H/τ):=by
    have he:s+tin/τ=t/τ:=by
      dsimp only [t,time]
      rw [add_div,mul_div_cancel_left₀ _ hτ.ne',add_comm]
    rw [he]
    exact ⟨div_pos ht.1 hτ,(div_lt_div_iff_of_pos_right hτ).mpr ht.2⟩
  have hZero (i:Fin 4):=SourceCentroidRateScaling.source_data hH hd hτ
    (div_nonneg hH.le hτ.le) (tin:=0) (by norm_num) (by rw [zero_add,mul_div_cancel₀ _ hτ.ne'])
    hflow hΩtr hΩ1 hΩTop (htr n hn i) (h1 n hn i) (hTop n hn i) (hc i) (hμ i)
  have hFirst (i:Fin 4):=
    (SourceNormalizedCentroidC1.source_data hH hd hτ (div_nonneg hH.le hτ.le)
      (tin:=0) (by norm_num) (by rw [zero_add,mul_div_cancel₀ _ hτ.ne'])
      hflow hΩtr hΩ1 hΩTop (htr n hn i) (h1 n hn i) (hTop n hn i) (hc i) (hμ i)).2.2.1
      (s+tin/τ) (Ioo_subset_Icc_self hs0)
  have hMom (i:Fin 4):Integrable (fun x:Plane=>μ n i t x • x) volume ∧
      Integrable (fun y:Plane=>ν i s y • y) volume ∧
      centers ν i s=d⁻¹ • centers (μ n) i t:=by
    simpa only [hShift,t,ν,SourceNormalizationExteriorC1.components,
      ClusterCorrectedTransport.centers,CorrectedEnergyStatic.center,centroid] using hFirst i
  have hExt (y:Plane):Vn s y=velocity tin τ d V s y:=
    (HierarchyNormalizedSourceIdentificationC1.normalized_exterior q L hn ε hflow hΩtr μ μ0
      htr hInit h1 hTop tin s (Ioo_subset_Icc_self ht) y).2.2.2.2
  refine ⟨hExt,?_⟩
  intro i
  have hPhysical:=CanonicalCentroidC1.centroid_c1 hH hflow hΩtr hΩ1 hΩTop (htr n hn i)
    (memLp_one_iff_integrable.mp (h1 n hn i)) (hc i) (hμ i)
  have hI:=hPhysical.2.2.1 t (Ioo_subset_Icc_self ht)
  have hDp:HasDerivAt (centroid (μ n i)) (centroidRate (μ n i) u t) t:=hPhysical.2.2.2.1 t ht
  have hRate:Integrable (fun y:Plane=>ν i s y • un s y) volume ∧
      centroidRate (ν i) un s=(τ/d) • centroidRate (μ n i) u t:=
    SourceCentroidRateScaling.rate hd tin τ s (μ n i) u hI
  have hNz:(fun z=>centroid (ν0 i) (z+tin/τ))=centroid (ν i):=by
    funext z
    change centroid (fun w=>CanonicalSpatialRescaling.density d 1 (μ n i (time 0 τ w))) (z+tin/τ)=_
    simp only [centroid,ν,SourceNormalizationExteriorC1.components,hShift]
  have hDz:HasDerivAt (centroid (ν0 i))
      (centroidRate (ν0 i) (velocity 0 τ d u) (s+tin/τ)) (s+tin/τ):=
    (hZero i).2.2.2 (s+tin/τ) hs0
  have hDzRate:centroidRate (ν0 i) (velocity 0 τ d u) (s+tin/τ)=
      (τ/d) • centroidRate (μ n i) u t:=by
    have hh:=((hZero i).2.2.1 (s+tin/τ) (Ioo_subset_Icc_self hs0)).2.2
    change centroidRate (ν0 i) (velocity 0 τ d u) (s+tin/τ)=
      (τ/d) • centroidRate (μ n i) u (time 0 τ (s+tin/τ)) at hh
    rw [hShift] at hh
    exact hh
  have hDn:HasDerivAt (centroid (ν i)) (centroidRate (ν i) un s) s:=by
    have hh:=hDz.scomp s ((hasDerivAt_id s).add_const (tin/τ))
    rw [hDzRate] at hh
    have he:HasDerivAt (fun z=>centroid (ν0 i) (z+tin/τ))
        ((τ/d) • centroidRate (μ n i) u t) s:=by
      simpa only [Function.comp_def,id_eq,one_smul] using hh
    rw [hNz,←hRate.2] at he
    exact he
  have hCenters:∀l,centers ν l s=SourceNormalizationJetsC1.centers tin τ d (centers (μ n)) l s:=
    fun l=>(hMom l).2.2
  have hPoint:PrescribedExteriorTransport.sourcePointVelocity ε (centers ν) Vn s i=
      (τ/d) • PrescribedExteriorTransport.sourcePointVelocity
        (fun l=>Scales.Gamma q L n*ε l) (centers (μ n)) V t i:=by
    have hh:=SourceNormalizationJetsC1.sourcePointVelocity (τ:=τ) hd (Scales.Gamma_pos q L n) rfl
      tin ε (centers (μ n)) V s i
    rw [PrescribedExteriorTransport.sourcePointVelocity] at hh ⊢
    simpa only [hCenters,hExt,t] using hh
  refine ⟨(hMom i).1,(hMom i).2.1,(hMom i).2.2,hI,hRate.1,hDp,hDn,hRate.2,?_⟩
  rw [hDn.deriv,hPoint,hRate.2,←smul_sub,hDp.deriv]
  congr 1
  simp only [PrescribedExteriorTransport.sourcePointVelocity,sub_add_eq_sub_sub]
  exact sub_right_comm _ _ _

end EulerLean.Patch.HierarchyNormalizedPatchRemainderC1
