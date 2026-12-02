import EulerLean.Patch.HierarchyMatchedLowerProjectedPatchC1
import EulerLean.Patch.HierarchyExteriorGradient

/-!
# Actual SAME-family velocity increments at two affine receivers

Source printed50--51, the common larger-donor part of (5.16). Actual
source-field derivatives on BOTH whole receiver paths are derived from
one original graph family. Primary unit-interval mean value preserves
the receiver-length factor. No two absolute velocity errors, new graph,
relative envelope or supplied derivative comparison is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerObserverIncrementC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open HierarchyMatchedLowerPointRemainderC1 HierarchyMatchedLowerProjectedPatchC1
open scoped ENNReal Topology

/-- OUTPUT only: literal original component increments, retaining receiver length. -/
def ObserverIncrementData (q L T κ Λ τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let a:=Scales.a q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let b:=fun h l t=>center (μ h j l t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let F:=fun h l t=>canonicalVelocity (fun w=>Γ l*μ h j l t w)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→∀l:Fin 4,∀ell:ℝ,0<ell→4*a≤ell→
    ∀x y:Fin 2→Plane,
    (∀s∈Icc (0:ℝ) 1,∀h,ell≤‖y h+s • (x h-y h)-b h l t‖)→
    let v:=fun h=>x h-y h
    let P:=‖(y 0-b 0 l t)-(y 1-b 1 l t)‖
    let dv:=‖v 0-v 1‖
    ‖(F 0 l t (x 0)-F 0 l t (y 0))-(F 1 l t (x 1)-F 1 l t (y 1))‖≤
      |Γ l| *((4/ell^2)*dv+((16/ell^3)*(P+dv)+(4224*a^2/ell^4)*D l t)*‖v 0‖)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
    ∃Cchart:ℝ,1≤Cchart ∧
    let R:=σObs/4
    let Ctotal:=(512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2
    let Ban:=16/cGap
    let M:=7*Ctotal*Ban
    ∃η₀∈Ioo (0:ℝ) (R/16),∃τStar>0,∃Λ>0,∃C≥1,∃J≥0,
      Λ*τStar≤κ/4 ∧
      ∀{H:Fin 2→ℝ}{T q L δ:ℝ}{n:ℕ}{N:Fin 2→ℕ},
      0<T→(∀b,T≤H b)→3≤q→Real.log 8≤L→Real.log 2≤3*Scales.alpha q*L→
      0≤δ→δ≤1/64→Scales.h L/2≤δ→(∀b,n≤N b)→(∀j:Fin n,Scales.eta q L j<η₀)→
      ∀(ε:Fin 4→ℝ),(∀j,|ε j|=1)→
      ∀{Ω:Fin 2→ℝ→Plane→ℝ}{Ω₀:Fin 2→Plane→ℝ}
        {X Y:Fin 2→ℝ→Plane→Plane},
      (∀b,Flow.IsInvertibleRegularLagrangianFlowOn (H b) (fun t=>canonicalVelocity (Ω b t)) (X b) (Y b))→
      (∀b,Flow.ExactTransportOn (H b) (Ω b) (Ω₀ b) (X b))→
      (∀b,MemLp (Ω₀ b) 1 volume)→(∀b,MemLp (Ω₀ b) ⊤ volume)→
      ∀(μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ)(μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
        (σ:Fin 2→ℝ→ℕ→ℝ),
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,cGap≤σ b t j)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,σ b t j≤1)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j:Fin n,σ b t j=σObs)→
      (∀b,∀j≤N b,∀l,Flow.ExactTransportOn (H b) (μ b j l) (μ₀ b j l) (X b))→
      (∀b,Ω₀ b=ᵐ[volume] HierarchyVelocitySplitting.density q L (N b) ε (μ₀ b))→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) 1 volume)→
      (∀b,∀j≤N b,∀l,MemLp (μ₀ b j l) ⊤ volume)→
      (∀b,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),0≤μ₀ b j l y)→
      (∀b,∀j≤N b,∀l,(∫y:Plane,μ₀ b j l y)=1)→
      (∀b,∀j≤N b,∀l,HasCompactSupport (μ₀ b j l))→
      (∀b,∀j≤N b,∀l,AEStronglyMeasurable (Function.uncurry (μ b j l))
        (((volume:Measure ℝ).restrict (Icc 0 (H b))).prod (volume:Measure Plane)))→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l:Fin 4,∀v∈Finset.univ.erase l,
        σ b t j*Scales.d q L j≤‖centroid (μ b j l) t-centroid (μ b j v) t‖)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (TransportedCanonicalReference.reference (H b) (Ω b) t+(Scales.R L j:Plane))
          (δ*Scales.R L j)→μ b j l t y=0)→
      (∀b,∀t∈Icc (0:ℝ) T,∀j≤N b,∀l,∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (centroid (μ b j l) t) (σ b t j*Scales.d q L j/32)→μ b j l t y=0)→
      ∀(b₀:Fin 2→Fin n→Fin 4→Plane),
      (∀b,∀j:Fin n,∀l,μ₀ b j l=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L j) (b₀ b j l))→
      ∃G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ,
        (∀(j:Fin n)(l:Fin 4),DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=R)
          (M:=M) (C:=C) (τStar:=τStar) hκ N ε μ j l (G j l)) ∧
        (∀(j:Fin n)(l:Fin 4),PhysicalDonorData q L T κ Λ R C τStar N ε μ j l (G j l)) ∧
        (∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
          (∀j:Fin n,t/Scales.tau q L j≤τStar)→
        ReceiverBound q L κ Λ σObs ε μ G k i t) ∧
        (∀(j:Fin n)(l:Fin 4),CentroidRemainderData q L T κ Λ R M C τStar N ε μ Ω j l (G j l)) ∧
        (∀j:Fin n,PointCovarianceData q L T κ Λ σObs τStar ε μ j (G j)) ∧
        (∀j:Fin n,PointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j)) ∧
        (∀j:Fin n,ProjectedPatchData q L T κ Λ R M C σObs τStar Cchart N ε μ j (G j)) ∧
        ∀j:Fin n,ObserverIncrementData q L T κ Λ τStar ε μ j (G j) :=by
  obtain ⟨Cchart,hCchart,hChoose⟩:=HierarchyMatchedLowerProjectedPatchC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨Cchart,hCchart,?_⟩
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,hSelect⟩:=hChoose
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J0,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,hRemainder,hProjected,?_⟩
  intro j
  dsimp only [ObserverIncrementData]
  let a:=Scales.a q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let b:=fun h l t=>center (μ h j l t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let F:=fun h l t=>canonicalVelocity (fun w=>Γ l*μ h j l t w)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  have hτ:0<τ:=Scales.tau_pos q L j
  intro t ht hClock l ell hell hFar x y hGap
  let v:=fun h=>x h-y h
  let z:=fun (h:Fin 2) (s:ℝ)=>y h+s • v h
  let p:=‖(y 0-b 0 l t)-(y 1-b 1 l t)‖
  let dv:=‖v 0-v 1‖
  let B:=(16/ell^3)*(p+dv)+(4224*a^2/ell^4)*D l t
  let Hfun:=fun s=>F 0 l t (z 0 s)-F 1 l t (z 1 s)
  let rate:=fun s=>fderiv ℝ (F 0 l t) (z 0 s) (v 0)-fderiv ℝ (F 1 l t) (z 1 s) (v 1)
  have hs:t/τ∈Icc (0:ℝ) (min (T/τ) τStar):=
    ⟨div_nonneg ht.1 hτ.le,le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2) hClock⟩
  have htime:time 0 τ (t/τ)=t:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hProb (h:Fin 2):=((hCentroid j l) t ht hClock).1 h
  have hCore:∀ᵐw∂(volume:Measure Plane),w∉Metric.closedBall (b 1 l t) (2*a)→μ 1 j l t w=0:=
    (((hCov j) t ht hClock).1 1 l).1
  have hComparison (s:ℝ) (hs01:s∈Icc (0:ℝ) 1):=
    (hDonor j l).2.2.2.2 ⟨t/τ,hs⟩ ell hell hFar (z 0 s) (z 1 s)
      (by simpa only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne',b,z,v] using hGap s hs01 0)
      (by simpa only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne',b,z,v] using hGap s hs01 1)
  have hRelative (s:ℝ) (hs01:s∈Icc (0:ℝ) 1):
      ‖(z 0 s-b 0 l t)-(z 1 s-b 1 l t)‖≤p+dv:=by
    have he:(z 0 s-b 0 l t)-(z 1 s-b 1 l t)=
        ((y 0-b 0 l t)-(y 1-b 1 l t))+s • (v 0-v 1):=by
      dsimp only [z]
      simp only [smul_sub,sub_add_eq_sub_sub,sub_sub_sub_comm]
      module
    rw [he]
    apply (norm_add_le _ _).trans
    change ‖(y 0-b 0 l t)-(y 1-b 1 l t)‖+‖s • (v 0-v 1)‖≤
      ‖(y 0-b 0 l t)-(y 1-b 1 l t)‖+‖v 0-v 1‖
    apply add_le_add le_rfl
    rw [norm_smul,Real.norm_of_nonneg hs01.1]
    exact (mul_le_mul_of_nonneg_right hs01.2 (norm_nonneg _)).trans_eq (one_mul _)
  have hGrad (s:ℝ) (hs01:s∈Icc (0:ℝ) 1):
      ‖fderiv ℝ (F 0 l t) (z 0 s)-fderiv ℝ (F 1 l t) (z 1 s)‖≤|Γ l| *B:=by
    have hc:=(hComparison s hs01).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    simp only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne'] at hc
    change ‖fderiv ℝ (F 0 l t) (z 0 s)-fderiv ℝ (F 1 l t) (z 1 s)‖≤|Γ l| *
      ((16/ell^3)*‖(z 0 s-b 0 l t)-(z 1 s-b 1 l t)‖+(4224*a^2/ell^4)*D l t) at hc
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg (Γ l))
    exact add_le_add (mul_le_mul_of_nonneg_left (hRelative s hs01)
      (by positivity : 0≤16/ell^3)) le_rfl
  have hAbs (s:ℝ) (hs01:s∈Icc (0:ℝ) 1):‖fderiv ℝ (F 1 l t) (z 1 s)‖≤|Γ l| *(4/ell^2):=by
    have hActive:∀ᵐw∂(volume:Measure Plane),μ 1 j l t w≠0→ell/2≤‖z 1 s-w‖:=by
      filter_upwards [hCore] with w hw hn
      have hwB:w∈Metric.closedBall (b 1 l t) (2*a):=by by_contra hout;exact hn (hw hout)
      have hwN:‖w-b 1 l t‖≤2*a:=by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hwB
      have hTri:=norm_sub_le_norm_sub_add_norm_sub (z 1 s) w (b 1 l t)
      have hg:ell≤‖z 1 s-b 1 l t‖:=hGap s hs01 1
      linarith only [hwN,hTri,hg,hFar]
    have hp:=HierarchyExteriorGradient.canonical_gradient_bound
      (memLp_one_iff_integrable.mp (hProb 1).1) (hProb 1).2.2.1 (hProb 1).2.2.2.1
      (half_pos hell) hActive
    have hc:‖fderiv ℝ (canonicalVelocity (μ 1 j l t)) (z 1 s)‖≤4/ell^2:=
      hp.2.2.2.trans_eq (by field_simp;ring)
    change ‖fderiv ℝ (canonicalVelocity (fun w=>Γ l*μ 1 j l t w)) (z 1 s)‖≤_
    rw [CanonicalHierarchyComponent.canonical_mul,fderiv_const_smul_field,Pi.smul_apply,
      norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg (Γ l))
  have hJet (s:ℝ) (hs01:s∈Icc (0:ℝ) 1):HasDerivAt Hfun (rate s) s:=by
    have hc:=hComparison s hs01
    have hd0:DifferentiableAt ℝ (F 0 l t) (z 0 s):=by
      simpa only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne',F,Γ] using hc.2.2.2.2.2.2.2.2.1
    have hd1:DifferentiableAt ℝ (F 1 l t) (z 1 s):=by
      simpa only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne',F,Γ] using hc.2.2.2.2.2.2.2.2.2.1
    have hz (h:Fin 2):HasDerivAt (z h) (v h) s:=by
      simpa only [z,one_smul,id_eq] using! (((hasDerivAt_id s).smul_const (v h)).const_add (y h))
    exact (hd0.hasFDerivAt.comp_hasDerivAt s (hz 0)).sub (hd1.hasFDerivAt.comp_hasDerivAt s (hz 1))
  have hRate (s:ℝ) (hs01:s∈Icc (0:ℝ) 1):
      ‖rate s‖≤|Γ l| *((4/ell^2)*dv+B*‖v 0‖):=by
    have he:rate s=(fderiv ℝ (F 0 l t) (z 0 s)-fderiv ℝ (F 1 l t) (z 1 s)) (v 0)+
        fderiv ℝ (F 1 l t) (z 1 s) (v 0-v 1):=by
      simp only [rate,sub_apply,map_sub]
      exact (sub_add_sub_cancel _ _ _).symm
    rw [he]
    calc
      _≤‖fderiv ℝ (F 0 l t) (z 0 s)-fderiv ℝ (F 1 l t) (z 1 s)‖*‖v 0‖+
          ‖fderiv ℝ (F 1 l t) (z 1 s)‖*‖v 0-v 1‖:=
        (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _))
      _≤(|Γ l| *B)*‖v 0‖+(|Γ l| *(4/ell^2))*dv:=
        add_le_add (mul_le_mul_of_nonneg_right (hGrad s hs01) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hAbs s hs01) (norm_nonneg _))
      _= _:=by ring
  have hMVT:=norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s hs01=>(hJet s hs01).hasDerivWithinAt)
    (fun s hs01=>hRate s (Ico_subset_Icc_self hs01))
  have hEnd (h:Fin 2):z h 1=x h:=by dsimp only [z,v];simp only [one_smul,add_sub_cancel]
  have hStart (h:Fin 2):z h 0=y h:=by dsimp only [z];simp only [zero_smul,add_zero]
  change ‖Hfun 1-Hfun 0‖≤_ at hMVT
  dsimp only [Hfun] at hMVT
  rw [hEnd,hEnd,hStart,hStart,sub_sub_sub_comm] at hMVT
  exact hMVT

end EulerLean.Patch.HierarchyMatchedLowerObserverIncrementC1
