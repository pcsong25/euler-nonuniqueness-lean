import EulerLean.Patch.HierarchyMatchedLowerCentroidRemainderC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.PairVariance
import EulerLean.Patch.ProbabilityCanonicalRemainderEndpointDifference

/-!
# SAME-family donor-to-point covariance differences

Source PDF49, the donor point part of the same-index double average.
Original transport and the SAME retained Evolution derive the physical
2a carrier and actual variance cap. Equal relative test positions use the
SAME selected source graph; endpoint-only centered kernel comparison then
retains variance in the displacement term. No receiver segment, new graph,
scale choice, current probability/core/variance certificate or absolute
triangle of covariance errors is supplied. The observer term is retained
from the predecessor, rather than identified with this donor point term.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerPointCovarianceC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1
open scoped ENNReal Topology

private theorem variance_cap {μ:Plane→ℝ} (hTop:MemLp μ ⊤ volume)
    (hpos:∀ᵐx∂(volume:Measure Plane),0≤μ x) (hmass:(∫x:Plane,μ x)=1)
    {a:ℝ}
    (hCore:∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (center μ) (2*a)→μ x=0) :
    Integrable (fun x:Plane=>μ x*‖x-center μ‖^2) volume ∧
      0≤CorrectedEnergyStatic.variance μ ∧ CorrectedEnergyStatic.variance μ≤4*a^2:=by
  have hI:=PairVariance.integrable_centered_moments hTop hCore (center μ)
  have hBound:∀ᵐx∂(volume:Measure Plane),μ x*‖x-center μ‖^2≤μ x*(2*a)^2:=by
    filter_upwards [hpos,hCore] with x hx hcx
    by_cases hin:x∈Metric.closedBall (center μ) (2*a)
    · have hn:‖x-center μ‖≤2*a:=by simpa only [Metric.mem_closedBall,dist_eq_norm] using hin
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hx
    · simp only [hcx hin,zero_mul,le_refl]
  have hVar:CorrectedEnergyStatic.variance μ≤(2*a)^2:=by
    have hh:=integral_mono_ae hI.2.2 (hI.1.mul_const _) hBound
    change (∫x:Plane,μ x*‖x-center μ‖^2)≤(2*a)^2
    simpa only [integral_mul_const,hmass,one_mul] using hh
  refine ⟨hI.2.2,integral_nonneg_of_ae (hpos.mono fun x hx=>mul_nonneg hx (sq_nonneg _)),?_⟩
  simpa only [mul_pow,show (2:ℝ)^2=4 from by norm_num] using hVar

/-- OUTPUT only: genuine original cores, variances and donor point errors. -/
def PointCovarianceData (q L T κ Λ σObs τStar:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1)
      (G l 0 ((t/τ)/(Scales.eta q L j)^2)-G l 1 ((t/τ)/(Scales.eta q L j)^2)))
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Q:=fun h i l t=>canonicalVelocity (fun y=>Γ l*μ h j l t y) (b h i t)-
    (Γ l) • kernel (b h i t-b h l t)
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    (∀h l,(∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (b h l t) (2*a)→μ h j l t x=0) ∧
      Integrable (fun x:Plane=>μ h j l t x*‖x-b h l t‖^2) volume ∧
      0≤CorrectedEnergyStatic.variance (μ h j l t) ∧ CorrectedEnergyStatic.variance (μ h j l t)≤4*a^2) ∧
    ∀i l:Fin 4,l≠i→
      (∀h,Integrable (fun y:Plane=>(Γ l*μ h j l t y) • kernel (b h i t-y)) volume) ∧
      ‖Q 0 i l t-Q 1 i l t‖≤|Γ l| *((4224*a^2/ell^3)*D l t+
        (96/ell^4)*CorrectedEnergyStatic.variance (μ 1 j l t)*‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖) ∧
      ‖Q 0 i l t-Q 1 i l t‖≤|Γ l| *((4224*a^2/ell^3)*D l t+
        (384*a^2/ell^4)*‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖)

theorem exists_constants {cGap σObs κ : ℝ} (hc : 0<cGap) (hc1 : cGap≤1)
    (hObs : 0<σObs) (hκ : 0<κ) (hκmax : κ≤1/4) :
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
        ∀j:Fin n,PointCovarianceData q L T κ Λ σObs τStar ε μ j (G j) :=by
  dsimp only
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hSelect⟩:=
    HierarchyMatchedLowerCentroidRemainderC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid⟩:=hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,?_⟩
  intro j
  dsimp only [PointCovarianceData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let a:=Scales.a q L j
  let η:=Scales.eta q L j
  let ell:=σObs*d/2
  let Hcmp:=min (T/τ) τStar
  let b:=fun h i t=>center (μ h j i t)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Q:=fun h i l t=>canonicalVelocity (fun y=>Γ l*μ h j l t y) (b h i t)-
    (Γ l) • kernel (b h i t-b h l t)
  let ν:=fun h l s=>density d 1 (μ h j l (time 0 τ s))
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have ha:0<a:=Scales.a_pos q L j
  have hηp:0<η:=Scales.eta_pos q L j
  have hell:0<ell:=div_pos (mul_pos hObs hd) (by norm_num)
  have hjN (h:Fin 2):j.val≤N h:=j.isLt.le.trans (hnN h)
  have hEta:η<σObs/64:=by
    have hh:η<(σObs/4)/16:=(hη j).trans hη0.2
    simpa only [div_div,show (4:ℝ)*16=64 from by norm_num] using hh
  have hFar:8*a≤ell:=by
    have hh:=mul_lt_mul_of_pos_left hEta hd
    have hp:=mul_pos hObs hd
    change 8*(d*η)≤σObs*d/2
    nlinarith only [hh,hp]
  intro t ht hClock
  have hs:t/τ∈Icc (0:ℝ) Hcmp:=
    ⟨div_nonneg ht.1 hτ.le,le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2) hClock⟩
  have htime:time 0 τ (t/τ)=t:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hP (h:Fin 2) (l:Fin 4):=((hCentroid j l) t ht hClock).1 h
  have hCore (h:Fin 2) (l:Fin 4):∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (b h l t) (2*a)→μ h j l t x=0:=by
    have hNP:=SourceProbabilityMoments.probability hd (hP h l).1 (hP h l).2.1
      (hP h l).2.2.1 (hP h l).2.2.2.1 (hcarrier h t ht j (hjN h) l)
    have hN1:MemLp (ν h l (t/τ)) 1 volume:=by simpa only [ν,htime] using hNP.1
    have hNpos:∀ᵐy∂(volume:Measure Plane),0≤ν h l (t/τ) y:=by
      simpa only [ν,htime] using hNP.2.2.1
    have hE:=(hDonor j l).1.1 h
    have hProps:=hE.2.2.2.2.2.2.2 ⟨t/τ,hs⟩
    rcases hProps with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hEss⟩
    have hNC:∀ᵐy∂(volume:Measure Plane),
        y∉Metric.closedBall (center (ν h l (t/τ))) (2*η)→ν h l (t/τ) y=0:=by
      filter_upwards [SourceEssentialSupport.ae_zero_outside hN1.aestronglyMeasurable hNpos] with y hy
      intro hout
      apply hy
      intro hin
      exact hout (Metric.ball_subset_closedBall (hEss hin))
    have hScale:=(SourceCenteredCarrierScalingC1.properties (r:=2*η) hd (hP h l).2.1
      (hcarrier h t ht j (hjN h) l)).2.2.2.mpr
        (by simpa only [ν,htime] using hNC)
    have hRadius:d*(2*η)=2*a:=by change d*(2*η)=2*(d*η);ac_rfl
    simpa only [hRadius,b] using hScale
  have hVar (h:Fin 2) (l:Fin 4):Integrable (fun x:Plane=>μ h j l t x*‖x-b h l t‖^2) volume ∧
      0≤CorrectedEnergyStatic.variance (μ h j l t) ∧ CorrectedEnergyStatic.variance (μ h j l t)≤4*a^2:=
    variance_cap (hP h l).2.1 (hP h l).2.2.1 (hP h l).2.2.2.1 (hCore h l)
  refine ⟨fun h l=>⟨hCore h l,hVar h l⟩,?_⟩
  intro i l hli
  have hSep (h:Fin 2):ell≤‖b h i t-b h l t‖:=by
    have hh:=hsep h t ht j (hjN h) i l (Finset.mem_erase.mpr ⟨hli,Finset.mem_univ l⟩)
    have hFull:σObs*d≤‖b h i t-b h l t‖:=by
      simpa only [hMatched h t ht j,d,b,centroid,CorrectedEnergyStatic.center] using hh
    exact (half_le_self (mul_pos hObs hd).le).trans hFull
  let xstar:=b 0 i t+b 1 l t-b 0 l t
  have hStar:xstar-b 1 l t=b 0 i t-b 0 l t:=by
    dsimp only [xstar]
    rw [sub_sub,add_sub_add_right_eq_sub]
  have hStarGap:ell≤‖xstar-center (μ 1 j l t)‖:=by change ell≤‖xstar-b 1 l t‖;rw [hStar];exact hSep 0
  have hDiff:xstar-b 1 i t=(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t):=by
    apply (eq_sub_iff_add_eq).mpr
    rw [sub_add_sub_cancel,hStar]
  have hRows (h:Fin 2):Integrable (fun y:Plane=>(Γ l*μ h j l t y) • kernel (b h i t-y)) volume:=
    integrable_vorticity_smul_kernel_of_memLp_one_top ((hP h l).1.const_mul (Γ l))
      ((hP h l).2.1.const_mul (Γ l)) (b h i t)
  have hGraph:‖canonicalVelocity (fun y=>Γ l*μ 0 j l t y) (b 0 i t)-
      canonicalVelocity (fun y=>Γ l*μ 1 j l t y) xstar‖≤|Γ l| *((4224*a^2/ell^3)*D l t):=by
    have h4:4*a≤ell:=(by nlinarith only [ha]:4*a≤8*a).trans hFar
    have hp:=(hDonor j l).2.2.2.2 ⟨t/τ,hs⟩ ell hell h4 (b 0 i t) xstar
      (by simpa only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne',b] using hSep 0)
      (by simpa only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne'] using hStarGap)
    rcases hp with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hBound,_,_⟩
    simp only [τ,time,zero_add,mul_div_cancel₀ _ (Scales.tau_pos q L j).ne'] at hBound
    change ‖canonicalVelocity (fun y=>Γ l*μ 0 j l t y) (b 0 i t)-
      canonicalVelocity (fun y=>Γ l*μ 1 j l t y) xstar‖≤|Γ l| *
        ((4/ell^2)*‖(b 0 i t-b 0 l t)-(xstar-b 1 l t)‖+(4224*a^2/ell^3)*D l t) at hBound
    simpa only [hStar,sub_self,norm_zero,mul_zero,zero_add] using hBound
  have hEnd:=ProbabilityCanonicalRemainderEndpointDifference.difference
    (hP 1 l).2.1 (hP 1 l).2.2.1 (hP 1 l).2.2.2.1 (mul_pos (by norm_num:0<(2:ℝ)) ha)
    hell (by convert hFar using 1; ring) (hCore 1 l) xstar (b 1 i t) hStarGap
    (by simpa only [b] using hSep 1)
  have hScaled:‖(canonicalVelocity (fun y=>Γ l*μ 1 j l t y) xstar-(Γ l) • kernel (xstar-b 1 l t))-
      (canonicalVelocity (fun y=>Γ l*μ 1 j l t y) (b 1 i t)-(Γ l) • kernel (b 1 i t-b 1 l t))‖≤
      |Γ l| *((96/ell^4)*CorrectedEnergyStatic.variance (μ 1 j l t)*
        ‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖):=by
    have hGamma (x:Plane):canonicalVelocity (fun y=>Γ l*μ 1 j l t y) x=
        (Γ l) • canonicalVelocity (μ 1 j l t) x:=by
      simp only [canonicalVelocity,mul_smul,integral_smul]
    rw [hGamma xstar,hGamma (b 1 i t),←smul_sub,←smul_sub,←smul_sub,norm_smul,Real.norm_eq_abs]
    have hh:=mul_le_mul_of_nonneg_left hEnd.2.2.2.2.2 (abs_nonneg (Γ l))
    simpa only [hDiff,b] using hh
  have hBound:‖Q 0 i l t-Q 1 i l t‖≤|Γ l| *((4224*a^2/ell^3)*D l t+
      (96/ell^4)*CorrectedEnergyStatic.variance (μ 1 j l t)*
        ‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖):=by
    have he:Q 0 i l t-Q 1 i l t=
        (canonicalVelocity (fun y=>Γ l*μ 0 j l t y) (b 0 i t)-
          canonicalVelocity (fun y=>Γ l*μ 1 j l t y) xstar)+
        ((canonicalVelocity (fun y=>Γ l*μ 1 j l t y) xstar-(Γ l) • kernel (xstar-b 1 l t))-
          (canonicalVelocity (fun y=>Γ l*μ 1 j l t y) (b 1 i t)-(Γ l) • kernel (b 1 i t-b 1 l t))):=by
      dsimp only [Q]
      rw [hStar,←add_sub_assoc,sub_add_sub_cancel]
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hGraph hScaled).trans_eq (mul_add _ _ _).symm)
  refine ⟨hRows,hBound,?_⟩
  change ‖Q 0 i l t-Q 1 i l t‖≤|Γ l| *((4224*a^2/ell^3)*D l t+
    (384*a^2/ell^4)*‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖)
  apply hBound.trans
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg (Γ l))
  apply add_le_add le_rfl
  have hh:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hVar 1 l).2.2 (by positivity:0≤96/ell^4))
    (norm_nonneg ((b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)))
  exact hh.trans_eq (by ring)

end EulerLean.Patch.HierarchyMatchedLowerPointCovarianceC1
