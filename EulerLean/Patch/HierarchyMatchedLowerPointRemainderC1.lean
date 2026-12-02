import EulerLean.Patch.HierarchyMatchedLowerPointCovarianceC1
import EulerLean.Patch.CanonicalHierarchyComponent

/-!
# Actual SAME-family centroid equation with point-field remainder

Source printed49, the observer and donor-point split of the quadratic
averaging correction. ONE predecessor chooses the SAME original graphs.
The whole-index remote field stays at the actual centroid; all THREE
signed companions remain. Original weighted mean and interior jets precede
finite point replacement and its proportional two-history bounds.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerPointRemainderC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open HierarchyMatchedLowerCentroidRemainderC1 HierarchyMatchedLowerPointCovarianceC1
open scoped ENNReal Topology

/-- OUTPUT only: actual integral point remainder and genuine interior jets. -/
def PointRemainderData (q L T κ Λ R M C σObs τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ)
    (G:Fin 4→Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let obs:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-Vp h i t (b h i t)
  let Q:=fun h i l t=>canonicalVelocity (fun y=>Γ l*μ h j l t y) (b h i t)-
    (Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*R) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G l 0 ((t/τ)/η^2)-G l 1 ((t/τ)/η^2)))
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→∀i:Fin 4,
    (∀h,Integrable (fun x:Plane=>μ h j i t x • Vp h i t x) volume ∧
      r h i t=obs h i t+∑l∈Finset.univ.erase i,Q h i l t) ∧
    ‖r 0 i t-r 1 i t‖≤B i t+∑l∈Finset.univ.erase i,|Γ l| *
      ((4224*a^2/ell^3)*D l t+(96/ell^4)*variance (μ 1 j l t)*position i l t) ∧
    ‖r 0 i t-r 1 i t‖≤B i t+∑l∈Finset.univ.erase i,|Γ l| *
      ((4224*a^2/ell^3)*D l t+(384*a^2/ell^4)*position i l t) ∧
    (t∈Ioo (0:ℝ) T→∀h,
      HasDerivAt (centroid (μ h j i)) (remote h t (b h i t)+point h i t+r h i t) t ∧
      r h i t=deriv (centroid (μ h j i)) t-remote h t (b h i t)-point h i t)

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
        (∀j:Fin n,PointCovarianceData q L T κ Λ σObs τStar ε μ j (G j)) ∧
        ∀j:Fin n,PointRemainderData q L T κ Λ R M C σObs τStar N ε μ j (G j) :=by
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hSelect⟩:=
    HierarchyMatchedLowerPointCovarianceC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov⟩:=
    hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
      hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,hCentroid,hCov,?_⟩
  intro j
  dsimp only [PointRemainderData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let a:=Scales.a q L j
  let ell:=σObs*d/2
  let b:=fun h i t=>center (μ h j i t)
  let Γ:=fun l=>Scales.Gamma q L j*ε l
  let Vp:=fun h i t=>HierarchyVelocitySplitting.nonself q L (N h) j i ε (fun j l=>μ h j l t)
  let remote:=fun h t=>HierarchyExteriorFiniteGradient.field q L (N h) j ε (fun j l=>μ h j l t)
  let point:=fun h i t=>∑l∈Finset.univ.erase i,(Γ l) • kernel (b h i t-b h l t)
  let obs:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-Vp h i t (b h i t)
  let Q:=fun h i l t=>canonicalVelocity (fun y=>Γ l*μ h j l t y) (b h i t)-
    (Γ l) • kernel (b h i t-b h l t)
  let r:=fun h i t=>(∫x:Plane,μ h j i t x • Vp h i t x)-
    (remote h t (b h i t)+point h i t)
  let A:=fun i=>TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0 i) (Vp 1 i) (b 0 i) (b 1 i)
  let D:=fun l t=>wienerNorm (κ/2-Λ*(t/τ)) 1
    (coefficients (weight (κ/4) 1) (G j l 0 ((t/τ)/η^2)-G j l 1 ((t/τ)/η^2)))
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let B:=fun i t=>C*η^2*((d/τ)*M*D i t+d*η^2*A i t)
  let position:=fun i l t=>‖(b 0 i t-b 0 l t)-(b 1 i t-b 1 l t)‖
  intro t ht hClock i
  have hObs:=(hCentroid j i) t ht hClock
  have hPoint:=(hCov j) t ht hClock
  have hIdentity (h:Fin 2):r h i t=obs h i t+∑l∈Finset.univ.erase i,Q h i l t:=by
    dsimp only [r,obs,Q,point,Vp,remote,Γ,b]
    simp_rw [CanonicalHierarchyComponent.canonical_mul,Pi.smul_apply]
    rw [Finset.sum_sub_distrib]
    simp only [HierarchyVelocitySplitting.nonself,sub_add_eq_sub_sub,sub_add_sub_cancel]
  have hObsBound:‖obs 0 i t-obs 1 i t‖≤B i t:=hObs.2.1
  have hTriangle:‖r 0 i t-r 1 i t‖≤B i t+
      ∑l∈Finset.univ.erase i,‖Q 0 i l t-Q 1 i l t‖:=by
    rw [hIdentity 0,hIdentity 1,add_sub_add_comm,←Finset.sum_sub_distrib]
    exact (norm_add_le _ _).trans (add_le_add hObsBound (norm_sum_le _ _))
  refine ⟨fun h=>⟨(hObs.1 h).2.2.2.2.2.2.2.2.1,hIdentity h⟩,?_,?_,?_⟩
  · apply hTriangle.trans
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro l hl
    exact (hPoint.2 i l (Finset.mem_erase.mp hl).1).2.1
  · apply hTriangle.trans
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro l hl
    exact (hPoint.2 i l (Finset.mem_erase.mp hl).1).2.2
  · intro htO h
    have hJet:=(hObs.2.2.2 htO h).1
    have hRate:remote h t (b h i t)+point h i t+r h i t=Vp h i t (b h i t)+obs h i t:=by
      dsimp only [r,obs]
      simp only [←add_sub_assoc,add_sub_cancel_left]
    refine ⟨hRate.symm ▸ hJet,?_⟩
    have hDeriv:deriv (centroid (μ h j i)) t=Vp h i t (b h i t)+obs h i t:=hJet.deriv
    rw [hDeriv,←hRate]
    change r h i t=(remote h t (b h i t)+point h i t+r h i t)-
      remote h t (b h i t)-point h i t
    symm
    rw [add_sub_right_comm,add_sub_cancel_left,add_sub_cancel_left]

end EulerLean.Patch.HierarchyMatchedLowerPointRemainderC1
