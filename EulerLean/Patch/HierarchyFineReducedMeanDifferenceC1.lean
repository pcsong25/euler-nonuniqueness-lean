import EulerLean.Patch.HierarchyActualMeanPointEquationC1
import EulerLean.Patch.HierarchyMeanPointRemainderDifferenceC1
import EulerLean.Patch.SourceProbabilityMoments
import EulerLean.Patch.SourceNormalizationJetsC1
import EulerLean.Vortex.SourceCentroidVelocityDifference

/-!
# Actual fine-index reduced mean difference on the genuine axes domain

Source printed50--51. Original total/tag transport derives the real mean
jet; actual density moments identify the normalized axes before the point
field is scaled. Honest cross-axis gaps and small actual offsets permit
the existing endpoint comparison, without assigning a small chart. The
FULL mean remainder retains all observer and signed donor corrections.
Original clocks/cutoffs, quiet offset and BOTH physical variances remain.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyFineReducedMeanDifferenceC1
open Set Filter MeasureTheory Euler TransportMoment CorrectedEnergyStatic Vortex
open CanonicalSpatialRescaling SourceNormalizationJetsC1
open scoped ENNReal Topology

theorem at_time {q L δ cGap:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδmax:δ≤1/64) (hMargin:Scales.h L/2≤δ)
    (hc:0<cGap) (σ:Fin 2→ℝ) (hσ:∀h,cGap≤σ h) (hσhi:∀h,σ h≤1)
    {n:ℕ} {N:Fin 2→ℕ} (hnN:∀h,n≤N h) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {H:Fin 2→ℝ} {Ω:Fin 2→ℝ→Plane→ℝ} {Ω₀:Fin 2→Plane→ℝ}
    {X Y:Fin 2→ℝ→Plane→Plane}
    (hflow:∀h,Flow.IsInvertibleRegularLagrangianFlowOn (H h)
      (fun s=>canonicalVelocity (Ω h s)) (X h) (Y h))
    (hΩtr:∀h,Flow.ExactTransportOn (H h) (Ω h) (Ω₀ h) (X h))
    (hΩ1:∀h,MemLp (Ω₀ h) 1 volume) (hΩTop:∀h,MemLp (Ω₀ h) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (htr:∀h m,m≤N h→∀i,Flow.ExactTransportOn (H h) (μ h m i) (μ₀ h m i) (X h))
    (hInit:∀h,Ω₀ h=ᵐ[volume] HierarchyVelocitySplitting.density q L (N h) ε (μ₀ h))
    (h1:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) 1 volume)
    (hTop:∀h m,m≤N h→∀i,MemLp (μ₀ h m i) ⊤ volume)
    (hpos:∀h m,m≤N h→∀i,∀ᵐx∂(volume:Measure Plane),0≤μ₀ h m i x)
    (hmass:∀h m,m≤N h→∀i,(∫x:Plane,μ₀ h m i x)=1)
    (hCS:∀h m,m≤N h→∀i,HasCompactSupport (μ₀ h m i))
    (hμ:∀h m,m≤N h→∀i,AEStronglyMeasurable (Function.uncurry (μ h m i))
      (((volume:Measure ℝ).restrict (Icc 0 (H h))).prod (volume:Measure Plane)))
    (t:ℝ) (ht:∀h,t∈Ioo (0:ℝ) (H h)) (Z:Fin 2→Plane)
    (hcarrier:∀h m,m≤N h→∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z h+(Scales.R L m:Plane)) (δ*Scales.R L m)→μ h m i t x=0)
    (hsep:∀h,∀i l:Fin 4,l≠i→σ h*Scales.d q L n≤‖center (μ h n i t)-center (μ h n l t)‖)
    (hLocal:∀h,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (center (μ h n i t)) (σ h*Scales.d q L n/32)→μ h n i t x=0):
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let b:=fun h i=>center (μ h n i t)
    let ν:=fun h i=>density d 1 (μ h n i t)
    let α:=fun h=>CenteredChart.axesCLM (fun i=>center (ν h i))
    let W:=fun h i=>HierarchyVelocitySplitting.nonself q L (N h) n i ε (fun m l=>μ h m l t)
    let F:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) n ε (fun m l=>μ h m l t)
    let point:=fun h i=>∑l∈Finset.univ.erase i,(Scales.Gamma q L n*ε l) • kernel (b h i-b h l)
    let r:=fun h i=>(∫x:Plane,μ h n i t x • W h i x)-(F h (b h i)+point h i)
    let Rmean:=fun h=>SourceRigidResidual.mean (r h)
    let c:=fun h s=>SourceRigidResidual.mean (fun i=>centroid (μ h n i) s)
    let w:=fun h=>deriv (c h) t-SourceRigidResidual.mean (fun i=>F h (b h i))
    let V:=HierarchyNthSourceGradientClock.varianceFactor q L n
      (fun i=>μ 0 n i t) (fun i=>μ 1 n i t)
    let Cgap:=HierarchyCentroidAverage.hessianConstant cGap/4+12/cGap^3
    ε=ConfigurationField.strength→
    (∀h,3/4≤‖(α h).1.1-(α h).1.2‖ ∧ 3/4≤‖(α h).1.1+(α h).1.2‖)→
    (∀h,‖(α h).2‖≤1/16)→
    (∀h i,Integrable (fun x:Plane=>μ h n i t x • x) volume ∧
      Integrable (fun y:Plane=>ν h i y • y) volume ∧ center (ν h i)=d⁻¹ • b h i) ∧
    (∀h,HasDerivAt (c h) (SourceRigidResidual.mean (fun i=>F h (b h i))+
      SourceRigidResidual.mean (point h)+Rmean h) t ∧ w h=SourceRigidResidual.mean (point h)+Rmean h) ∧
    ∀k:ℕ,(τ/Scales.R L k)*‖w 0-w 1‖≤
      (d/Scales.R L k)*(8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
        (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖))+
      Cgap*(Scales.eta q L n)^2*(d/Scales.R L k)*V:=by
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let Γ:=Scales.Gamma q L n
  let b:=fun h i=>center (μ h n i t)
  let ν:=fun h i=>density d 1 (μ h n i t)
  let α:=fun h=>CenteredChart.axesCLM (fun i=>center (ν h i))
  let W:=fun h i=>HierarchyVelocitySplitting.nonself q L (N h) n i ε (fun m l=>μ h m l t)
  let F:=fun h=>HierarchyExteriorFiniteGradient.field q L (N h) n ε (fun m l=>μ h m l t)
  let point:=fun h i=>∑l∈Finset.univ.erase i,(Γ*ε l) • kernel (b h i-b h l)
  let r:=fun h i=>(∫x:Plane,μ h n i t x • W h i x)-(F h (b h i)+point h i)
  let Rmean:=fun h=>SourceRigidResidual.mean (r h)
  let c:=fun h s=>SourceRigidResidual.mean (fun i=>centroid (μ h n i) s)
  let w:=fun h=>deriv (c h) t-SourceRigidResidual.mean (fun i=>F h (b h i))
  intro hSigns hGap hOffset
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hΓ:0<Γ:=Scales.Gamma_pos q L n
  have htC (h:Fin 2):t∈Icc (0:ℝ) (H h):=Ioo_subset_Icc_self (ht h)
  have hMom (h:Fin 2) (i:Fin 4):=
    SourceProbabilityMoments.centroid hd
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow h) (htr h n (hnN h) i)
        (hTop h n (hnN h) i) t (htC h)).1 (hcarrier h n (hnN h) i)
  let y:=fun h i=>d⁻¹ • b h i
  have hAxes (h:Fin 2):CenteredChart.axesCLM (y h)=α h:=by
    have he:(fun i=>center (ν h i))=y h:=funext (fun i=>(hMom h i).2.2)
    exact congrArg CenteredChart.axesCLM he.symm
  have hActual (h:Fin 2):=HierarchyActualMeanPointEquationC1.at_time
    ((ht h).1.trans (ht h).2) ε (hflow h) (hΩtr h) (hΩ1 h) (hΩTop h)
    (μ h) (μ₀ h) (htr h) (hInit h) (h1 h) (hTop h) (hCS h) (hμ h) t (ht h)
  have hJet (h:Fin 2):HasDerivAt (c h)
      (SourceRigidResidual.mean (fun i=>F h (b h i))+SourceRigidResidual.mean (point h)+Rmean h) t ∧
      w h=SourceRigidResidual.mean (point h)+Rmean h:=(hActual h).2 n (hnN h)
  have hRest:=HierarchyMeanPointRemainderDifferenceC1.at_time hq hL hScale hδmax hMargin hc σ hσ hσhi hnN ε hε
    hflow μ μ₀ htr h1 hTop hpos hmass t htC Z hcarrier hsep hLocal
  have hPoint (h:Fin 2) (i:Fin 4):ConfigurationField.field (y h) i=(τ/d) • point h i:=by
    have hh:=SourceNormalizationJetsC1.sourcePointVelocity hd hΓ (rfl:τ=d^2/Γ)
      0 ConfigurationField.strength (fun i _=>b h i) (fun _ _=>(0:Plane)) 0 i
    simpa only [PrescribedExteriorTransport.sourcePointVelocity,centers,velocity,time,
      zero_add,mul_zero,zero_smul,smul_zero,add_zero,y,point,hSigns,Γ,
      ConfigurationField.field_eq_sum_erase] using hh
  have hCancel:(d/τ)*(τ/d)=1:=by field_simp
  have hMean (h:Fin 2):SourceRigidResidual.mean (point h)=(d/τ) •
      OffsetErrors.centroidVelocity (α h).2 (α h).1.1 (α h).1.2:=by
    have he:ConfigurationField.field (y h)=(τ/d) • point h:=funext (hPoint h)
    have hh:SourceRigidResidual.mean (point h)=(d/τ) • SourceRigidResidual.mean (ConfigurationField.field (y h)):=by
      rw [he]
      simp only [SourceRigidResidual.mean,Vortex.centroid,Pi.smul_apply,←smul_add,smul_div_assoc,
        smul_smul,hCancel,one_smul]
    rw [hh,OffsetErrors.field_eq_internal_field,hAxes]
    rfl
  have hCore:=SourceCentroidVelocityDifference.bound (hOffset 1) (hOffset 0)
    (hGap 1).1 (hGap 1).2 (hGap 0).1 (hGap 0).2
  have hPhysical:‖SourceRigidResidual.mean (point 0)-SourceRigidResidual.mean (point 1)‖≤
      (d/τ)*(8*‖(α 1).2-(α 0).2‖+32*‖(α 0).2‖*
        (‖(α 1).1.1-(α 0).1.1‖+‖(α 1).1.2-(α 0).1.2‖)):=by
    rw [hMean 0,hMean 1,←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hd hτ).le]
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hCore (div_pos hd hτ).le
  refine ⟨hMom,hJet,?_⟩
  intro k
  have hPos:0≤τ/Scales.R L k:=(div_pos hτ (Scales.R_pos L k)).le
  have hCompare:=(mul_le_mul_of_nonneg_left hPhysical hPos)
  have hRatio:(τ/Scales.R L k)*(d/τ)=d/Scales.R L k:=by field_simp
  calc
    _≤(τ/Scales.R L k)*(‖SourceRigidResidual.mean (point 0)-SourceRigidResidual.mean (point 1)‖+
        ‖Rmean 0-Rmean 1‖):=by
      apply mul_le_mul_of_nonneg_left _ hPos
      change ‖w 0-w 1‖≤_
      rw [(hJet 0).2,(hJet 1).2,add_sub_add_comm]
      exact norm_add_le _ _
    _=(τ/Scales.R L k)*‖SourceRigidResidual.mean (point 0)-SourceRigidResidual.mean (point 1)‖+
        (τ/Scales.R L k)*‖Rmean 0-Rmean 1‖:=mul_add _ _ _
    _≤_:=add_le_add (by simpa only [←mul_assoc,hRatio] using hCompare) (hRest.2.2.2 k)

end EulerLean.Patch.HierarchyFineReducedMeanDifferenceC1
