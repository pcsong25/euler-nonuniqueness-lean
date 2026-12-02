import EulerLean.Patch.HierarchySourceCurrentWeightedDefectC1
import EulerLean.Patch.HierarchySourceTotalBudgetC1
import EulerLean.Patch.HierarchySourceBudgetSmallC1
import EulerLean.Patch.FiniteSourceBudgetEquivalence

/-!
# Actual current weighted literal total budget

Printed34--35,(4.9). ONE original-data weighted defect producer is
retained in full. The SAME full-age norm, action/rotation and stable
producers give genuine L1 BEFORE splitting the actual six-term budget.
Instantaneous boundedness precedes its supremum and extended conversion.
The exact physical preactivation integral is never silently discarded.
No fixed allowance, proportional forcing or activation is proved.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchySourceCurrentWeightedTotalBudgetC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open Vortex ConfigurationField SourceNormalizationJetsC1 SourceSaddleRateDifference
open HierarchySourceCurrentWeightedDefectC1
open scoped ENNReal Topology

def weightedRhs (q L:ℝ) (n:ℕ) (Cvar c T z J:ℝ):ℝ:=
  (2+64*(Scales.h L)^2)+(65856+131072/c)*Scales.h L^Scales.beta q+
    4*HierarchySourceActionIntegralC1.actionConstant Cvar*
      (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/Scales.tau q L n)*(Scales.tau q L n*z)+
    HierarchySourceDefectBoundC1.shapeConstant*(J+
      HierarchySourceStableBoundC1.stableConstant Cvar*
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/Scales.tau q L n)*T+
      HierarchySourceMidpointScaleC1.offsetConstant Cvar*
        Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q))+
    256*Scales.h L^Scales.beta q*T+4*Cvar*(8192+256)*(Scales.eta q L n)^2/Scales.tau q L n

/-- Literal SAME-fields finiteness and weighted numerical outputs; never an input. -/
def BudgetData (q L r Cvar c tin S ent cw CW hStar b:ℝ) (n:ℕ)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (Ω:ℝ→Plane→ℝ):Prop:=
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let T:=tin+τ*S
  let Sf:=T/τ
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ n)
  let V:=ClusterVarianceDynamics.exteriorField strength ν (velocity 0 τ d (fun t=>canonicalVelocity (Ω t)))
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ d (μ n) (time 0 τ v)
  let J:=(1/τ)*(∫t in 0..tin,|unstable q L n μ t|)+b*S+2*hStar*ent+4*CW*hStar/(cw*(lambda/2))
  AbsolutelyContinuousOnInterval O 0 Sf ∧
    Integrable (LiteralNormSourceSupport.budget r strength ν V O)
      ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    ∀z∈Icc (0:ℝ) Sf,
      BddAbove (SourceRotationBudget.instantaneous r ν V O '' Icc (0:ℝ) z) ∧
      SourceRotationBudget.total z r strength ν V O≤weightedRhs q L n Cvar c T z J ∧
      ExtendedSourceRotationBudget.total z r strength ν V O=
        ENNReal.ofReal (SourceRotationBudget.total z r strength ν V O) ∧
      SourceRotationBudget.total z r strength ν V O≤
        2+HierarchySourceDefectBoundC1.shapeConstant*J+
          HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n

private theorem weighted_rhs_le {q L Cvar c T z J:ℝ} (n:ℕ)
    (hq:3≤q) (hL:0≤L) (hCvar:0≤Cvar) (hc:0<c) (hT:T≤1) (hClock:Scales.tau q L n*z≤T):
    weightedRhs q L n Cvar c T z J≤2+HierarchySourceDefectBoundC1.shapeConstant*J+
      HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n:=by
  let x:=Scales.h L^Scales.beta q
  let y:=(Scales.eta q L n)^2/Scales.tau q L n
  let w:=Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
  let e:=Scales.SourceErrorSmall.cost q L n
  let A:=HierarchySourceActionIntegralC1.actionConstant Cvar
  let V:=HierarchySourceStableBoundC1.stableConstant Cvar
  let X:=HierarchySourceMidpointScaleC1.offsetConstant Cvar
  let F:=HierarchySourceDefectBoundC1.shapeConstant
  let D:=4*Cvar*(8192+256)
  let N:=65856+131072/c
  have hx:0≤x:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hy:0≤y:=div_nonneg (sq_nonneg _) (Scales.tau_pos q L n).le
  have hw:0≤w:=mul_nonneg (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
    (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
  have hX:0≤X:=(sq_nonneg _).trans (le_max_right _ _)
  have hA:0≤A:=by dsimp only [A,HierarchySourceActionIntegralC1.actionConstant];positivity
  have hs:0≤HierarchySourceStableBoundC1.shapeConstant:=
    (Classical.choose_spec HierarchySourceShapeDynamicsC1.exists_bound).1.le
  have hV:0≤V:=by dsimp only [V,HierarchySourceStableBoundC1.stableConstant];positivity
  have hF:0≤F:=(by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hD:0≤D:=by dsimp only [D];positivity
  have hN:0≤N:=by dsimp only [N];positivity
  have he:e=x+y+w:=rfl
  have hxe:x≤e:=by rw [he,add_assoc];exact le_add_of_nonneg_right (add_nonneg hy hw)
  have hye:y≤e:=by rw [he];exact (le_add_of_nonneg_left hx).trans (le_add_of_nonneg_right hw)
  have hwe:w≤e:=by rw [he];exact le_add_of_nonneg_left (add_nonneg hx hy)
  have hxye:x+y≤e:=by rw [he];exact le_add_of_nonneg_right hw
  have hRot:4*A*(x+y)*(Scales.tau q L n*z)≤4*A*e:=by
    exact (mul_le_mul_of_nonneg_left (hClock.trans hT) (by positivity : 0≤4*A*(x+y))).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxye (by positivity : 0≤4*A))
  have hStable:V*(x+y)*T≤V*e:=by
    exact (mul_le_mul_of_nonneg_left hT (mul_nonneg hV (add_nonneg hx hy))).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxye hV)
  have hRemote:256*x*T≤256*e:=by
    exact (mul_le_mul_of_nonneg_left hT (mul_nonneg (by norm_num) hx)).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxe (by norm_num : (0:ℝ)≤256))
  have h64:64*(Scales.h L)^2≤64*e:=
    mul_le_mul_of_nonneg_left ((HierarchySourceBudgetSmallC1.square_le_beta hq hL).trans hxe) (by norm_num)
  have hNX:N*x≤N*e:=mul_le_mul_of_nonneg_left hxe hN
  have hXw:X*w≤X*e:=mul_le_mul_of_nonneg_left hwe hX
  have hDy:D*y≤D*e:=mul_le_mul_of_nonneg_left hye hD
  have hCoef:64+N+4*A+F*V+F*X+256+D≤HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c:=by
    change 64+N+4*A+F*V+F*X+256+D≤64+N+4*A+(5/3:ℝ)*F*V+F*X+256+D
    have hFV:F*V≤(5/3:ℝ)*F*V:=by
      simpa only [mul_assoc] using le_mul_of_one_le_left (mul_nonneg hF hV) (by norm_num : (1:ℝ)≤5/3)
    exact add_le_add (add_le_add (add_le_add (add_le_add (le_refl (64+N+4*A)) hFV) le_rfl) le_rfl) le_rfl
  have he0:0≤e:=hx.trans hxe
  have hEq:weightedRhs q L n Cvar c T z J=
      2+64*(Scales.h L)^2+N*x+4*A*(x+y)*(Scales.tau q L n*z)+
        F*(J+V*(x+y)*T+X*w)+256*x*T+D*y:=by
    dsimp only [weightedRhs,N,x,A,y,F,V,X,w,D]
    simp only [mul_assoc,mul_div_assoc]
  have hStep:weightedRhs q L n Cvar c T z J≤2+F*J+(64+N+4*A+F*V+F*X+256+D)*e:=by
    have hShape:=mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl J) hStable) hXw) hF
    calc
      _ = 2+64*(Scales.h L)^2+N*x+4*A*(x+y)*(Scales.tau q L n*z)+
          F*(J+V*(x+y)*T+X*w)+256*x*T+D*y:=hEq
      _ ≤ 2+64*e+N*e+4*A*e+F*(J+V*e+X*e)+256*e+D*e:=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl 2) h64) hNX)
          hRot) hShape) hRemote) hDy
      _ = _:=by
        generalize A=aa,V=vv,X=xx,F=ff,N=nn,D=dd,e=ee
        simp only [mul_add,add_mul,mul_assoc]
        ring
  exact hStep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoef he0))

theorem bound : ∃C:ℝ,0<C ∧ ∃Ccoef:ℝ,1≤Ccoef ∧
    ∀c:ℝ,0<c→c≤1/2→
    ∀{H q L δ r Cvar tin S:ℝ} (_hH:0<H) (_hH1:H≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    (_hr:0<r) (_hrmax:r≤1/16) (_hCvar:0≤Cvar) {n N:ℕ} (_hnN:n≤N)
    (_hMargin:4*(Scales.d q L n*r)<δ*Scales.R L n)
    (_htin:0≤tin) (_hS:0≤S) (_hEnd:tin+Scales.tau q L n*S≤H)
    (Ω:Fin 2→ℝ→Plane→ℝ) (Ω0:Fin 2→Plane→ℝ) (X Y:Fin 2→ℝ→Plane→Plane)
    (_hflow:∀κ,Flow.IsInvertibleRegularLagrangianFlowOn H (fun t=>canonicalVelocity (Ω κ t)) (X κ) (Y κ))
    (_hΩtr:∀κ,Flow.ExactTransportOn H (Ω κ) (Ω0 κ) (X κ))
    (_hΩ1:∀κ,MemLp (Ω0 κ) 1 volume) (_hΩTop:∀κ,MemLp (Ω0 κ) ⊤ volume)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (μ0:Fin 2→ℕ→Fin 4→Plane→ℝ)
    (_htr:∀κ,∀k≤N,∀i,Flow.ExactTransportOn H (μ κ k i) (μ0 κ k i) (X κ))
    (_hInit:∀κ,Ω0 κ=ᵐ[volume] HierarchyVelocitySplitting.density q L N strength (μ0 κ))
    (_h1:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) 1 volume)
    (_hTop:∀κ,∀k≤N,∀i,MemLp (μ0 κ k i) ⊤ volume)
    (_hpos:∀κ,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),0≤μ0 κ k i x)
    (_hmass:∀κ,∀k≤N,∀i,(∫x:Plane,μ0 κ k i x)=1)
    (_hc:∀κ,∀k≤N,∀i,HasCompactSupport (μ0 κ k i))
    (_hμ:∀κ,∀k≤N,∀i,AEStronglyMeasurable (Function.uncurry (μ κ k i))
      (((volume:Measure ℝ).restrict (Icc 0 H)).prod (volume:Measure Plane))),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let Tend:=tin+τ*S
    let s0:=tin/τ
    let Sfull:=Tend/τ
    let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
    let νfull:=fun κ=>SourceNormalizationExteriorC1.components 0 τ d (μ κ n)
    let νevent:=fun κ=>SourceNormalizationExteriorC1.components tin τ d (μ κ n)
    let Ae:=fun κ s=>action q L n (μ κ) (time tin τ s)
    let Ue:=fun κ s=>unstable q L n (μ κ) (time tin τ s)
    let Ve:=fun κ s=>stable q L n (μ κ) (time tin τ s)
    let Δ:=fun s=>Ue 1 s-Ue 0 s
    let a:=fun s=>effectiveRate (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)
    let Vevent:=fun κ=>ClusterVarianceDynamics.exteriorField strength (νevent κ)
      (velocity tin τ d (fun t=>canonicalVelocity (Ω κ t)))
    let Wfull:=fun s=>(PrescribedExteriorTransport.sourceDefect strength (νfull 1)
      (ClusterVarianceDynamics.exteriorField strength (νfull 1)
        (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t))))
      (SourceMeanCenter.center (νfull 1)) (deriv (SourceMeanCenter.center (νfull 1)))
      (fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)) s:ℝ)
    let Jpre:=(1/τ)*(∫t in 0..tin,|unstable q L n (μ 1) t|)
    let Jstable:=∫v in 0..Sfull,|stable q L n (μ 1) (time 0 τ v)|
    let Xbudget:=HierarchySourceMidpointScaleC1.offsetConstant Cvar*
      Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q)
    let Ebudget:=4*Cvar*(8192+256)*(Scales.eta q L n)^2
    (∀κ,∀t∈Icc (0:ℝ) Tend,∀k≤N,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (Z κ t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ κ k i t x=0)→
    (∀t∈Ioo (0:ℝ) Tend,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ 1 k l t y≠0→∀i∈Finset.univ.erase l,
        ∀ᵐx∂(volume:Measure Plane),μ 1 k i t x≠0→c*Scales.d q L k≤‖y-x‖)→
    (∀κ,∀t∈Icc (0:ℝ) Tend,axes q L n (μ κ) t∈SourceQuietChartClosure.sourceBox)→
    (∀κ,∀v∈Icc (0:ℝ) Sfull,∀i,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.ball (centers (νfull κ) i v) r→νfull κ i v x=0)→
    (∀t∈Icc (0:ℝ) Tend,(∑i,variance (μ 1 n i t))≤4*Cvar*(Scales.a q L n)^2)→
    ∀Cinit:Plane,∀Uinit θinit:ℝ,|Uinit|≤1/16→
    (∀i,μ0 1 n i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L n)
      (Cinit+d • CenteredGeometry.configuration 1 Uinit 0 θinit 0 i))→
    ∀sEnt cw CW ε hStar b:ℝ,0≤sEnt→0<cw→0<CW→0<ε→0≤hStar→
    (∀s∈Icc (0:ℝ) S,|Ue 0 s|≤b)→Ccoef*b≤1/16→
    (∀s∈Icc (0:ℝ) S,s≤sEnt→|Δ s|≤2*hStar)→
    (∀s∈Icc sEnt S,(cw/2)*ε≤CurrentWeightedDifferenceIntegral.weight a s*Δ s ∧
      CurrentWeightedDifferenceIntegral.weight a s*Δ s≤2*CW*ε)→
    (sEnt≤S→Δ S≤hStar)→
    ((∀κ,AbsolutelyContinuousOnInterval (Ae κ) 0 S ∧ AbsolutelyContinuousOnInterval (Ue κ) 0 S ∧
      AbsolutelyContinuousOnInterval (Ve κ) 0 S) ∧
    AbsolutelyContinuousOnInterval Δ 0 S ∧ ContinuousOn a (Icc (0:ℝ) S) ∧
    Integrable a ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (∀s∈Icc (0:ℝ) S,lambda/2≤a s) ∧
    (∀s∈Ioo (0:ℝ) S,HasDerivAt Δ (a s*Δ s+
      Ue 0 s*(coefficientV (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ve 1 s-Ve 0 s)+
        coefficientA (Ae 1 s,Ue 1 s,Ve 1 s) (Ae 0 s,Ue 0 s,Ve 0 s)*(Ae 1 s-Ae 0 s))+
      HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s-
      HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s) s ∧
      |HierarchySourceUnstableDifferenceC1.residual (Ae 1) (Ue 1) (Ve 1) s|+
        |HierarchySourceUnstableDifferenceC1.residual (Ae 0) (Ue 0) (Ve 0) s|≤
        C*((‖offset q L n (μ 1) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 1)) (Vevent 1) s)*
            (∑i,variance (νevent 1 i s)))+
          (‖offset q L n (μ 0) (time tin τ s)‖^2+τ*Scales.h L^Scales.beta q+
          (8192+SourceExteriorNormIdentification.hessianNorm (2*r) (centers (νevent 0)) (Vevent 0) s)*
            (∑i,variance (νevent 0 i s))))) ∧
    Integrable (fun s=>|Ue 1 s|) ((volume:Measure ℝ).restrict (Icc 0 S)) ∧
    (S<sEnt→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*S) ∧
    (sEnt≤S→(∫s in 0..S,|Ue 1 s|)≤b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))) ∧
    (∀σ∈Icc (0:ℝ) S,
      (∫v in 0..s0+σ,|unstable q L n (μ 1) (time 0 τ v)|)=Jpre+(∫s in 0..σ,|Ue 1 s|)) ∧
    (∀Mpre:ℝ,(∀t∈Icc (0:ℝ) tin,|unstable q L n (μ 1) t|≤Mpre)→Jpre≤Mpre*s0) ∧
    (∀s∈Icc (0:ℝ) S,0≤s0+s ∧ s0+s=time tin τ s/τ) ∧
    RawData q L r Cvar Tend n (μ 1) (Ω 1) ∧
    (∀z∈Icc (0:ℝ) Sfull,(∫v in 0..z,Wfull v)≤HierarchySourceDefectBoundC1.shapeConstant*
      (Jpre+b*S+2*hStar*sEnt+4*CW*hStar/(cw*(lambda/2))+Jstable+Xbudget)+
        256*Scales.h L^Scales.beta q*Tend+Ebudget/τ)) ∧ BudgetData q L r Cvar c tin S sEnt cw CW hStar b n (μ 1) (Ω 1):=by
  obtain ⟨C,hC,Ccoef,hCcoef,hGiven⟩:=HierarchySourceCurrentWeightedDefectC1.prefix_bound
  refine ⟨C,hC,Ccoef,hCcoef,?_⟩
  intro c hcsep hcsepmax H q L δ r Cvar tin S hH hH1 hq hL hScale hδ hδmax hr hrmax hCvar
    n N hnN hMargin htin hS hEnd Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let T:=tin+τ*S
  let Sf:=T/τ
  let Z:=fun κ=>TransportedCanonicalReference.reference H (Ω κ)
  let ν:=SourceNormalizationExteriorC1.components 0 τ d (μ 1 n)
  let Vn:=ClusterVarianceDynamics.exteriorField strength ν (velocity 0 τ d (fun t=>canonicalVelocity (Ω 1 t)))
  let O:=fun v=>τ*SourceActionRotationC0.rotation τ d (μ 1 n) (time 0 τ v)
  let AP:=action q L n (μ 1)
  let UP:=unstable q L n (μ 1)
  let VP:=stable q L n (μ 1)
  let ΞP:=offset q L n (μ 1)
  intro hcarrier hSame hbox hSupp hVariance Cinit Uinit θinit hUinit hDisk
    ent cw CW ε hStar b hent hcw hCW hε hStar0 hQuiet hCoef hEntrance hWeighted hTerminal
  have hP:=hGiven hH hH1 hq hL hScale hδ hδmax hr hrmax hCvar hnN hMargin htin hS hEnd
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 htr hInit h1 hTop hpos hmass hc hμ
    hcarrier hbox hSupp hVariance Cinit Uinit 0 θinit hDisk ent cw CW ε hStar b
    hent hcw hCW hε hStar0 hQuiet hCoef hEntrance hWeighted hTerminal
  have hKeep:=hP
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hRaw,hWbound⟩:=hP
  refine ⟨hKeep,?_⟩
  let J:=(1/τ)*(∫t in 0..tin,|UP t|)+b*S+2*hStar*ent+4*CW*hStar/(cw*(lambda/2))
  change AbsolutelyContinuousOnInterval O 0 Sf ∧
    Integrable (LiteralNormSourceSupport.budget r strength ν Vn O) ((volume:Measure ℝ).restrict (Icc 0 Sf)) ∧
    ∀z∈Icc (0:ℝ) Sf,BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) z) ∧
      SourceRotationBudget.total z r strength ν Vn O≤weightedRhs q L n Cvar c T z J ∧
      ExtendedSourceRotationBudget.total z r strength ν Vn O=ENNReal.ofReal (SourceRotationBudget.total z r strength ν Vn O) ∧
      SourceRotationBudget.total z r strength ν Vn O≤2+HierarchySourceDefectBoundC1.shapeConstant*J+
        HierarchySourceBudgetSmallC1.remainderCoefficient Cvar c*Scales.SourceErrorSmall.cost q L n
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have ht0:0≤T:=add_nonneg htin (mul_nonneg hτ.le hS)
  have hSf0:0≤Sf:=div_nonneg ht0 hτ.le
  have hClock:τ*Sf=T:=mul_div_cancel₀ _ hτ.ne'
  have hEndFull:(0:ℝ)+τ*Sf≤T:=by rw [zero_add,hClock]
  have hTime (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):time 0 τ v∈Icc (0:ℝ) T:=by
    have hh:=mul_le_mul_of_nonneg_left hv.2 hτ.le
    rw [hClock] at hh
    exact ⟨by simpa only [time,zero_add] using mul_nonneg hτ.le hv.1,by simpa only [time,zero_add] using hh⟩
  have hZH:ContDiff ℝ 1 (Z 1):=
    (TransportedCanonicalReference.bounds (M:=(eLpNorm (Ω0 1) 1 volume).toReal+
      (eLpNorm (Ω0 1) (ENNReal.ofReal q) volume).toReal) hH (by linarith only [hq])
      (hflow 1) (hΩtr 1) (hΩ1 1) (hΩTop 1) le_rfl).1
  obtain ⟨θ,hθ⟩:=SourceQuietChartPaths.exists_phase (axes q L n (μ 1)) (Icc (0:ℝ) T) (hbox 1)
  have hCoord (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      |AP t-1|≤1/16 ∧ |UP t|≤1/16 ∧ |VP t|≤1/16 ∧ ‖ΞP t‖≤1/16 ∧
      axes q L n (μ 1) t=FullChartSmooth.inverseTuple ((AP t,UP t,VP t),(θ t,ΞP t)):=hθ t ht
  have hTopNow (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):MemLp (μ 1 n i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow 1) (htr 1 n hnN i)
      (hTop 1 n hnN i) t ⟨ht.1,ht.2.trans hEnd⟩).1
  have hRad (t:ℝ) (ht:t∈Icc (0:ℝ) T):=
    SourceChartPhysicalRadiusC1.bound_at hd (fun i=>μ 1 n i t) (hTopNow t ht)
      (fun _=>Z 1 t+(Scales.R L n:Plane)) (fun _=>δ*Scales.R L n) (hcarrier 1 t ht n hnN)
      (hCoord t ht).1 (hCoord t ht).2.1 (hCoord t ht).2.2.1 (hCoord t ht).2.2.2.1 (hCoord t ht).2.2.2.2
  have hChartPhys (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      CenteredChart.axesCLM (fun i=>d⁻¹ • center (μ 1 n i t))=
        FullChartSmooth.inverseTuple ((AP t,UP t,VP t),(θ t,ΞP t)):=by
    have hm:(fun i=>center (CanonicalSpatialRescaling.density d 1 (μ 1 n i t)))=
      (fun i=>d⁻¹ • center (μ 1 n i t)):=funext (fun i=>(hRad t ht).1 i |>.2.2)
    rw [←hm]
    exact (hCoord t ht).2.2.2.2
  have hCenters (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i:Fin 4):
      centers (μ 1 n) i t∈Metric.closedBall (Z 1 t+(Scales.R L n:Plane)) (δ*Scales.R L n):=by
    have htH:t∈Icc (0:ℝ) H:=⟨ht.1,ht.2.trans hEnd⟩
    have hp:=ActiveTransportTransfer.properties_of_original_transport ((hflow 1).inverse_at t htH)
      (htr 1 n hnN i t htH) (memLp_one_iff_integrable.mp (h1 1 n hnN i)) (hpos 1 n hnN i)
    exact (SourceProbabilityCentroidBall.centroid_mem_closedBall
      (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow 1) (htr 1 n hnN i)
        (h1 1 n hnN i) t htH).1 (hTopNow t ht i) hp.2.1 (hp.2.2.trans (hmass 1 n hnN i))
      (mul_nonneg hδ.le (Scales.R_pos L n).le) (hcarrier 1 t ht n hnN i)).2.2
  let AF:=fun v=>AP (time 0 τ v)
  let UF:=fun v=>UP (time 0 τ v)
  let VF:=fun v=>VP (time 0 τ v)
  let ΘF:=fun v=>θ (time 0 τ v)
  let ΞF:=fun v=>ΞP (time 0 τ v)
  have hChartN (v:ℝ) (hv:v∈Icc (0:ℝ) Sf):CenteredChart.axesCLM (fun i=>centers ν i v)=
      FullChartSmooth.inverseTuple ((AF v,UF v,VF v),(ΘF v,ΞF v)):=
    (hCoord _ (hTime v hv)).2.2.2.2
  have hPoint (t:ℝ) (ht:t∈Icc (0:ℝ) T) (i j:Fin 4) (hji:j≠i):
      c*d≤‖centers (μ 1 n) i t-centers (μ 1 n) j t‖:=by
    have hh:=OffsetErrors.configuration_reconstruction (fun k=>d⁻¹ • centers (μ 1 n) k t)
    have hi:=congrFun hh i
    have hj:=congrFun hh j
    have hp:CenteredChart.axesCLM (fun k=>d⁻¹ • centers (μ 1 n) k t)=
      FullChartSmooth.inverseTuple ((AP t,UP t,VP t),(θ t,ΞP t)):=hChartPhys t ht
    rw [hp] at hi hj
    have hs:(1/2:ℝ)≤‖d⁻¹ • centers (μ 1 n) i t-d⁻¹ • centers (μ 1 n) j t‖:=by
      rw [←hi,←hj,add_sub_add_left_eq_sub]
      exact (CenteredGeometry.source_box_geometry _ _ _ _ _ (hCoord t ht).1
        (hCoord t ht).2.1 (hCoord t ht).2.2.1 (hCoord t ht).2.2.2.1).2.2 i j hji.symm
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le] at hs
    have hs':(1/2:ℝ)≤‖centers (μ 1 n) i t-centers (μ 1 n) j t‖/d:=by
      simpa only [div_eq_mul_inv,mul_comm] using hs
    exact (mul_le_mul_of_nonneg_right hcsepmax hd.le).trans ((le_div_iff₀ hd).mp hs')
  have hε (i:Fin 4):|strength i|=1:=by fin_cases i <;> norm_num [strength]
  have hf:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω 1 t)) (X 1) (Y 1):=
    (hflow 1).restrict ht0 hEnd
  have htrT (k:ℕ) (hk:k≤N) (i:Fin 4):Flow.ExactTransportOn T (μ 1 k i) (μ0 1 k i) (X 1):=
    (htr 1 k hk i).restrict hEnd
  have hμT (k:ℕ) (hk:k≤N) (i:Fin 4):AEStronglyMeasurable (Function.uncurry (μ 1 k i))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)):=
    IntervalFlowRestriction.aestronglyMeasurable_spacetime_restrict (hμ 1 k hk i) hEnd
  have hInstant:=HierarchySourceInstantaneousBudgetC1.bound ht0 hq hL hScale hδ.le hδmax hr hnN hMargin
    strength hε hZH.continuous.continuousOn hf ((hΩtr 1).restrict hEnd) (μ 1) (μ0 1) htrT
    (hInit 1) (h1 1) (hTop 1) (hpos 1) (hmass 1) (hcarrier 1) hCenters 0 Sf (by norm_num) hSf0 hEndFull
    (fun v hv=>⟨AF v,UF v,VF v,ΘF v,ΞF v,(hCoord _ (hTime v hv)).1,
      (hCoord _ (hTime v hv)).2.1,(hCoord _ (hTime v hv)).2.2.1,hChartN v hv⟩)
  have hBdd (z:ℝ) (hz:z∈Icc (0:ℝ) Sf):BddAbove (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) z):=
    hInstant.2.1.mono (image_mono (Icc_subset_Icc le_rfl hz.2))
  have hSup (z:ℝ) (hz:z∈Icc (0:ℝ) Sf):
      sSup (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) z)≤2+64*(Scales.h L)^2:=by
    apply csSup_le (show (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) z).Nonempty from
      ⟨_,0,⟨le_rfl,hz.1⟩,rfl⟩)
    rintro _ ⟨v,hv,rfl⟩
    exact (hInstant.1 v ⟨hv.1,hv.2.trans hz.2⟩).2.2.2
  have hF:0≤HierarchySourceDefectBoundC1.shapeConstant:=
    (by norm_num : (0:ℝ)≤1).trans HierarchySourceDefectBoundC1.one_le_shapeConstant
  have hJ:0≤J:=by
    have hb:0≤b:=(abs_nonneg _).trans (hQuiet 0 ⟨le_rfl,hS⟩)
    have hp:0≤(1/τ)*(∫t in 0..tin,|UP t|):=mul_nonneg (div_nonneg (by norm_num) hτ.le)
      (intervalIntegral.integral_nonneg_of_ae_restrict htin (Eventually.of_forall (fun t=>abs_nonneg _)))
    have hlam:0<lambda:=lambda_pos
    dsimp only [J]
    positivity
  have hL0:0≤L:=(Real.log_nonneg (by norm_num : (1:ℝ)≤8)).trans hL
  by_cases ht:T=0
  · have hs:Sf=0:=by dsimp only [Sf];rw [ht,zero_div]
    have hConst:AbsolutelyContinuousOnInterval (fun _:ℝ=>O 0) 0 Sf:=
      (contDiff_const : ContDiff ℝ 1 (fun _:ℝ=>O 0)).contDiffOn.absolutelyContinuousOnInterval
    have hO:AbsolutelyContinuousOnInterval O 0 Sf:=
      absolutelyContinuousOnInterval_congr hConst (fun v hv=>by
        have hv0:v=0:=by simpa only [hs,uIcc_self,mem_singleton_iff] using hv
        rw [hv0])
    have hBI:Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 Sf)):=by
      simp only [hs,Icc_self,Measure.restrict_singleton,measure_singleton,zero_smul,integrable_zero_measure]
    refine ⟨hO,hBI,?_⟩
    intro z hz
    have hz0:z=0:=by rw [hs] at hz;exact le_antisymm hz.2 hz.1
    have hX:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar:=(sq_nonneg _).trans (le_max_right _ _)
    have hN:0≤65856+131072/c:=by positivity
    have hExtra:2+64*(Scales.h L)^2≤weightedRhs q L n Cvar c T z J:=by
      dsimp only [weightedRhs]
      rw [ht,hz0]
      simp only [mul_zero,add_zero]
      have hx:0≤Scales.h L^Scales.beta q:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
      have hw:0≤HierarchySourceMidpointScaleC1.offsetConstant Cvar*
          Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q):=
        mul_nonneg (mul_nonneg hX (Real.rpow_pos_of_pos (Scales.h_pos L) _).le)
          (Real.rpow_pos_of_pos (Scales.R_pos L n) _).le
      have he:0≤4*Cvar*(8192+256)*(Scales.eta q L n)^2/Scales.tau q L n:=by positivity
      nlinarith only [mul_nonneg hN hx,mul_nonneg hF (add_nonneg hJ hw),he]
    have htB:SourceRotationBudget.total z r strength ν Vn O≤weightedRhs q L n Cvar c T z J:=by
      have hsB:=(hSup z hz).trans hExtra
      change sSup _+(∫v in 0..z,LiteralNormSourceSupport.budget r strength ν Vn O v)≤_
      rw [hz0,intervalIntegral.integral_same,add_zero]
      simpa only [hz0] using hsB
    refine ⟨hBdd z hz,htB,FiniteSourceBudgetEquivalence.total_eq_ofReal hz.1 strength ν Vn O
      (hBI.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hz.2) le_rfl)) (hBdd z hz),?_⟩
    exact htB.trans (weighted_rhs_le n hq hL0 hCvar hcsep (hEnd.trans hH1)
      (by rw [hz0,ht,mul_zero]))
  · have htpos:0<T:=lt_of_le_of_ne ht0 (Ne.symm ht)
    have hNorm:=HierarchySourceLiteralNormCostC1.cost_bound htpos (hEnd.trans hH1) hq hL hScale hδ.le hδmax
      hcsep (hcsepmax.trans (by norm_num)) hr hnN hMargin strength hε
      hZH.contDiffOn.absolutelyContinuousOnInterval hZH.contDiffOn hf ((hΩtr 1).restrict hEnd)
      (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT (hInit 1) (h1 1) (hTop 1) (hpos 1) (hmass 1)
      (hc 1) hμT (hcarrier 1) hCenters hPoint hSame
    have hRotation:=HierarchySourceRotationIntegralC1.prefix_variation htpos (hEnd.trans hH1) hq hL hScale
      hδ hδmax hCvar hr hrmax hnN hMargin hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1)
      (μ 1) (μ0 1) htrT (hInit 1) (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1) hμT (Z 1)
      hZH.continuous.continuousOn (hcarrier 1) hCenters (fun t ht=>(hRad t ht).2)
      hVariance Cinit Uinit 0 θinit hDisk (hSupp 1)
      (fun v hv=>⟨AF v,UF v,VF v,ΘF v,ΞF v,(hCoord _ (hTime v hv)).1,
        (hCoord _ (hTime v hv)).2.1,(hCoord _ (hTime v hv)).2.2.1,(hCoord _ (hTime v hv)).2.2.2.1,hChartN v hv⟩)
    have hStable:=HierarchySourceStableBoundC1.bound htpos (hEnd.trans hH1) hq hL hScale hδ hδmax hCvar hr hrmax
      hnN hMargin hf ((hΩtr 1).restrict hEnd) (hΩ1 1) (hΩTop 1) (μ 1) (μ0 1) htrT
      (hInit 1) (h1 1) (hTop 1) (hpos 1) (hmass 1) (hc 1) hμT (Z 1) hZH.continuous.continuousOn
      (hcarrier 1) hCenters (fun t ht=>(hRad t ht).2) hVariance Cinit Uinit θinit hUinit hDisk
      (hSupp 1) AF UF VF ΘF ΞF (fun v hv=>(hCoord _ (hTime v hv)).1)
      (fun v hv=>(hCoord _ (hTime v hv)).2.1) (fun v hv=>(hCoord _ (hTime v hv)).2.2.1)
      (fun v hv=>(hCoord _ (hTime v hv)).2.2.2.1) hChartN
    obtain ⟨_,_,_,_,_,_,_,_,_,hVCost⟩:=hStable
    have hVBound:(∫v in 0..Sf,|VF v|)≤HierarchySourceStableBoundC1.stableConstant Cvar*
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*T:=by
      have hv:=hVCost Sf ⟨hSf0,le_rfl⟩
      change (∫v in 0..Sf,|VF v|)≤HierarchySourceStableBoundC1.stableConstant Cvar*
        (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*(τ*Sf) at hv
      rwa [hClock] at hv
    have hAllRot:=hRotation Sf ⟨hSf0,le_rfl⟩
    have hNI:Integrable (SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn)
        ((volume:Measure ℝ).restrict (Icc 0 Sf)):=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hSf0).mp (hNorm 0 Sf (by norm_num) hSf0 hEndFull).1
    have hBI:Integrable (LiteralNormSourceSupport.budget r strength ν Vn O)
        ((volume:Measure ℝ).restrict (Icc 0 Sf)):=by
      change Integrable (fun v=>SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn v+
        |deriv O v|+(PrescribedExteriorTransport.sourceDefect strength ν Vn
          (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ)) _
      simpa only [Pi.add_apply] using! (hNI.add hAllRot.2.1).add hRaw.1
    refine ⟨hAllRot.1,hBI,?_⟩
    intro z hz
    have hzClock:τ*z≤T:=(mul_le_mul_of_nonneg_left hz.2 hτ.le).trans_eq hClock
    have hNP:=hNorm 0 z (by norm_num) hz.1 (by simpa only [zero_add] using hzClock)
    have hRP:=hRotation z hz
    have hWIP:IntervalIntegrable (fun v=>(PrescribedExteriorTransport.sourceDefect strength ν Vn
        (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ)) volume 0 z:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr
        (hRaw.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hz.2) le_rfl))
    have hDIP:IntervalIntegrable (fun v=>|deriv O v|) volume 0 z:=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr hRP.2.1
    have hWP:(∫v in 0..z,(PrescribedExteriorTransport.sourceDefect strength ν Vn
        (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ))≤
        HierarchySourceDefectBoundC1.shapeConstant*(J+
          HierarchySourceStableBoundC1.stableConstant Cvar*
            (Scales.h L^Scales.beta q+(Scales.eta q L n)^2/τ)*T+
          HierarchySourceMidpointScaleC1.offsetConstant Cvar*Scales.h L^(2*Scales.beta q-1)*Scales.R L n^(4*Scales.alpha q))+
          256*Scales.h L^Scales.beta q*T+4*Cvar*(8192+256)*(Scales.eta q L n)^2/τ:=
      (hWbound z hz).trans (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hVBound) le_rfl) hF) le_rfl) le_rfl)
    have hTot:SourceRotationBudget.total z r strength ν Vn O≤weightedRhs q L n Cvar c T z J:=by
      change sSup (SourceRotationBudget.instantaneous r ν Vn O '' Icc (0:ℝ) z)+
        (∫v in 0..z,SourceNormalizedNormCostC1.cost (2*r) strength (centers ν) Vn v+|deriv O v|+
          (PrescribedExteriorTransport.sourceDefect strength ν Vn
            (SourceMeanCenter.center ν) (deriv (SourceMeanCenter.center ν)) O v:ℝ))≤_
      rw [intervalIntegral.integral_add (hNP.1.add hDIP) hWIP,intervalIntegral.integral_add hNP.1 hDIP]
      dsimp only [weightedRhs]
      linarith only [hSup z hz,hNP.2,hRP.2.2,hWP]
    refine ⟨hBdd z hz,hTot,FiniteSourceBudgetEquivalence.total_eq_ofReal hz.1 strength ν Vn O
      (hBI.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hz.2) le_rfl)) (hBdd z hz),?_⟩
    exact hTot.trans (weighted_rhs_le n hq hL0 hCvar hcsep (hEnd.trans hH1) hzClock)

end EulerLean.Patch.HierarchySourceCurrentWeightedTotalBudgetC1
