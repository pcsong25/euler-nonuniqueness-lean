import EulerLean.Patch.HierarchyWienerPhysicalFieldComparisonC1
import EulerLean.Patch.HierarchyNonselfGradientNormSplitC1
import EulerLean.Patch.IntervalClusterEnergy

/-!
# Actual matched lower-source raw gradient estimate

Source PDF47--48, the graph terms in(5.12)--(5.13). One uniform technical
constant choice selects ONE finite family of actual donor graphs BEFORE
the receiver, time and offset. Donors are ONLY j<n, on their OWN tau_j
clocks; initial disks and a fixed common matched-stage allowance remain
honest original data. Other stages and the two cutoffs remain distinct.

Current probability/weighted first moments, actual centroid localization,
whole receiver clearances, original rows and FD and raw finiteness precede
the finite field identity and raw infinity bound. The same offset cancels
exactly from each relative centroid displacement. THREE companions remain.
No incoming History/graph/jet/relative envelope, future crossing, temporal
partial-norm claim, neutral-tail bound or coupled5.22 closure is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerGradientBoundC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open scoped ENNReal Topology

/-- OUTPUT-only exact donor comparison, with original time and actual graphs. -/
def DonorData {q L T κ Λ J R M C τStar:ℝ} (hκ:0<κ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (j:ℕ) (l:Fin 4) (G:Fin 2→ℝ→Space ℤ):Prop :=
      let d:=Scales.d q L j
      let τ:=Scales.tau q L j
      let ν:=fun b s=>CanonicalSpatialRescaling.density d 1 (μ b j l (time 0 τ s))
      let Vn:=fun b=>velocity 0 τ d (fun t=>HierarchyVelocitySplitting.nonself q L (N b) j l ε (fun j l=>μ b j l t))
      SourceDifferenceEstimate.Conclusion (η:=Scales.eta q L j) (H:=min (T/τ) τStar)
        (ε:=ε l) (Λ:=Λ) (J:=J) (R:=R) (M:=M) (C:=C) hκ ν Vn G ∧
      let Hcmp:=min (T/τ) τStar
      let Δ:=TranslatedGradientDifference.norm R (Vn 0) (Vn 1)
        (MaterialDiskForcingTime.firstMoment (ν 0)) (MaterialDiskForcingTime.firstMoment (ν 1))
      let D:=fun s=>wienerNorm (κ/2-Λ*s) 1
        (coefficients (weight (κ/4) 1) (G 0 (s/(Scales.eta q L j)^2)-G 1 (s/(Scales.eta q L j)^2)))
      ContinuousOn Δ (Icc 0 Hcmp) ∧ IntervalIntegrable Δ volume 0 Hcmp ∧
      (∀s∈Icc (0:ℝ) Hcmp,D s≤C*(∫u in 0..s,Δ u)) ∧
      ∀s:Icc (0:ℝ) Hcmp,∀ell:ℝ,0<ell→4*Scales.a q L j≤ell→
        ∀x₁ x₂:Plane,ell≤‖x₁-center (μ 0 j l (time 0 τ s))‖→
        ell≤‖x₂-center (μ 1 j l (time 0 τ s))‖→
        HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison (d:=d) (η:=Scales.eta q L j) (κ:=κ) (Λ:=Λ)
          (fun b u=>μ b j l (time 0 τ u)) G s (Scales.Gamma q L j*ε l) ell x₁ x₂

/-- Literal finite displacement/graph sum, with physical signed circulations. -/
def lowerRhs {n:ℕ} (q L κ Λ σObs:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (k:Fin n) (i:Fin 4) (t:ℝ):ℝ :=
  let b:=fun a j l=>center (μ a j l t)
  let ell:=fun j:Fin n=>if j=k then σObs*Scales.d q L k/2 else max (Scales.R L k) (Scales.R L j)/2
  let D:=fun (j:Fin n) (l:Fin 4)=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let term:=fun (j:Fin n) (l:Fin 4)=>|Scales.Gamma q L j*ε l| *
    ((16/(ell j)^3)*‖(b 0 k i-b 0 j l)-(b 1 k i-b 1 j l)‖+
      (4224*(Scales.a q L j)^2/(ell j)^4)*D j l)
  (∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)+∑l∈Finset.univ.erase i,term k l

/-- OUTPUT-only original receiver fields, genuine FD/raw finiteness and bound. -/
def ReceiverBound {n:ℕ} (q L κ Λ σObs:ℝ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (G:Fin n→Fin 4→Fin 2→ℝ→Space ℤ)
    (k:Fin n) (i:Fin 4) (t:ℝ):Prop :=
  let r:=Scales.d q L k*(σObs/4)
  let b:=fun a=>center (μ a k i t)
  let low:=fun a=>HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ a j l t)
  let A:=fun w=>fderiv ℝ (low 0) (b 0+w)-fderiv ℝ (low 1) (b 1+w)
  let m:Measure Plane:=volume.restrict (Metric.ball (0:Plane) r)
  (∀a,∀w∈Metric.closedBall (0:Plane) r,DifferentiableAt ℝ (low a) (b a+w)) ∧
  ContinuousOn A (Metric.closedBall (0:Plane) r) ∧ MemLp A ⊤ m ∧ eLpNorm A ⊤ m<⊤ ∧
  eLpNorm A ⊤ m≤ENNReal.ofReal (lowerRhs q L κ Λ σObs ε μ G k i t) ∧
  (eLpNorm A ⊤ m).toReal≤lowerRhs q L κ Λ σObs ε μ G k i t

private theorem lower_eq {n:ℕ} (q L:ℝ) (k:Fin n) (i:Fin 4) (ε:Fin 4→ℝ)
    (μ:ℕ→Fin 4→Plane→ℝ) (x:Plane):
    HierarchyVelocitySplitting.nonself q L (n-1) k i ε μ x=
      (∑j∈Finset.univ.erase k,HierarchyVelocitySplitting.configuration q L ε μ j x)+
        ∑l∈Finset.univ.erase i,(Scales.Gamma q L k*ε l) • canonicalVelocity (μ k l) x:=by
  classical
  have hn:n-1+1=n:=Nat.sub_add_cancel (Nat.succ_le_of_lt ((Nat.zero_le k.val).trans_lt k.isLt))
  change (∑j∈(Finset.range (n-1+1)).erase (k:ℕ),_)+_= _
  rw [hn]
  congr 1
  rw [Finset.sum_erase_eq_sub (Finset.mem_range.mpr k.isLt),Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  exact congrArg (fun z:Plane=>z-HierarchyVelocitySplitting.configuration q L ε μ k x)
    (Fin.sum_univ_eq_sum_range (fun j=>HierarchyVelocitySplitting.configuration q L ε μ j x) n).symm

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
        ∀(k:Fin n)(i:Fin 4),∀t∈Icc (0:ℝ) T,
          (∀j:Fin n,t/Scales.tau q L j≤τStar)→
        ReceiverBound q L κ Λ σObs ε μ G k i t :=by
  dsimp only
  classical
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hCompare⟩:=
    HierarchyWienerPhysicalFieldComparisonC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  have hjN (j:Fin n) (a:Fin 2):j.val≤N a:=j.isLt.le.trans (hnN a)
  have hCent (a:Fin 2) (j:ℕ) (hj:j≤N a) (l:Fin 4) (t:ℝ) (ht:t∈Icc (0:ℝ) T):
      Integrable (fun y:Plane=>μ a j l t y • y) volume ∧
      center (μ a j l t)∈Metric.closedBall
        (TransportedCanonicalReference.reference (H a) (Ω a) t+(Scales.R L j:Plane)) (δ*Scales.R L j):=by
    have hp:=IntervalClusterEnergy.transported_patch_properties (hT.trans_le (hTH a)) (hflow a)
      (htr a j hj l) (h1 a j hj l) (hTop a j hj l) (hpos a j hj l) (hmass a j hj l)
      (t:=t) ⟨ht.1,ht.2.trans (hTH a)⟩
    have hh:=SourceProbabilityCentroidBall.centroid_mem_closedBall hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
      (mul_nonneg hδ (Scales.R_pos L j).le) (hcarrier a t ht j hj l)
    exact ⟨hh.1,hh.2.2⟩
  have hExists (j:Fin n) (l:Fin 4):∃Gj:Fin 2→ℝ→Space ℤ,
      DonorData (q:=q) (L:=L) (T:=T) (κ:=κ) (Λ:=Λ) (J:=J) (R:=σObs/4)
        (M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap))
        (C:=C) (τStar:=τStar) hκ N ε μ j l Gj:=by
    exact hCompare hT hTH hq hL hScale hδ hδmax hMargin (hjN j) (hη j) ε hε l
      hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi (fun a t ht=>hMatched a t ht j)
      htr hInit h1 hTop hpos hmass hCS hμ
      (fun a t ht=>(hCent a j (hjN j a) l t ht).2) hsep hcarrier hLocal (fun a=>b0 a j l)
      (fun a=>hDisk a j l)
  choose G hG using hExists
  refine ⟨G,hG,?_⟩
  intro k i t ht hClockAll
  dsimp only [ReceiverBound]
  let d:=Scales.d q L k
  let τ:=Scales.tau q L k
  let b:=fun a (j:ℕ) l=>center (μ a j l t)
  let r:=d*(σObs/4)
  let low:=fun a=>HierarchyVelocitySplitting.nonself q L (n-1) k i ε (fun j l=>μ a j l t)
  let A:=fun w=>fderiv ℝ (low 0) (b 0 k i+w)-fderiv ℝ (low 1) (b 1 k i+w)
  let m:Measure Plane:=volume.restrict (Metric.ball (0:Plane) r)
  let ell:=fun j:Fin n=>if j=k then σObs*d/2 else max (Scales.R L k) (Scales.R L j)/2
  let D:=fun (j:Fin n) (l:Fin 4)=>wienerNorm (κ/2-Λ*(t/Scales.tau q L j)) 1
    (coefficients (weight (κ/4) 1)
      (G j l 0 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)-G j l 1 ((t/Scales.tau q L j)/(Scales.eta q L j)^2)))
  let term:=fun (j:Fin n) (l:Fin 4)=>|Scales.Gamma q L j*ε l| *
    ((16/(ell j)^3)*‖(b 0 k i-b 0 j l)-(b 1 k i-b 1 j l)‖+
      (4224*(Scales.a q L j)^2/(ell j)^4)*D j l)
  let rhs:ℝ:=(∑j∈Finset.univ.erase k,∑l:Fin 4,term j l)+∑l∈Finset.univ.erase i,term k l
  let F:=fun a (j:Fin n) l=>canonicalVelocity (fun y=>Scales.Gamma q L j*ε l*μ a j l t y)
  have hd:0<d:=Scales.d_pos q L k
  have hτ:0<τ:=Scales.tau_pos q L k
  have hr:0<r:=mul_pos hd (div_pos hObs (by norm_num))
  have hσHi:σObs≤1:=by
    simpa only [hMatched 0 t ht k] using hσhi 0 t ht k (hjN k 0)
  have hObsMargin:Scales.h L*σObs/4≤δ:=by
    calc
      _≤Scales.h L/4:=div_le_div_of_nonneg_right
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hσHi (Scales.h_pos L).le) (by norm_num)
      _≤Scales.h L/2:=div_le_div_of_nonneg_left (Scales.h_pos L).le (by norm_num) (by norm_num)
      _≤δ:=hMargin
  have hrMacro:r≤δ*Scales.R L k:=by
    convert NonselfCentroidBallSpatial.observation_radius_le hq
      (Scales.L_pos_of_log_eight_le hL).le hObs.le hObsMargin k using 1;ring
  have hComp:r+σObs*d/32<σObs*d:=by
    calc
      _=(1/4+1/32:ℝ)*(σObs*d):=by ring
      _<1*(σObs*d):=mul_lt_mul_of_pos_right (by norm_num) (mul_pos hObs hd)
      _=σObs*d:=one_mul _
  have hQuery (a:Fin 2):time 0 τ (t/τ)∈Icc (0:ℝ) (H a):=by
    simpa only [time,zero_add,τ,mul_div_cancel₀ _ hτ.ne'] using ⟨ht.1,ht.2.trans (hTH a)⟩
  have hSepQuery (a:Fin 2):∀l∈Finset.univ.erase i,σObs*d≤
      ‖center (μ a k i (time 0 τ (t/τ)))-center (μ a k l (time 0 τ (t/τ)))‖:=by
    simpa only [hMatched a t ht k,time,zero_add,τ,mul_div_cancel₀ _ hτ.ne',centroid,CorrectedEnergyStatic.center] using
      hsep a t ht k (hjN k a) i
  have hLocalQuery (a:Fin 2):∀l∈Finset.univ.erase i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (center (μ a k l (time 0 τ (t/τ)))) (σObs*d/32)→μ a k l (time 0 τ (t/τ)) y=0:=by
    intro l _
    simpa only [hMatched a t ht k,time,zero_add,τ,mul_div_cancel₀ _ hτ.ne',centroid,CorrectedEnergyStatic.center] using
      hLocal a t ht k (hjN k a) l
  have hNorm:=HierarchyNonselfGradientNormSplitC1.at_time hL hδ hδmax
    (by positivity:0<σObs/4) hrMacro hComp k.isLt N hnN i ε hflow hΩtr hΩ1 hΩTop
    μ μ0 htr hInit h1 hTop hpos hmass (t/τ) hQuery
    (fun a=>TransportedCanonicalReference.reference (H a) (Ω a) t)
    (fun a j hj l=>by simpa only [time,zero_add,τ,mul_div_cancel₀ _ hτ.ne'] using hcarrier a t ht j hj l)
    hSepQuery hLocalQuery
  have hAC:ContinuousOn A (Metric.closedBall (0:Plane) r):=by
    simpa only [A,low,b,time,zero_add,τ,mul_div_cancel₀ _ hτ.ne'] using hNorm.1
  have hAI:MemLp A ⊤ m:=by
    simpa only [A,low,b,time,zero_add,τ,mul_div_cancel₀ _ hτ.ne'] using hNorm.2.2.2.1
  have hAF:eLpNorm A ⊤ m<⊤:=hAI.2
  have hMacro (a:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      b a k i+w∈Metric.closedBall
        (TransportedCanonicalReference.reference (H a) (Ω a) t+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have hw':‖w‖≤r:=by simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hw
    have hb:=Metric.mem_closedBall.mp (hCent a k (hjN k a) i t ht).2
    rw [dist_eq_norm] at hb
    calc
      _≤‖b a k i-(TransportedCanonicalReference.reference (H a) (Ω a) t+(Scales.R L k:Plane))‖+‖w‖:=by
        rw [add_sub_right_comm];exact norm_add_le _ _
      _≤δ*Scales.R L k+r:=add_le_add hb hw'
      _≤δ*Scales.R L k+δ*Scales.R L k:=add_le_add le_rfl hrMacro
      _=2*δ*Scales.R L k:=by ring
  have hell (j:Fin n):0<ell j:=by
    by_cases hj:j=k
    · simp only [ell,if_pos hj];exact half_pos (mul_pos hObs hd)
    · simp only [ell,if_neg hj];exact half_pos ((Scales.R_pos L k).trans_le (le_max_left _ _))
  have hησ (j:Fin n):Scales.eta q L j≤σObs/64:=by
    have hh:Scales.eta q L j≤(σObs/4)/16:=(hη j).le.trans hη0.2.le
    simpa only [div_div,show (4:ℝ)*16=64 by norm_num] using hh
  have hη64 (j:Fin n):Scales.eta q L j≤1/64:=
    (hησ j).trans (div_le_div_of_nonneg_right hσHi (by norm_num))
  have hdR (j:Fin n):Scales.d q L j≤Scales.R L j:=by
    have hH:Scales.h L≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Scales.L_pos_of_log_eight_le hL).le)
    exact (NonselfCentroidBallSpatial.d_le_h_mul_radius hq (Scales.L_pos_of_log_eight_le hL).le j).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hH (Scales.R_pos L j).le)
  have hFar (j:Fin n):4*Scales.a q L j≤ell j:=by
    by_cases hj:j=k
    · subst j
      simp only [ell,if_pos rfl]
      calc
        _≤4*(d*(σObs/64)):=by
          dsimp only [Scales.a];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hησ k) hd.le) (by norm_num)
        _=(σObs*d)/16:=by ring
        _≤(σObs*d)/2:=div_le_div_of_nonneg_left (mul_pos hObs hd).le (by norm_num) (by norm_num)
    · simp only [ell,if_neg hj]
      calc
        _≤4*(Scales.R L j*(1/64)):=by
          dsimp only [Scales.a]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hdR j) (hη64 j) (Scales.eta_pos q L j).le (Scales.R_pos L j).le) (by norm_num)
        _=Scales.R L j/16:=by ring
        _≤Scales.R L j/2:=div_le_div_of_nonneg_left (Scales.R_pos L j).le (by norm_num) (by norm_num)
        _≤max (Scales.R L k) (Scales.R L j)/2:=div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  have hClear (a:Fin 2) (j:Fin n) (l:Fin 4) (hjl:j≠k∨l≠i) (w:Plane)
      (hw:w∈Metric.closedBall (0:Plane) r):ell j≤‖b a k i+w-b a j l‖:=by
    by_cases hj:j=k
    · subst j
      have hl:l∈Finset.univ.erase i:=Finset.mem_erase.mpr ⟨hjl.resolve_left (not_not.mpr rfl),Finset.mem_univ _⟩
      have hs:σObs*d≤‖b a k i-b a k l‖:=by
        simpa only [hMatched a t ht k,b,d,centroid,CorrectedEnergyStatic.center] using hsep a t ht k (hjN k a) i l hl
      have hw':‖w‖≤r:=by simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hw
      have hh:=norm_sub_le_norm_sub_add_norm_sub (b a k i) (b a k i+w) (b a k l)
      have hStep:σObs*d≤r+‖b a k i+w-b a k l‖:=
        hs.trans (hh.trans (add_le_add (by simpa only [sub_add_cancel_left,norm_neg] using hw') le_rfl))
      have hRem:r+σObs*d/2≤σObs*d:=by
        calc
          _=(3/4:ℝ)*(σObs*d):=by dsimp only [r];ring
          _≤1*(σObs*d):=mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hObs hd).le
          _=σObs*d:=one_mul _
      have hh:σObs*d/2≤‖b a k i+w-b a k l‖:=
        (add_le_add_iff_left r).mp (hRem.trans hStep)
      simpa only [ell,if_pos rfl] using hh
    · have hp:=StoppedHierarchySeparation.ball_gap hL hδ hδmax (Ne.symm (fun he=>hj (Fin.ext he)))
        (TransportedCanonicalReference.reference (H a) (Ω a) t) (b a k i+w) (b a j l)
        (hMacro a w hw) (hCent a j (hjN j a) l t ht).2
      simpa only [ell,if_neg hj] using hp
  have hPointData (j:Fin n) (l:Fin 4) (hjl:j≠k∨l≠i) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      (∀a,DifferentiableAt ℝ (F a j l) (b a k i+w)) ∧
      ‖fderiv ℝ (F 0 j l) (b 0 k i+w)-fderiv ℝ (F 1 j l) (b 1 k i+w)‖≤term j l:=by
    have hτj:0<Scales.tau q L j:=Scales.tau_pos q L j
    have hs:t/Scales.tau q L j∈Icc (0:ℝ) (min (T/Scales.tau q L j) τStar):=
      ⟨div_nonneg ht.1 hτj.le,le_min (div_le_div_of_nonneg_right ht.2 hτj.le) (hClockAll j)⟩
    have hp:=(hG j l).2.2.2.2 ⟨t/Scales.tau q L j,hs⟩ (ell j) (hell j) (hFar j)
      (b 0 k i+w) (b 1 k i+w) (by simpa only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] using hClear 0 j l hjl w hw)
      (by simpa only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] using hClear 1 j l hjl w hw)
    dsimp only [HierarchyWienerPhysicalFieldComparisonC1.PhysicalComparison] at hp
    simp only [time,zero_add,mul_div_cancel₀ _ hτj.ne'] at hp
    rcases hp with ⟨_,_,_,_,_,_,_,_,hF0,hF1,_,_,_,hGrad,_⟩
    refine ⟨fun a=>by fin_cases a <;> assumption,?_⟩
    have hDisp:((b 0 k i+w)-b 0 j l)-((b 1 k i+w)-b 1 j l)=
        (b 0 k i-b 0 j l)-(b 1 k i-b 1 j l):=by
      rw [add_sub_right_comm (b 0 k i) w (b 0 j l),
        add_sub_right_comm (b 1 k i) w (b 1 j l),add_sub_add_right_eq_sub]
    change ‖fderiv ℝ (F 0 j l) (b 0 k i+w)-fderiv ℝ (F 1 j l) (b 1 k i+w)‖≤
      |Scales.Gamma q L j*ε l| *((16/(ell j)^3)*‖((b 0 k i+w)-b 0 j l)-((b 1 k i+w)-b 1 j l)‖+
        (4224*(Scales.d q L j*Scales.eta q L j)^2/(ell j)^4)*D j l) at hGrad
    rw [hDisp] at hGrad
    exact hGrad
  have hField (a:Fin 2) (j:Fin n) (l:Fin 4):F a j l=(fun x=>(Scales.Gamma q L j*ε l) • canonicalVelocity (μ a j l t) x):=by
    funext x
    simp only [F,canonicalVelocity,mul_smul,integral_smul]
  have hLow (a:Fin 2):low a=(fun x=>(∑j∈Finset.univ.erase k,∑l:Fin 4,F a j l x)+
      ∑l∈Finset.univ.erase i,F a k l x):=by
    funext x
    dsimp only [low]
    rw [lower_eq q L k i ε (fun j l=>μ a j l t) x]
    simp only [HierarchyVelocitySplitting.configuration,hField]
  have hJet (a:Fin 2) (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):
      HasFDerivAt (low a)
        ((∑j∈Finset.univ.erase k,∑l:Fin 4,fderiv ℝ (F a j l) (b a k i+w))+
          ∑l∈Finset.univ.erase i,fderiv ℝ (F a k l) (b a k i+w)) (b a k i+w):=by
    rw [hLow a]
    apply HasFDerivAt.add
    · apply HasFDerivAt.fun_sum
      intro j hj
      apply HasFDerivAt.fun_sum
      intro l _
      exact ((hPointData j l (Or.inl (Finset.mem_erase.mp hj).1) w hw).1 a).hasFDerivAt
    · apply HasFDerivAt.fun_sum
      intro l hl
      exact ((hPointData k l (Or.inr (Finset.mem_erase.mp hl).1) w hw).1 a).hasFDerivAt
  have hPoint (w:Plane) (hw:w∈Metric.closedBall (0:Plane) r):‖A w‖≤rhs:=by
    have hEq:A w=(∑j∈Finset.univ.erase k,∑l:Fin 4,
        (fderiv ℝ (F 0 j l) (b 0 k i+w)-fderiv ℝ (F 1 j l) (b 1 k i+w)))+
        ∑l∈Finset.univ.erase i,(fderiv ℝ (F 0 k l) (b 0 k i+w)-fderiv ℝ (F 1 k l) (b 1 k i+w)):=by
      change fderiv ℝ (low 0) _-fderiv ℝ (low 1) _=_
      rw [(hJet 0 w hw).fderiv,(hJet 1 w hw).fderiv]
      simp only [Finset.sum_sub_distrib]
      exact (sub_add_sub_comm _ _ _ _).symm
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun j hj=>
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _=>(hPointData j l (Or.inl (Finset.mem_erase.mp hj).1) w hw).2)))))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun l hl=>(hPointData k l (Or.inr (Finset.mem_erase.mp hl).1) w hw).2))))
  have hRaw:eLpNorm A ⊤ m≤ENNReal.ofReal rhs:=by
    rw [eLpNorm_exponent_top]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with w hw
    exact hPoint w (Metric.ball_subset_closedBall hw)
  have hRhs:0≤rhs:=(norm_nonneg (A 0)).trans (hPoint 0 (by simpa only [Metric.mem_closedBall,dist_self] using hr.le))
  have hReal:(eLpNorm A ⊤ m).toReal≤rhs:=by
    have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
    rwa [ENNReal.toReal_ofReal hRhs] at hh
  exact ⟨fun a w hw=>(hJet a w hw).differentiableAt,hAC,hAI,hAF,hRaw,hReal⟩

end EulerLean.Patch.HierarchyMatchedLowerGradientBoundC1
