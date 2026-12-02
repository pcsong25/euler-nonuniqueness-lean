import EulerLean.Patch.HierarchyQuietSelectedFineSharpPatchC1
import EulerLean.Patch.HierarchyAdjacentMeanNormalizedLineC1

/-! Current-stop specialization of the actual adjacent-line theorem.
The fixed separation parameter is ap/2, independently of the old factory c.
Only SAME triggered original tags/initial means and actual current monitors
are used. Macro carriers also yield a geometric half bound on the entire
physical-zero interval. This does not prove the clock-smallness premise or
remove that premise from the retained NormalizedData radial implication.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.SelectedCurrentAdjacentLineHelper
open Set Filter MeasureTheory Euler Vortex ConfigurationField TransportMoment
open ClusterCorrectedTransport CanonicalSpatialRescaling
open HierarchyQuietSelectedCurrentWeightedC1 HierarchyQuietSelectedInitialMeanC1
open QuietHierarchyEulerParameterFamily
open scoped ENNReal Topology

private theorem mean_four_bound (b : Fin 4→Plane) (a:Plane) (r:ℝ)
    (h:∀i,‖b i-a‖≤r):‖(4:ℝ)⁻¹ • ∑i,b i-a‖≤r:=by
  have hConst:(4:ℝ)⁻¹ • (∑_:Fin 4,a)=a:=by
    simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  have he:(4:ℝ)⁻¹ • ∑i,b i-a=(4:ℝ)⁻¹ • ∑i,(b i-a):=by
    rw [Finset.sum_sub_distrib,smul_sub,hConst]
  rw [he,norm_smul,Real.norm_of_nonneg (by norm_num:(0:ℝ)≤(4:ℝ)⁻¹)]
  exact ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>h i)) (by norm_num))).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];ring)

/-- OUTPUT only, retaining the ENTIRE original normalized packet first. -/
def CurrentAdjacentData (q L δ ap T tin S:ℝ) (n N:ℕ)
    (Ω:ℝ→Plane→ℝ) (μ:ℕ→Fin 4→ℝ→Plane→ℝ):Prop:=
  let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
  let r:=fun k t=>(4:ℝ)⁻¹ • ∑i:Fin 4,centroidRate (μ k i) (fun t=>canonicalVelocity (Ω t)) t
  let g:=fun t=>c n t-c (n+1) t
  let gr:=fun t=>r n t-r (n+1) t
  let gap:=Scales.R L n-Scales.R L (n+1)
  let τ:=Scales.tau q L n
  let z:=fun s=>gap⁻¹ • g (tin+τ*s)
  let Cline:=2*(256/(ap/2)^2+8/(ap/2))+272
  HierarchyAdjacentMeanNormalizedLineC1.NormalizedData q L tin S Cline n g gr ∧
  (∀t∈Icc (0:ℝ) T,∀k≤N,∀i,
    MemLp (μ k i t) 1 volume ∧ MemLp (μ k i t) ⊤ volume ∧
    (∀ᵐy∂(volume:Measure Plane),0≤μ k i t y) ∧ (∫y:Plane,μ k i t y)=1 ∧
    Integrable (fun y:Plane=>μ k i t y • y) volume ∧
    centroid (μ k i) t∈Metric.closedBall
      (TransportedCanonicalReference.reference 1 Ω t+(Scales.R L k:Plane)) (δ*Scales.R L k) ∧
    Integrable (fun y:Plane=>μ k i t y • canonicalVelocity (Ω t) y) volume) ∧
  (∀t∈Icc (0:ℝ) T,∀k≤N,
    ‖c k t-(TransportedCanonicalReference.reference 1 Ω t+(Scales.R L k:Plane))‖≤δ*Scales.R L k) ∧
  ∀s∈Icc (-(tin/τ)) S,‖z s-1‖≤3*δ ∧ 1/2≤‖z s‖

theorem current_adjacent_line {q L B δ rn ap:ℝ} {N:ℕ} {hq₁:1<q}
    (hq:3≤q) (hL:Real.log 8≤L) (hScale:Real.log 2≤3*Scales.alpha q*L)
    (hδ:0<δ) (hδmax:δ≤1/64) (hap:0<ap) (hapmax:ap≤1/2)
    (_hrn:0<rn) (hrnmax:rn≤ap/64) (hMargin:Scales.h L/4≤δ)
    (p:Parameters q L B N) (u:ℝ→VortexState)
    {e:∀ψ:ℝ,LagrangianEulerEvolution q hq₁
      (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ)}
    (he:TriggeredHierarchyEulerParameterFamily.TagData p (u 0) e)
    (hInitial:InitialMeanData q L B N p u e):
    ∀ψ:ℝ,∀n:ℕ,n<N→∀T:ℝ,0<T→T≤1→
    let Ω:=(e ψ).vorticity
    let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
    let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let F:=IntervalContinuousFlow.forward 1 (fun t=>canonicalVelocity (Ω t))
    let Z:=TransportedCanonicalReference.reference 1 Ω
    let core:=fun k=>SourceSupportRadiusContinuity.rawRadius (μ0 k) F (centers (μ k))
    (∀t∈Icc (0:ℝ) T,∀k≤N,SourceSupportRadiusContinuity.rawRadius (μ0 k) F
      (fun _ t=>Z t+(Scales.R L k:Plane)) t≤δ*Scales.R L k)→
    (∀t∈Icc (0:ℝ) T,∀k≤n,CenteredChart.axesCLM
      (fun i=>CorrectedEnergyStatic.center (density (Scales.d q L k) 1 (μ k i t)))∈SourceQuietChartClosure.sourceBox)→
    (∀t∈Icc (0:ℝ) T,∀k≤n,core k t≤Scales.d q L k*rn)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,n<k→∀i j:Fin 4,j≠i→
      (ap/2)*Scales.d q L k≤‖centers (μ k) i t-centers (μ k) j t‖)→
    (∀t∈Icc (0:ℝ) T,∀k≤N,n<k→core k t≤Scales.d q L k*(ap/64))→
    ∀tin S:ℝ,0≤tin→0≤S→tin+Scales.tau q L n*S≤T→
      CurrentAdjacentData q L δ ap T tin S n N Ω μ:=by
  classical
  intro ψ n hn T hT hT1
  dsimp only
  intro hMacroStop hBoxStop hCoreStop hHighGap hHighCore tin S htin hS hEnd
  let Ω:=(e ψ).vorticity
  let μ:=TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ
  let μ0:=TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let Z:=TransportedCanonicalReference.reference 1 Ω
  obtain ⟨hflow,hΩtr,hΩ1,hΩTop,hPartition,htr,hProps,_⟩:=
    TriggeredHierarchyFiniteTagDataC1.properties p (u 0) he ψ
  have hReg (k:Fin (N+1)):=CanonicalQuietStopMonitorsC1.properties zero_lt_one
    (Scales.d_pos q L k) hflow hΩtr hΩ1 hΩTop (μ k) (μ0 k) (htr k)
    (fun i=>(hProps k (Nat.le_of_lt_succ k.isLt) i).1)
    (fun i=>(hProps k (Nat.le_of_lt_succ k.isLt) i).2.1)
    (fun i=>(hProps k (Nat.le_of_lt_succ k.isLt) i).2.2.1)
    (fun i=>(hProps k (Nat.le_of_lt_succ k.isLt) i).2.2.2.1)
    (fun i=>(hProps k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.1)
    (fun i=>(hProps k (Nat.le_of_lt_succ k.isLt) i).2.2.2.2.2) (Scales.R L k:Plane)
  have hTime (t:ℝ) (ht:t∈Icc (0:ℝ) T):t∈Icc (0:ℝ) 1:=⟨ht.1,ht.2.trans hT1⟩
  have hMacro (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):
      ∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (Z t+(Scales.R L k:Plane))
        (δ*Scales.R L k)→μ k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    exact (((hReg j).2.2.2.2.2.1 t (hTime t ht) _
      (mul_nonneg hδ.le (Scales.R_pos L k).le)).mp (hMacroStop t ht k hk)) i
  have hTop (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i:Fin 4):MemLp (μ k i t) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr k i)
      ((hProps k hk i).2.1) t (hTime t ht)).1
  have hPhysicalCore (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
      ∀i,∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centers (μ k) i t)
        ((ap/2)*Scales.d q L k/32)→μ k i t x=0:=by
    let j:Fin (N+1):=⟨k,Nat.lt_succ_of_le hk⟩
    have hd:0<Scales.d q L k:=Scales.d_pos q L k
    apply ((hReg j).2.2.2.2.1 t (hTime t ht) _ (by positivity)).mp
    rw [show (ap/2)*Scales.d q L k/32=Scales.d q L k*(ap/64) by ring]
    by_cases hkn:k≤n
    · exact (hCoreStop t ht k hkn).trans (mul_le_mul_of_nonneg_left hrnmax hd.le)
    · exact hHighCore t ht k hk (Nat.lt_of_not_ge hkn)
  have hsep (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N) (i l:Fin 4)
      (hl:l∈Finset.univ.erase i):(ap/2)*Scales.d q L k≤‖centroid (μ k i) t-centroid (μ k l) t‖:=by
    by_cases hkn:k≤n
    · obtain ⟨_,_,hA,hUb,hVb,hξ,θ,hChart⟩:=SourceQuietChartPaths.coordinates (hBoxStop t ht k hkn)
      have hCoreN (a:Fin 4):∀ᵐx∂(volume:Measure Plane),x∉Metric.ball
          (CorrectedEnergyStatic.center (density (Scales.d q L k) 1 (μ k a t))) (2*(ap/2)/32)→
          density (Scales.d q L k) 1 (μ k a t) x=0:=by
        have hC:=hPhysicalCore t ht k hk a
        rw [show (ap/2)*Scales.d q L k/32=Scales.d q L k*((ap/2)/32) by ring] at hC
        have hNorm:=(SourceCenteredCarrierScalingC1.properties (Scales.d_pos q L k)
          (hTop t ht k hk a) (hMacro t ht k hk a)).2.2.2.mp hC
        filter_upwards [hNorm] with x hx hout
        exact hx (fun hin=>hout (Metric.closedBall_subset_ball (by linarith only [hap]) hin))
      have hGap:=SourceChartPhysicalPairGapC1.properties (Scales.d_pos q L k)
        (fun a=>μ k a t) (hTop t ht k hk) (fun _=>Z t+(Scales.R L k:Plane))
        (fun _=>δ*Scales.R L k) (hMacro t ht k hk) hA hUb hVb hξ hChart hCoreN
      have hh:=hGap.2.1 i l (Finset.ne_of_mem_erase hl).symm
      have hPay:(ap/2)*Scales.d q L k≤Scales.d q L k/2:=by
        nlinarith only [hapmax,Scales.d_pos q L k]
      exact hPay.trans hh
    · simpa only [μ,ClusterCorrectedTransport.centers,TransportMoment.centroid,CorrectedEnergyStatic.center] using
        hHighGap t ht k hk (Nat.lt_of_not_ge hkn) i l (Finset.ne_of_mem_erase hl)
  let v0:=fun (k:ℕ) (i:Fin 4)=>if hk:k≤N then
    if k=N then rotation (Circle.exp ψ) (centralState (u 0).1 (u 0).2 i)
    else CenteredGeometry.configuration 1 (p.val ⟨k,Nat.lt_succ_of_le hk⟩) 0 0 0 i
    else 0
  have hBalanced (k:ℕ) (hk:k∈Icc n (n+1)):(∑i:Fin 4,v0 k i)=0:=by
    have hkN:k≤N:=hk.2.trans (Nat.succ_le_iff.mpr hn)
    simpa only [v0,dif_pos hkN] using (hInitial ψ ⟨k,Nat.lt_succ_of_le hkN⟩).2.1
  have hDisk (k:ℕ) (hk:k∈Icc n (n+1)) (i:Fin 4):
      μ0 k i=ᵐ[volume] InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i):=by
    have hkN:k≤N:=hk.2.trans (Nat.succ_le_iff.mpr hn)
    have hTrace:μ k i 0=μ0 k i:=by
      simpa only [μ,μ0,TriggeredHierarchyFiniteTagDataC1.tag,
        TriggeredHierarchyFiniteTagDataC1.initialTag,dif_pos hkN] using
        ((he ψ).2.2.2.2 (⟨k,Nat.lt_succ_of_le hkN⟩,i)).2.1
    have hh:=(hInitial ψ ⟨k,Nat.lt_succ_of_le hkN⟩).1 i
    have hEq:μ0 k i=InitialClusterEnergy.translatedDensity (Scales.a q L k)
        ((Scales.R L k:Plane)+Scales.d q L k • v0 k i):=by
      rw [←hTrace]
      simpa only [μ,v0,dif_pos hkN] using hh
    exact Eventually.of_forall (fun y=>congrFun hEq y)
  have hRaw:=HierarchyAdjacentMeanNormalizedLineC1.bound hT hT1 hq hL hScale hδ.le hδmax
    (half_pos hap) hMargin (Nat.succ_le_iff.mpr hn) strength
    (fun i=>by fin_cases i <;> norm_num [strength]) hflow hΩtr hΩ1 hΩTop μ μ0
    (fun k _ i=>htr k i) (Eventually.of_forall (fun y=>congrFun hPartition y))
    (fun k hk i=>(hProps k hk i).1) (fun k hk i=>(hProps k hk i).2.1)
    (fun k hk i=>(hProps k hk i).2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.1)
    (fun k hk i=>(hProps k hk i).2.2.2.2.1) (fun k hk i=>(hProps k hk i).2.2.2.2.2)
    hMacro (fun _ _=>ap/2) (fun _ _ _ _=>⟨le_rfl,by linarith only [hapmax]⟩)
    (fun t ht k hk i l hl=>hsep t ht k (hk.2.trans (Nat.succ_le_iff.mpr hn)) i l hl)
    (fun t ht k hk=>hPhysicalCore t ht k (hk.2.trans (Nat.succ_le_iff.mpr hn)))
    v0 hBalanced hDisk tin S htin hS hEnd
  let c:=fun k=>SourceMeanCenter.mean (fun i:Fin 4=>centroid (μ k i))
  let gap:=Scales.R L n-Scales.R L (n+1)
  let τ:=Scales.tau q L n
  let g:=fun t=>c n t-c (n+1) t
  let z:=fun s=>gap⁻¹ • g (tin+τ*s)
  have hMean (t:ℝ) (ht:t∈Icc (0:ℝ) T) (k:ℕ) (hk:k≤N):
      ‖c k t-(Z t+(Scales.R L k:Plane))‖≤δ*Scales.R L k:=by
    have hb (i:Fin 4):‖centroid (μ k i) t-(Z t+(Scales.R L k:Plane))‖≤δ*Scales.R L k:=by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp ((hRaw.1.1 t ht k hk i).2.2.2.2.2.1)
    simpa only [c,SourceMeanCenter.mean,Fintype.card_fin,Nat.cast_ofNat] using
      mean_four_bound (fun i=>centroid (μ k i) t) (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k) hb
  have hR:=Scales.R_pos L n
  have hFine:Scales.R L (n+1)≤Scales.R L n/8:=
    StoppedHierarchySeparation.finer_radius_le_eighth hL (Nat.lt_succ_self n)
  have hGap:0<gap:=by dsimp only [gap];linarith only [hR,hFine]
  have hRsum:Scales.R L n+Scales.R L (n+1)≤3*gap:=by dsimp only [gap];linarith only [hR,hFine]
  have hτ:0<τ:=Scales.tau_pos q L n
  have hStart:tin+τ*(-(tin/τ))=0:=by rw [mul_neg,mul_div_cancel₀ _ hτ.ne',add_neg_cancel]
  have hTimes (s:ℝ) (hs:s∈Icc (-(tin/τ)) S):tin+τ*s∈Icc (0:ℝ) T:=by
    constructor
    · exact hStart.symm.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.1 hτ.le))
    · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd
  refine ⟨hRaw.2.2,hRaw.1.1,hMean,?_⟩
  intro s hs
  let t:=tin+τ*s
  have htn:‖g t-(gap:Plane)‖≤δ*Scales.R L n+δ*Scales.R L (n+1):=by
    have he:g t-(gap:Plane)=
        (c n t-(Z t+(Scales.R L n:Plane)))-(c (n+1) t-(Z t+(Scales.R L (n+1):Plane))):=by
      dsimp only [g,gap]
      push_cast
      abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (hMean t (hTimes s hs) n hn.le)
      (hMean t (hTimes s hs) (n+1) (Nat.succ_le_iff.mpr hn)))
  have hc:gap⁻¹ • (gap:Plane)=(1:Plane):=by
    simp [Complex.real_smul,hGap.ne']
  have he:z s-1=gap⁻¹ • (g t-(gap:Plane)):=by rw [smul_sub,hc]
  have hNear:‖z s-1‖≤3*δ:=by
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hGap.le)]
    calc
      _≤gap⁻¹*(δ*Scales.R L n+δ*Scales.R L (n+1)):=mul_le_mul_of_nonneg_left htn (inv_nonneg.mpr hGap.le)
      _=(δ*(Scales.R L n+Scales.R L (n+1)))/gap:=by ring
      _≤3*δ:=(div_le_iff₀ hGap).mpr (by
        exact (mul_le_mul_of_nonneg_left hRsum hδ.le).trans_eq (by ring))
  refine ⟨hNear,?_⟩
  have hh:=norm_sub_norm_le (1:Plane) (z s)
  rw [norm_one,norm_sub_rev] at hh
  linarith only [hNear,hδmax,hh]

end EulerLean.Patch.SelectedCurrentAdjacentLineHelper
