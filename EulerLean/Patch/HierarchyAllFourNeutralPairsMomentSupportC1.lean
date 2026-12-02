import EulerLean.Patch.HierarchyNeutralPairMomentSupportC1
import EulerLean.Patch.SourceCenteredCarrierScalingC1
import EulerLean.Patch.SourceNormReindex

/-!
# Both actual outgoing neutral pairs with one common support radius

PDF23,25,80--81. ONE factory witness precedes both fixed original
pairs and all hierarchy data. Actual ordinary transport/geometry and
ALL-four inherited physical data give TWO genuine applications, each
with its own ONE matching P, using SAME radii/constants/clock/densities.
The common closed stop itself supplies all native cores. Both actual
half improvements cover all labels, and genuine inverse AE dilation
returns the original physical half-carriers. No Properties/cap/law is
input, and no new L, phase, radius-minimum or nonexit is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyAllFourNeutralPairsMomentSupportC1
open Set Filter MeasureTheory Euler TransportMoment ClusterCorrectedTransport CorrectedEnergyStatic
open SourceNormalizationJetsC1
open scoped ENNReal Topology

/-- Transparent actual conclusions only, never an incoming certificate. -/
def AllFourBounds (d τ tin R C η S spre:ℝ) (μ ν:Fin 4→ℝ→Plane→ℝ):Prop:=
  ∀σ∈Icc (0:ℝ) S,
    (∑j:Fin 4,variance (ν j σ))≤2*C*η^2 ∧ ∀j,
    Integrable (fun y:Plane=>ν j σ y*‖y-centers ν j σ‖^24) volume ∧
    0≤(∫y:Plane,ν j σ y*‖y-centers ν j σ‖^24) ∧
    (∫y:Plane,ν j σ y*‖y-centers ν j σ‖^24)≤C*(η*(1+spre+σ))^8 ∧
    (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centers ν j σ)
      (C*SupportScale.polynomialRadius η (spre+σ))→ν j σ y=0) ∧
    C*SupportScale.polynomialRadius η (spre+σ)<R/2 ∧
    (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centers ν j σ) (R/2)→ν j σ y=0) ∧
    (∀ᵐx∂(volume:Measure Plane),x∉Metric.closedBall (centroid (μ j) (time tin τ σ))
      (d*(R/2))→μ j (time tin τ σ) x=0)

private theorem two_point {z:Fin 4→Plane} {a b i j:Fin 4} {c:ℝ}
    (h:c≤‖z a-z b‖) (hi:i=a∨i=b) (hj:j=a∨j=b) (hne:i≠j):c≤‖z i-z j‖:=by
  rcases hi with rfl|rfl <;>rcases hj with rfl|rfl
  · exact (hne rfl).elim
  · exact h
  · simpa only [norm_sub_rev] using h
  · exact (hne rfl).elim

theorem exists_constants {rn ap Cinit : ℝ} (hrn : 0<rn) (hap : 0<ap)
    (hapmax : ap≤1/2) (hrnmax : rn≤ap/64) (hCinit : 0≤Cinit) :
    ∃ Rpair>0, Rpair<3*rn/4 ∧ Rpair≤(ap/2)/32 ∧
      ∃ δPair>0, δPair≤1 ∧ ∃ ηPair>0, ηPair<1 ∧ ηPair<Rpair ∧ ∃ Cpair≥1,
      ∀ {T q L δ c s ellCenter ell02 ell13 K S:ℝ} {n N:ℕ}
    (_hT:0<T) (_hT1:T≤1) (_hq:3≤q) (_hL:Real.log 8≤L)
    (_hScale:Real.log 2≤3*Scales.alpha q*L) (_hδ:0<δ) (_hδmax:δ≤1/64)
    (_hcGap:0<c) (_hc1:c≤1) (_hmargin:3*(Scales.d q L n*rn)+s<ellCenter)
    (_hnN:n≤N) (_hrmax:3*(Scales.d q L n*rn)≤δ*Scales.R L n)
    {Z:ℝ→Plane} (_hZ:ContinuousOn Z (Icc (0:ℝ) T))
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (_hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (_hΩtr:Flow.ExactTransportOn T Ω Ω₀ X) (_hΩ1:MemLp Ω₀ 1 volume) (_hΩTop:MemLp Ω₀ ⊤ volume)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (_htr:∀k≤N,∀j,Flow.ExactTransportOn T (μ k j) (μ₀ k j) X)
    (_hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N Vortex.ConfigurationField.strength μ₀)
    (_h1:∀k≤N,∀j,MemLp (μ₀ k j) 1 volume)
    (_hTop:∀k≤N,∀j,MemLp (μ₀ k j) ⊤ volume)
    (_hpos:∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k j y)
    (_hmass:∀k≤N,∀j,(∫y:Plane,μ₀ k j y)=1)
    (_hCS:∀k≤N,∀j,HasCompactSupport (μ₀ k j))
    (_hμ:∀k≤N,∀j,AEStronglyMeasurable (Function.uncurry (μ k j))
      (((volume:Measure ℝ).restrict (Icc 0 T)).prod (volume:Measure Plane)))
    (_hcarrier:∀t∈Icc (0:ℝ) T,∀k≤N,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z t+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j t y=0)
    (_hPoint:∀t∈Ioo (0:ℝ) T,
      c*Scales.d q L n≤‖centroid (μ n 0) t-centroid (μ n 2) t‖ ∧
      c*Scales.d q L n≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hPatch02:∀t∈Ioo (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hPatch13:∀t∈Ioo (0:ℝ) T,∀i∈({1,3}:Finset (Fin 4)),∀j∈({0,2}:Finset (Fin 4)),
      ∀ᵐy∂(volume:Measure Plane),μ n j t y≠0→c*Scales.d q L n≤‖centroid (μ n i) t-y‖)
    (_hSameRemote:∀t∈Ioo (0:ℝ) T,∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy∂(volume:Measure Plane),μ k l t y≠0→∀j∈Finset.univ.erase l,
        ∀ᵐz∂(volume:Measure Plane),μ k j t z≠0→c*Scales.d q L k≤‖y-z‖)
    (_hlocal:∀t∈Icc (0:ℝ) T,∀j:Fin 4,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) t) s→μ n j t y=0)
    (_hsep:∀t∈Icc (0:ℝ) T,∀i∈({0,2}:Finset (Fin 4)),∀j∈({1,3}:Finset (Fin 4)),
      ellCenter≤‖centroid (μ n i) t-centroid (μ n j) t‖)
    (tin:ℝ) (_htin:0≤tin) (_hS:0<S) (_hEnd:tin+Scales.tau q L n*S≤T)
    (_hell02:0<ell02) (_hell13:0<ell13)
    (_hPair02:∀t∈Icc (0:ℝ) T,ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖)
    (_hPair13:∀t∈Icc (0:ℝ) T,ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖)
    (_hMargin:2*Scales.d q L n≤δ*Scales.R L n)
    (_hK:1≤K) (D:ℝ→ℝ) (_hD:ContinuousOn D (Icc (0:ℝ) S))
    (_hLower:∀σ∈Icc (0:ℝ) S,c*(K+σ)≤D σ)
    (_hD4:∀σ∈Ioo (0:ℝ) S,4≤D σ)
    (_hOutgoing:∀σ∈Ioo (0:ℝ) S,
      let BN:=fun j:Fin 4=>(Scales.d q L n)⁻¹ • centroid (μ n j) (time tin (Scales.tau q L n) σ)
      D σ≤‖Vortex.GeneralPairs.q BN‖ ∧ ap≤‖Vortex.GeneralPairs.d₁ BN‖ ∧ ‖Vortex.GeneralPairs.d₁ BN‖≤2 ∧
      ap≤‖Vortex.GeneralPairs.d₂ BN‖ ∧ ‖Vortex.GeneralPairs.d₂ BN‖≤2)
    (b₀:Fin 4→Plane)
    (_hDisk:∀i,μ₀ n i=ᵐ[volume]fun x=>DiskDensity.density (Scales.a q L n) (x-b₀ i))
    (_hEntry:∀i:Fin 4,variance (μ n i tin)+(Scales.d q L n)^2*
      deficit (Scales.a q L n) (μ n i tin)≤Cinit*(Scales.a q L n)^2)
    (_hEntry24:∀i:Fin 4,(∫x:Plane,μ n i tin x*‖x-centroid (μ n i) tin‖^24)≤
      Cinit*(Scales.d q L n)^24*(Scales.eta q L n*(1+tin/Scales.tau q L n))^8)
    (_hEntrySupport:∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) tin)
        (Scales.d q L n*(Cinit*SupportScale.polynomialRadius (Scales.eta q L n) (tin/Scales.tau q L n)))→
      μ n i tin x=0)
    (_hStopped:∀σ∈Icc (0:ℝ) S,∀i:Fin 4,∀ᵐx∂(volume:Measure Plane),
      x∉Metric.closedBall (centroid (μ n i) (time tin (Scales.tau q L n) σ))
        (Scales.d q L n*Rpair)→μ n i (time tin (Scales.tau q L n) σ) x=0)
    (_hEta:Scales.eta q L n<ηPair)
    (_hCost:Scales.OutgoingPairConcentrationCostSmall.cost q L ap c K≤δPair),
    let d:=Scales.d q L n
    let τ:=Scales.tau q L n
    let η:=Scales.eta q L n
    let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
    let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
    ∃(P02potential:ℝ×Plane→ℝ) (B02:Set Plane) (P13potential:ℝ×Plane→ℝ) (B13:Set Plane),
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.firstPairEquiv i)) un P02potential B02 ∧
      GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ)
        (fun i=>ν (SourceNormReindex.secondPairEquiv i)) un P13potential B13 ∧
      AllFourBounds d τ tin Rpair Cpair η S (tin/τ) (μ n) ν := by
  obtain ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,hUse⟩:=
    HierarchyNeutralPairMomentSupportC1.exists_constants hrn hap hapmax hrnmax hCinit
  refine ⟨Rpair,hR,hRr,hRl,δPair,hδP,hδP1,ηPair,hηP,hηP1,hηPR,Cpair,hCpair,?_⟩
  intro T q L δ c s ellCenter ell02 ell13 K S n N hT hT1 hq hL hScale hδ hδmax hcGap hc1
    hmargin hnN hrmax Z hZ Ω Ω₀ X Y hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint hPatch02 hPatch13 hSameRemote hlocal hsep tin htin hS hEnd hell02 hell13 hPair02 hPair13
    hMargin hK D hD hLower hD4 hOutgoing b₀ hDisk hEntry hEntry24 hEntrySupport hStopped hEta hCost
  dsimp only
  let d:=Scales.d q L n
  let τ:=Scales.tau q L n
  let η:=Scales.eta q L n
  let ν:=SourceNormalizationExteriorC1.components tin τ d (μ n)
  let un:=velocity tin τ d (fun t=>canonicalVelocity (Ω t))
  let P0:Finset (Fin 4):={0,2}
  let P1:Finset (Fin 4):={1,3}
  let e0:=SourceNormReindex.firstPairEquiv
  let e1:=SourceNormReindex.secondPairEquiv
  let ν0:=fun i:Fin 2=>ν (e0 i)
  let ν1:=fun i:Fin 2=>ν (e1 i)
  have hd:0<d:=Scales.d_pos q L n
  have hτ:0<τ:=Scales.tau_pos q L n
  have hRrn:Rpair≤rn:=hRr.le.trans (by linarith only [hrn])
  have hComp0:(Finset.univ\P0)=P1:=by decide
  have hComp1:(Finset.univ\P1)=P0:=by decide
  have hStrength:∀j:Fin 4,|Vortex.ConfigurationField.strength j|=1:=by
    intro j;fin_cases j <;>norm_num [Vortex.ConfigurationField.strength]
  have hSigns0:∀i,Vortex.ConfigurationField.strength (e0 i)=NeutralPairCentroidDynamics.strengths i:=by
    intro i;fin_cases i <;>rfl
  have hSigns1:∀i,Vortex.ConfigurationField.strength (e1 i)=NeutralPairCentroidDynamics.strengths i:=by
    intro i;fin_cases i <;>rfl
  have hPoint0:∀t∈Ioo (0:ℝ) T,∀i∈P0,∀j∈P0.erase i,c*d≤‖centroid (μ n i) t-centroid (μ n j) t‖:=by
    intro t ht i hi j hj
    exact two_point (z:=fun j=>centroid (μ n j) t) (hPoint t ht).1 (by simpa only [P0,Finset.mem_insert,Finset.mem_singleton] using hi)
      (by simpa only [P0,Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_erase.mp hj).2)
      (Finset.mem_erase.mp hj).1.symm
  have hPoint1:∀t∈Ioo (0:ℝ) T,∀i∈P1,∀j∈P1.erase i,c*d≤‖centroid (μ n i) t-centroid (μ n j) t‖:=by
    intro t ht i hi j hj
    exact two_point (z:=fun j=>centroid (μ n j) t) (hPoint t ht).2 (by simpa only [P1,Finset.mem_insert,Finset.mem_singleton] using hi)
      (by simpa only [P1,Finset.mem_insert,Finset.mem_singleton] using (Finset.mem_erase.mp hj).2)
      (Finset.mem_erase.mp hj).1.symm
  have hCore:∀σ∈Ioo (0:ℝ) S,∀j,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (centroid (μ n j) (time tin τ σ)) (d*rn)→μ n j (time tin τ σ) y=0:=by
    intro σ hs j
    filter_upwards [hStopped σ (Ioo_subset_Icc_self hs) j] with y hy hout
    exact hy (fun hin=>hout (Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hRrn hd.le) hin))
  have hA:=hUse hT hT1 hq hL hScale hδ hδmax hcGap hc1 hmargin hnN hrmax
    Vortex.ConfigurationField.strength hStrength P0 hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint0 (fun t ht i hi j hj=>hPatch02 t ht i hi j (by simpa only [hComp0,P1] using hj)) hSameRemote
    (fun t ht j _=>hlocal t ht j) (fun t ht i hi j hj=>hsep t ht i hi j (by simpa only [hComp0,P1] using hj))
    tin htin hS hEnd e0 (Or.inl rfl) hell02 (by intro t ht;change ell02≤‖centroid (μ n 0) t-centroid (μ n 2) t‖;exact hPair02 t ht)
    hMargin hK D hD hLower hD4 hCore hOutgoing hSigns0 (fun i=>b₀ (e0 i)) (fun i=>hDisk (e0 i))
    (fun i=>hEntry (e0 i)) (fun i=>hEntry24 (e0 i)) (fun i=>hEntrySupport (e0 i))
    (fun σ hs i=>hStopped σ hs (e0 i)) hEta hCost
  have hB:=hUse hT hT1 hq hL hScale hδ hδmax hcGap hc1 hmargin hnN hrmax
    Vortex.ConfigurationField.strength hStrength P1 hZ hflow hΩtr hΩ1 hΩTop μ μ₀ htr hInit h1 hTop hpos hmass hCS hμ
    hcarrier hPoint1 (fun t ht i hi j hj=>hPatch13 t ht i hi j (by simpa only [hComp1,P0] using hj)) hSameRemote
    (fun t ht j _=>hlocal t ht j) (fun t ht i hi j hj=>by simpa only [norm_sub_rev] using hsep t ht j (by simpa only [hComp1,P0] using hj) i hi)
    tin htin hS hEnd e1 (Or.inr rfl) hell13 (by intro t ht;change ell13≤‖centroid (μ n 1) t-centroid (μ n 3) t‖;exact hPair13 t ht)
    hMargin hK D hD hLower hD4 hCore hOutgoing hSigns1 (fun i=>b₀ (e1 i)) (fun i=>hDisk (e1 i))
    (fun i=>hEntry (e1 i)) (fun i=>hEntry24 (e1 i)) (fun i=>hEntrySupport (e1 i))
    (fun σ hs i=>hStopped σ hs (e1 i)) hEta hCost
  change ∃Ppotential Bspace,GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ) ν0 un Ppotential Bspace at hA
  change ∃Ppotential Bspace,GivenNeutralPairMomentSupportC1.Properties (3*rn/4) Rpair Cpair η S (tin/τ) ν1 un Ppotential Bspace at hB
  obtain ⟨Pa,Ba,hPa⟩:=hA
  obtain ⟨Pb,Bb,hPb⟩:=hB
  refine ⟨Pa,Ba,Pb,Bb,hPa,hPb,?_⟩
  rcases hPa with ⟨_,_,_,_,_,_,_,_,_,hVar0,hMom0⟩
  rcases hPb with ⟨_,_,_,_,_,_,_,_,_,hVar1,hMom1⟩
  intro σ hs
  have hPairSum0:(∑i:Fin 2,variance (ν0 i σ))≤Cpair*η^2:=by
    calc
      _≤∑i:Fin 2,(variance (ν0 i σ)+deficit η (ν0 i σ)):=
        Finset.sum_le_sum (fun i _=>le_add_of_nonneg_right ((hVar0 σ hs).2 i).2)
      _≤(∑i:Fin 2,(variance (ν0 i σ)+deficit η (ν0 i σ)))+|NeutralPairEnergyTransport.energy η ν0 Pa σ|:=le_add_of_nonneg_right (abs_nonneg _)
      _≤_ :=(hVar0 σ hs).1
  have hPairSum1:(∑i:Fin 2,variance (ν1 i σ))≤Cpair*η^2:=by
    calc
      _≤∑i:Fin 2,(variance (ν1 i σ)+deficit η (ν1 i σ)):=
        Finset.sum_le_sum (fun i _=>le_add_of_nonneg_right ((hVar1 σ hs).2 i).2)
      _≤(∑i:Fin 2,(variance (ν1 i σ)+deficit η (ν1 i σ)))+|NeutralPairEnergyTransport.energy η ν1 Pb σ|:=le_add_of_nonneg_right (abs_nonneg _)
      _≤_ :=(hVar1 σ hs).1
  have hSum:(∑j:Fin 4,variance (ν j σ))≤2*Cpair*η^2:=by
    calc
      _=(∑i:Fin 2,variance (ν0 i σ))+(∑i:Fin 2,variance (ν1 i σ)):=by
        simp only [Fin.sum_univ_four,Fin.sum_univ_two,ν0,ν1,e0,e1,SourceNormReindex.firstPair_zero,
          SourceNormReindex.firstPair_one,SourceNormReindex.secondPair_zero,SourceNormReindex.secondPair_one]
        ring
      _≤Cpair*η^2+Cpair*η^2:=add_le_add hPairSum0 hPairSum1
      _=2*Cpair*η^2:=by ring
  have hNative:∀j:Fin 4,
      Integrable (fun y:Plane=>ν j σ y*‖y-centers ν j σ‖^24) volume ∧
      0≤(∫y:Plane,ν j σ y*‖y-centers ν j σ‖^24) ∧
      (∫y:Plane,ν j σ y*‖y-centers ν j σ‖^24)≤Cpair*(η*(1+tin/τ+σ))^8 ∧
      (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centers ν j σ)
        (Cpair*SupportScale.polynomialRadius η (tin/τ+σ))→ν j σ y=0) ∧
      Cpair*SupportScale.polynomialRadius η (tin/τ+σ)<Rpair/2 ∧
      (∀ᵐy∂(volume:Measure Plane),y∉Metric.closedBall (centers ν j σ) (Rpair/2)→ν j σ y=0):=by
    intro j;fin_cases j
    · exact hMom0 σ hs 0
    · exact hMom1 σ hs 0
    · exact hMom0 σ hs 1
    · exact hMom1 σ hs 1
  refine ⟨hSum,fun j=>?_⟩
  rcases hNative j with ⟨hI,h0,h24,hPoly,hSmall,hHalf⟩
  refine ⟨hI,h0,h24,hPoly,hSmall,hHalf,?_⟩
  have hTime:time tin τ σ∈Icc (0:ℝ) T:=
    ⟨add_nonneg htin (mul_nonneg hτ.le hs.1),
      (add_le_add (le_refl tin) (mul_le_mul_of_nonneg_left hs.2 hτ.le)).trans hEnd⟩
  have hTopNow:MemLp (μ n j (time tin τ σ)) ⊤ volume:=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at hflow (htr n hnN j) (hTop n hnN j) _ hTime).1
  have hScale:=SourceCenteredCarrierScalingC1.properties (r:=Rpair/2) hd hTopNow
    (hcarrier _ hTime n hnN j)
  exact hScale.2.2.2.mpr hHalf

end EulerLean.Patch.HierarchyAllFourNeutralPairsMomentSupportC1
