import EulerLean.Patch.HierarchyMatchedLowerPhysicalVolterraC1
import EulerLean.Patch.HierarchyCentroidAverage
import EulerLean.Patch.TransportedHierarchyIdentification
import EulerLean.Patch.SourceCentroidRateScaling

/-!
# Actual proportional centroid remainders for ONE matched-lower graph family

Source PDF49, (3.19) and (7.21), PDF87--88. ONE original finite-family
producer supplies SAME donor/receiver/physical-Volterra outputs. Original
transport derives current probabilities, BOTH first moments and genuine
weighted total/nonself rows before own-self cancellation, the actual
centroid jet and Haar rate scaling. The retained strong observer bound
then gives the actual physical integral remainder difference, including
eta^4 times the FULL nonself gradient discrepancy. THREE companions
remain. Every derivative claim is restricted to physical interior time.
No incoming graph/History/Fields/remainder/jet law, second graph family,
age/phase reset, additive eta^2 error or coupled forcing closure is used.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyMatchedLowerCentroidRemainderC1
open Set Filter MeasureTheory Euler TransportMoment SourceNormalizationJetsC1
open CanonicalSpatialRescaling WeightedWienerSpace CircularMultiplier CorrectedEnergyStatic
open HierarchyMatchedLowerGradientBoundC1 HierarchyMatchedLowerPhysicalVolterraC1
open scoped ENNReal Topology

/-- OUTPUT only: actual integral remainders, true interior jets and both clocks. -/
def CentroidRemainderData (q L T κ Λ R M C τStar:ℝ) (N:Fin 2→ℕ) (ε:Fin 4→ℝ)
    (μ:Fin 2→ℕ→Fin 4→ℝ→Plane→ℝ) (Ω:Fin 2→ℝ→Plane→ℝ)
    (j:ℕ) (l:Fin 4) (G:Fin 2→ℝ→Space ℤ):Prop :=
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let Vp:=fun b t=>HierarchyVelocitySplitting.nonself q L (N b) j l ε (fun j l=>μ b j l t)
  let Vn:=fun b=>velocity 0 τ d (Vp b)
  let ν:=fun b s=>density d 1 (μ b j l (time 0 τ s))
  let bp:=fun b t=>center (μ b j l t)
  let A:=TranslatedGradientDifference.norm (d*R) (Vp 0) (Vp 1) (bp 0) (bp 1)
  let D:=fun s=>wienerNorm (κ/2-Λ*s) 1
    (coefficients (weight (κ/4) 1) (G 0 (s/η^2)-G 1 (s/η^2)))
  let r:=fun b t=>(∫x:Plane,μ b j l t x • Vp b t x)-Vp b t (bp b t)
  ∀t∈Icc (0:ℝ) T,t/τ≤τStar→
    (∀b,MemLp (μ b j l t) 1 volume ∧ MemLp (μ b j l t) ⊤ volume ∧
      (∀ᵐx∂(volume:Measure Plane),0≤μ b j l t x) ∧ (∫x:Plane,μ b j l t x)=1 ∧
      Integrable (fun x:Plane=>μ b j l t x • x) volume ∧
      Integrable (fun y:Plane=>ν b (t/τ) y • y) volume ∧
      center (ν b (t/τ))=d⁻¹ • bp b t ∧
      Integrable (fun x:Plane=>μ b j l t x • canonicalVelocity (Ω b t) x) volume ∧
      Integrable (fun x:Plane=>μ b j l t x • Vp b t x) volume ∧
      Integrable (fun y:Plane=>ν b (t/τ) y • Vn b (t/τ) y) volume ∧
      (∫y:Plane,ν b (t/τ) y • Vn b (t/τ) y)-Vn b (t/τ) (center (ν b (t/τ)))=
        (τ/d) • r b t) ∧
    ‖r 0 t-r 1 t‖≤C*η^2*((d/τ)*M*D (t/τ)+d*η^2*A t) ∧
    (∀τobs:ℝ,0<τobs→(τobs/d)*‖r 0 t-r 1 t‖≤
      C*η^2*((τobs/τ)*M*D (t/τ)+τobs*η^2*A t)) ∧
    (t∈Ioo (0:ℝ) T→∀b,
      HasDerivAt (centroid (μ b j l)) (Vp b t (bp b t)+r b t) t ∧
      r b t=deriv (centroid (μ b j l)) t-Vp b t (bp b t))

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
        ∀(j:Fin n)(l:Fin 4),CentroidRemainderData q L T κ Λ R M C τStar N ε μ Ω j l (G j l) :=by
  dsimp only
  obtain ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,hSelect⟩:=
    HierarchyMatchedLowerPhysicalVolterraC1.exists_constants hc hc1 hObs hκ hκmax
  refine ⟨η0,hη0,τStar,hStar,Λ,hΛ,C,hC,J,hJ,hTime,?_⟩
  intro H T q L δ n N hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    Ω Ω0 X Y hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  obtain ⟨G,hDonor,hPhysical,hReceiver⟩:=hSelect hT hTH hq hL hScale hδ hδmax hMargin hnN hη ε hε
    hflow hΩtr hΩ1 hΩTop μ μ0 σ hσ hσhi hMatched htr hInit h1 hTop hpos hmass hCS hμ
    hsep hcarrier hLocal b0 hDisk
  refine ⟨G,hDonor,hPhysical,hReceiver,?_⟩
  intro j l
  dsimp only [CentroidRemainderData]
  let d:=Scales.d q L j
  let τ:=Scales.tau q L j
  let η:=Scales.eta q L j
  let Hcmp:=min (T/τ) τStar
  let M:=7*((512/cGap^2)+(33554432/cGap^4)+(1179648/cGap^4)*(16/cGap)^2)*(16/cGap)
  let Vp:=fun b t=>HierarchyVelocitySplitting.nonself q L (N b) j l ε (fun j l=>μ b j l t)
  let Vn:=fun b=>velocity 0 τ d (Vp b)
  let ν:=fun b s=>density d 1 (μ b j l (time 0 τ s))
  let bp:=fun b t=>center (μ b j l t)
  let A:=TranslatedGradientDifference.norm (d*(σObs/4)) (Vp 0) (Vp 1) (bp 0) (bp 1)
  let D:=fun s=>wienerNorm (κ/2-Λ*s) 1
    (coefficients (weight (κ/4) 1) (G j l 0 (s/η^2)-G j l 1 (s/η^2)))
  let r:=fun b t=>(∫x:Plane,μ b j l t x • Vp b t x)-Vp b t (bp b t)
  have hd:0<d:=Scales.d_pos q L j
  have hτ:0<τ:=Scales.tau_pos q L j
  have hjN (b:Fin 2):j.val≤N b:=j.isLt.le.trans (hnN b)
  intro t ht hClock
  have htH (b:Fin 2):t∈Icc (0:ℝ) (H b):=⟨ht.1,ht.2.trans (hTH b)⟩
  have htime:time 0 τ (t/τ)=t:=by simp only [time,zero_add,mul_div_cancel₀ _ hτ.ne']
  have hs:t/τ∈Icc (0:ℝ) Hcmp:=
    ⟨div_nonneg ht.1 hτ.le,le_min ((div_le_div_iff_of_pos_right hτ).mpr ht.2) hClock⟩
  have hcur1 (b:Fin 2) (k:ℕ) (hk:k≤N b) (v:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow b) (htr b k hk v)
      (h1 b k hk v) t (htH b)).1
  have hcurTop (b:Fin 2) (k:ℕ) (hk:k≤N b) (v:Fin 4):=
    (Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at (hflow b) (htr b k hk v)
      (hTop b k hk v) t (htH b)).1
  have hProb (b:Fin 2):=ActiveTransportTransfer.properties_of_original_transport
    ((hflow b).inverse_at t (htH b)) (htr b j (hjN b) l t (htH b))
      (memLp_one_iff_integrable.mp (h1 b j (hjN b) l)) (hpos b j (hjN b) l)
  have hMass (b:Fin 2):(∫x:Plane,μ b j l t x)=1:=(hProb b).2.2.trans (hmass b j (hjN b) l)
  have hMom (b:Fin 2):=
    SourceProbabilityMoments.centroid hd (hcurTop b j (hjN b) l) (hcarrier b t ht j (hjN b) l)
  have hFirst (b:Fin 2):Integrable (fun y:Plane=>ν b (t/τ) y • y) volume ∧
      center (ν b (t/τ))=d⁻¹ • bp b t:=by
    simpa only [ν,htime,bp] using (hMom b).2
  have hSelf (b:Fin 2):=HierarchyCentroidAverage.self_free_mean q L (hjN b) ε
    (fun k v=>μ b k v t) l (hcur1 b) (hcurTop b)
  have hCanonical (b:Fin 2):canonicalVelocity (Ω b t)=
      canonicalVelocity (HierarchyVelocitySplitting.density q L (N b) ε (fun k v=>μ b k v t)):=by
    funext x
    exact (TransportedHierarchyIdentification.canonical_at q L (N b) ε (hflow b) (hΩtr b)
      (hΩ1 b) (hΩTop b) (μ b) (μ0 b) (htr b) (hInit b) (h1 b) (hTop b) t (htH b) x).2.2.2.1
  have hTotalI (b:Fin 2):Integrable (fun x:Plane=>μ b j l t x • canonicalVelocity (Ω b t) x) volume:=by
    rw [hCanonical b]
    exact (hSelf b).2.2.1
  have hNonselfI (b:Fin 2):Integrable (fun x:Plane=>μ b j l t x • Vp b t x) volume:=
    (hSelf b).2.2.2.1
  have hRate (b:Fin 2):=SourceCentroidRateScaling.rate hd 0 τ (t/τ)
    (μ b j l) (Vp b) (by simpa only [htime] using hNonselfI b)
  have hScaleR (b:Fin 2):
      (∫y:Plane,ν b (t/τ) y • Vn b (t/τ) y)-Vn b (t/τ) (center (ν b (t/τ)))=(τ/d) • r b t:=by
    have hMean: (∫y:Plane,ν b (t/τ) y • Vn b (t/τ) y)=
        (τ/d) • (∫x:Plane,μ b j l t x • Vp b t x):=by
      simpa only [ν,Vn,TransportMoment.centroidRate,htime] using hRate b |>.2
    have hCenter:d • center (ν b (t/τ))=bp b t:=by
      rw [(hFirst b).2,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    rw [hMean]
    change _-(τ/d) • Vp b (time 0 τ (t/τ)) (d • center (ν b (t/τ)))=_
    rw [htime,hCenter,←smul_sub]
  have hFields:WienerSourceHistoryFields.Properties (η:=η) (H:=Hcmp) (ε:=ε l)
      (κ:=κ) (Λ:=Λ) (R:=σObs/4) (M:=M) (C:=C) ν Vn (G j l):=(hDonor j l).1.2.1
  have hObsBound:‖((∫y:Plane,ν 0 (t/τ) y • Vn 0 (t/τ) y)-Vn 0 (t/τ) (center (ν 0 (t/τ))))-
      ((∫y:Plane,ν 1 (t/τ) y • Vn 1 (t/τ) y)-Vn 1 (t/τ) (center (ν 1 (t/τ))))‖≤
      C*η^2*(M*D (t/τ)+η^2*τ*A t):=by
    have hh:=(hFields.2.2 ⟨t/τ,hs⟩).2.1
    have hNorm:=((hPhysical j l).1 (t/τ) hs).2.2.2.2.2
    rw [show τ*(t/τ)=t from mul_div_cancel₀ _ hτ.ne'] at hNorm
    rw [hNorm] at hh
    simpa only [MaterialDiskForcingTime.firstMoment,CorrectedEnergyStatic.center,τ,A,D,d,Vp,bp,mul_assoc] using hh
  have hBound:‖r 0 t-r 1 t‖≤C*η^2*((d/τ)*M*D (t/τ)+d*η^2*A t):=by
    rw [hScaleR 0,hScaleR 1,←smul_sub,norm_smul,Real.norm_of_nonneg (div_pos hτ hd).le] at hObsBound
    have hh:=mul_le_mul_of_nonneg_left hObsBound (div_pos hd hτ).le
    have hCancel:(d/τ)*(τ/d)=1:=by rw [div_mul_div_cancel₀ hτ.ne',div_self hd.ne']
    rw [←mul_assoc,hCancel,one_mul] at hh
    apply hh.trans_eq
    rw [mul_left_comm (d/τ) (C*η^2),mul_add]
    congr 1
    apply congrArg₂ (·+·)
    · exact (mul_assoc _ _ _).symm
    · calc
        (d/τ)*(η^2*τ*A t)=((d/τ)*τ)*η^2*A t:=by ac_rfl
        _=d*η^2*A t:=by rw [div_mul_cancel₀ _ hτ.ne']
  refine ⟨?_,hBound,?_,?_⟩
  · intro b
    exact ⟨hcur1 b j (hjN b) l,hcurTop b j (hjN b) l,(hProb b).2.1,hMass b,(hMom b).1,
      (hFirst b).1,(hFirst b).2,hTotalI b,hNonselfI b,(hRate b).1,hScaleR b⟩
  · intro τobs hτobs
    change (τobs/d)*‖r 0 t-r 1 t‖≤C*η^2*((τobs/τ)*M*D (t/τ)+τobs*η^2*A t)
    apply (mul_le_mul_of_nonneg_left hBound (div_pos hτobs hd).le).trans_eq
    rw [mul_left_comm (τobs/d) (C*η^2),mul_add]
    congr 1
    apply congrArg₂ (·+·)
    · calc
        (τobs/d)*((d/τ)*M*D (t/τ))=((τobs/d)*(d/τ))*M*D (t/τ):=by ac_rfl
        _=(τobs/τ)*M*D (t/τ):=by rw [div_mul_div_cancel₀ hd.ne']
    · calc
        (τobs/d)*(d*η^2*A t)=((τobs/d)*d)*η^2*A t:=by ac_rfl
        _=τobs*η^2*A t:=by rw [div_mul_cancel₀ _ hd.ne']
  · intro htO b
    have hTpos:0<H b:=hT.trans_le (hTH b)
    have hCentroid:=CanonicalCentroidC1.centroid_c1 hTpos (hflow b) (hΩtr b) (hΩ1 b) (hΩTop b)
      (htr b j (hjN b) l) (memLp_one_iff_integrable.mp (h1 b j (hjN b) l))
      (hCS b j (hjN b) l) (hμ b j (hjN b) l)
    have hJet:HasDerivAt (centroid (μ b j l))
        (∫x:Plane,μ b j l t x • Vp b t x) t:=by
      have hh:=hCentroid.2.2.2.1 t ⟨htO.1,htO.2.trans_le (hTH b)⟩
      rw [hCanonical b,(hSelf b).2.2.2.2] at hh
      exact hh
    have hR:Vp b t (bp b t)+r b t=(∫x:Plane,μ b j l t x • Vp b t x):=by
      dsimp only [r]
      abel
    exact ⟨hR.symm ▸ hJet,by rw [hJet.deriv]⟩

end EulerLean.Patch.HierarchyMatchedLowerCentroidRemainderC1
