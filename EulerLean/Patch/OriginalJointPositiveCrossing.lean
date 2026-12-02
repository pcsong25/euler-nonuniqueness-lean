import EulerLean.Patch.OriginalMaterialDonorQuery
import EulerLean.Patch.MaterialSignedStoppedLevel

/-! Simultaneous material geometry and signed growth up to the first
positive expanding level of the original triggered receiver. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalJointPositiveCrossing
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1 CorrectedEnergyStatic
open ClusterCorrectedTransport HierarchyQuietSelectedTriggeredInitializationC1
open HierarchyQuietSelectedLowerCoordinateC1 HierarchyQuietSelectedCommonProjectionsC1
open QuietHierarchyEulerParameterFamily (Parameters)
open MaterialGeometricFirstExit MaterialCombinedGeometricStop MaterialReceiverSectionPhase
open ReceiverShootingPhaseInterval OriginalReceiverStoppedCharts WeightedWienerSpace ReceiverFineWeightedIntegral
open HierarchyQuietSelectedCurrentConcentrationC1 ReceiverMaterialSupremum SelectedMaterialSignedGrowth
open StoppedWeightedReceiverCrossing OriginalMaterialDonorQuery PresectionReceiverTail PresectionDonorCoverage

/-- The inherited normalized entry error lies strictly below the target
on a single threshold valid at every receiver. -/
theorem eventually_entry_margin {q hStar : ℝ} (hq : 3≤q) (hh : 0<hStar) :
    ∀ᶠ L : ℝ in atTop,∀ n : ℕ,0<epsilon q L n ∧ epsilon q L n≤1 ∧
      (min (mStar/16) 1)*epsilon q L n<hStar := by
  filter_upwards [EarlyReceiverClock.eventually_base hq,EarlyReceiverClock.eventually_log_distance hq (1-Real.log hStar/4),
    eventually_ge_atTop (Real.log 8)] with L hBase hLog hL
  intro n
  obtain ⟨hNonneg,hε,_⟩ := hBase n
  have hPos := epsilon_pos (L_pos_of_log_eight_le hL) q n
  have hTiny : Real.exp (-4*Real.log (D q L n)) < hStar := by
    rw [←Real.exp_log hh]
    exact Real.exp_lt_exp.mpr (by linarith only [hLog n])
  exact ⟨hPos,hε.trans (Real.exp_le_one_iff.mpr (by linarith only [hNonneg])),
    ((mul_le_of_le_one_left hPos.le (min_le_right _ _)).trans hε).trans_lt hTiny⟩

private theorem initial_weak_prefix {J : Type*} [Finite J] {te H : ℝ} (hH : te<H)
    (Rc Rm Rv : J → ℝ) (core macroR var : J → ℝ → ℝ) (γ : J → ℝ → FullChartSmooth.AxesOffset)
    (hc : ∀ j,ContinuousOn (core j) (Icc te H)) (hm : ∀ j,ContinuousOn (macroR j) (Icc te H))
    (hv : ∀ j,ContinuousOn (var j) (Icc te H)) (hγ : ∀ j,ContinuousOn (γ j) (Icc te H))
    (hPast : ∀ t ∈ Icc (0:ℝ) te,Weak Rc Rm Rv core macroR var γ t) (hEntry : Strict Rc Rm Rv core macroR var γ te) :
    ∃ T ∈ Ioc te H,∀ t ∈ Icc (0:ℝ) T,Weak Rc Rm Rv core macroR var γ t := by
  have hStart : ∃ T ∈ Ioc te H,∀ t ∈ Icc te T,Weak Rc Rm Rv core macroR var γ t := by
    by_cases hBad : ∃ t ∈ Icc te H,¬Strict Rc Rm Rv core macroR var γ t
    · obtain ⟨T,hT,_,_,hWeak⟩ := first_exit hH.le Rc Rm Rv core macroR var γ hc hm hv hγ hEntry hBad
      exact ⟨T,hT,hWeak⟩
    · refine ⟨H,⟨hH,le_rfl⟩,?_⟩
      intro t ht j
      have h := (not_not.mp (fun hn=>hBad ⟨t,ht,hn⟩)) j
      exact ⟨h.1.le,h.2.1.le,h.2.2.1.le,interior_subset h.2.2.2⟩
  obtain ⟨T,hT,hNow⟩ := hStart
  refine ⟨T,hT,?_⟩
  intro t ht
  by_cases h : t≤te
  · exact hPast t ⟨ht.1,h⟩
  · exact hNow t ⟨(lt_of_not_ge h).le,ht.2⟩

/-- Every tested weak receiver prefix may query the higher donors on
that same physical interval. From strict geometric entry and the prior
history, the original signed equation forces a first positive crossing
before the logarithmic deadline and all current and lower faces stay
strict through this crossing. -/
theorem on_original_tags {q L B K ap δ rn CQ Λ Rp Cpair Cgrow Cgeo Ctail Csched c Cfr sEnt bound rateBound
    Cz Mr ent A Cboot hStar tol ta sout Tplus ζ θ : ℝ} {N : ℕ} {hq₀ : 1 < q}
    (p : Parameters q L B N) (u : ℝ → VortexState)
    (eQ : ∀ p : Parameters q L B N,LagrangianEulerEvolution q hq₀ (QuietHierarchyEulerParameterFamily.initial q L B p))
    (eT : ∀ ψ : ℝ,LagrangianEulerEvolution q hq₀ (TriggeredHierarchyInitialData.initial q L B p (u 0) ψ))
    (hQ : QuietData q L B δ rn CQ N eQ p) (hTag : TriggeredHierarchyEulerParameterFamily.TagData p (u 0) eT)
    (hFamily : SelectedMaterialOrdinaryGeometry.OnFamily q L B K ap δ rn CQ Λ Cpair Cgrow Cgeo Ctail Csched c Cfr sEnt bound rateBound
      Cz Mr ent A Cboot hStar tol N p u eQ eT)
    (ψ : ℝ) (k : Fin (N+1)) (hk : (k:ℕ)<N) (φQ : ℝ → ℝ) (hφ : QuietLift q L k (QuietHierarchyInitialCarrier.tag eQ p) φQ)
    (hε : 0<epsilon q L k) (hε₁ : epsilon q L k≤1) (hMargin : (min (mStar/16) 1)*epsilon q L k<hStar)
    (hh : 0<hStar) (he : 0≤ent) (hta : 0≤ta) (hsout : 0≤sout) (hζ₀ : 0≤ζ) (hζ₁ : ζ+(eta q L ((k:ℕ)+1))^2≤1)
    (hRp : 0<Rp) (hRrn : Rp<3*rn/4) (hRap : Rp≤ap/64) (hζ : ζ≤mStar/(32*Cz)) (hTol : tol ≤ mStar/(32*(1+Cboot))) :
    let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
    let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
    let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
    let te := time ta (tau q L ((k:ℕ)+1)) sout
    let V := schedule lambda ent cw hStar*(1+ell q L k)
    let H := time te (tau q L k) V
    let D := physicalDifference q L k μ
    let W := region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Weak
    let I := region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Strict
    H≤1 → H ≤ Csched*(∑ j ∈ Finset.Icc (k:ℕ) N,tau q L j*(1+ell q L j)) →
    te ≤ Csched*(∑ j ∈ Finset.Icc ((k:ℕ)+1) N,tau q L j*(1+ell q L j)) →
    (∃ x ∈ Icc psiMinus psiPlus,∃ m : ℤ,relative (μ 1) k te θ φQ=x+(m:ℝ)*Real.pi) →
    (0<te → CompactThrough q L Ctail te ((k:ℕ)+1) (μ 1)) →
    (0<te → ∀ m, (k:ℕ)+1 ≤ m → m+1≤N → ThroughHorizon q L δ Ctail K te N m (Ω 1) (μ 1)) →
    (∀ t ∈ Icc (0:ℝ) te,W t) → I te →
    (∀ T ∈ Ioc te H,(∀ t ∈ Icc (0:ℝ) T,W t) →
      DonorWindow q L δ rn ap K Rp Cpair Cgrow Cgeo Ctail Tplus ta sout ζ θ T N k (Ω 1) (μ 1) μ₀ u) →
    ∃ v ∈ Ioo ent V,
      let T := time te (tau q L k) v
      D T=hStar ∧ (∀ t ∈ Icc (0:ℝ) T,W t) ∧ (∀ t ∈ Icc te T,I t) ∧
      (∀ t ∈ Ico te T,|D t|<hStar) ∧
      (∀ s ∈ Icc (0:ℝ) v,-hStar<D (time te (tau q L k) s) ∧ |D (time te (tau q L k) s)|≤hStar) ∧
      CurrentConcentrationData q L δ rn c CQ Cfr hStar sEnt te v k Ω μ ∧
      ∃ (Φ : Fin ((k:ℕ)+1) → Fin 2 → ℝ → ℝ) (G : Fin (k:ℕ) → Fin 4 → Fin 2 → ℝ → Space ℤ),
        ClosedParameterData q L T k μ Φ ∧ ContinuousOn (coordinateMaximum q L (1/4) Λ μ k Φ G) (Icc 0 T) ∧
        (∀ s ∈ Icc (0:ℝ) v,‖(positionRatio q L k)⁻¹ • (actualDifference q L te k μ Φ s).2.2‖≤1/2) ∧
        SelectedMaterialAuxiliaryComparison.PrefixBound q L Λ te v bound rateBound k μ Φ G ∧
        Prefix q L Λ te v θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G := by
  dsimp only
  intro hH₁ hSchH hSchE hPhase hPrev hDeep hPast hEntry hDonor
  let Ω := fun h : Fin 2 => if h=0 then (eQ p).vorticity else (eT ψ).vorticity
  let μ := fun h : Fin 2 => if h=0 then QuietHierarchyInitialCarrier.tag eQ p else TriggeredHierarchyFiniteTagDataC1.tag p (u 0) eT ψ
  let μ₀ := TriggeredHierarchyFiniteTagDataC1.initialTag q L B p (u 0) ψ
  let te := time ta (tau q L ((k:ℕ)+1)) sout
  let τ := tau q L k
  let V := schedule lambda ent cw hStar*(1+ell q L k)
  let H := time te τ V
  let W := region q L δ rn CQ k (Ω 1) (μ 1) μ₀ Weak
  let D := physicalDifference q L k μ
  have hte : 0≤te := add_nonneg hta (mul_nonneg (tau_pos q L ((k:ℕ)+1)).le hsout)
  have hτ : 0<τ := tau_pos q L k
  have hw : 0<cw := div_pos ReceiverShootingPhaseInterval.properties.1 (by norm_num)
  have hV : 0<V := he.trans_lt (schedule_exceeds lambda_pos he hw hh hε hε₁).1
  have hH : te<H := lt_add_of_pos_right _ (mul_pos hτ hV)
  have hTime : (H-te)/τ=V := by dsimp only [H,time];rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hQuery (T : ℝ) (hT : T ∈ Ioc te H) (hW : ∀ t ∈ Icc (0:ℝ) T,W t) :=
    OriginalMaterialDonorQuery.at_endpoint p u eQ eT hQ hFamily ψ k hk φQ hφ hta hsout hζ₀ hζ₁ hRp hRrn hRap hζ
      (hT.2.trans hH₁) hT.1 (hT.2.trans hSchH) hSchE hPhase hPrev hDeep hW (hDonor T hT hW)
  have hCont (j : Fin ((k:ℕ)+1)) := MaterialGeometricFirstExit.continuous_original_monitors p (u 0) hTag ψ
    ⟨j,Nat.lt_succ_of_le ((Nat.le_of_lt_succ j.isLt).trans hk.le)⟩
  have hSub : Icc te H ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hte hH₁
  obtain ⟨T₀,hT₀,hWeak₀⟩ := initial_weak_prefix hH _ _ _ _ _ _ _
    (fun j=>(hCont j).1.mono hSub) (fun j=>(hCont j).2.1.mono hSub)
    (fun j=>(hCont j).2.2.1.mono hSub) (fun j=>(hCont j).2.2.2.mono hSub) hPast hEntry
  have hDentry := (hQuery T₀ hT₀ hWeak₀).1.trans_lt hMargin
  obtain ⟨T,hT,hWeak,hStop,_⟩ := MaterialCombinedGeometricStop.on_original_tags hte hH.le hH₁ hk.le
    p u eQ eT hQ hTag ψ hPast hEntry hDentry (fun T hT hW hD=>by
      obtain ⟨Φ,G,_,_,_,hRows⟩ := (hQuery T hT hW).2
      exact (hRows hD).2.2.2.2)
  have hLT : te<T := by
    rcases hStop.2.2.2 with ⟨hEnd,_⟩|⟨hPos,_⟩
    · exact hH.trans_eq hEnd.symm
    · exact hPos
  let v := (T-te)/τ
  obtain ⟨hv,hEnd,hClosed,_,hAlt⟩ := receiver_clock hτ hT hStop
  rw [hTime] at hv hAlt
  obtain ⟨Φ,G,hPar,hCoarse,hTrace,hRows⟩ := (hQuery T ⟨hLT,hT.2⟩ hWeak).2
  obtain ⟨hX,hW,hP,hCon,_⟩ := hRows hStop.2.2.1
  let Δ := MaterialReceiverExpandingEquation.difference q L te k μ (Φ (Fin.last (k:ℕ)))
  have hAt : D T=Δ v := hEnd ▸ hTrace v ⟨hv.1,le_rfl⟩
  have hAbs : |Δ v|≤hStar := (congrArg abs hAt).ge.trans (hStop.2.2.1 T ⟨hLT.le,le_rfl⟩)
  have hFace : v=V ∨ |Δ v|=hStar := by
    rcases hAlt with ⟨h,_⟩|⟨_,hEq|hEq⟩
    · exact Or.inl h
    · exact Or.inr ((congrArg abs hAt).symm.trans ((congrArg abs hEq).trans (abs_of_pos hh)))
    · exact Or.inr ((congrArg abs hAt).symm.trans ((congrArg abs hEq).trans (abs_neg hStar |>.trans (abs_of_pos hh))))
  have hPrefix : Prefix q L Λ te v θ ζ tol Cz Mr ent A Cboot hStar N k Ω μ u φQ Φ G := hP
  obtain ⟨hAfter,hHit,hShort,hNeg⟩ := MaterialSignedStoppedLevel.at_endpoint
    (q:=q) (L:=L) (Λ:=Λ) (te:=te) (U:=v) (θ:=θ) (ζ:=ζ) (tol:=tol) (Cz:=Cz) (Mr:=Mr) (ent:=ent)
    (A:=A) (Cboot:=Cboot) (hStar:=hStar) (N:=N) (n:=(k:ℕ)) (Ω:=Ω) (μ:=μ) (u:=u) (φQ:=φQ) (Φ:=Φ) (G:=G)
    hε hε₁ hh he hζ hTol hPhase hPrefix hv hAbs hFace
  refine ⟨v,⟨hAfter,hShort⟩,?_,?_,?_,?_,?_,hCon,Φ,G,?_,?_,hX,hW,hP⟩
  · exact (congrArg D hEnd).trans (hAt.trans hHit)
  · exact hEnd.symm ▸ hWeak
  · exact hEnd.symm ▸ hStop.1
  · exact hEnd.symm ▸ hStop.2.1
  · intro s hs
    exact ⟨(hNeg s hs).trans_eq (hTrace s hs).symm,(hClosed s hs).2⟩
  · exact hEnd.symm ▸ hPar
  · exact hEnd.symm ▸ hCoarse

end EulerLean.Patch.OriginalJointPositiveCrossing
