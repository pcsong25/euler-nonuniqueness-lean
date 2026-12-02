import EulerLean.Vortex.SourceArcSectionMargins
import EulerLean.Foundation.TransverseCrossing

/-!
# An actual first transverse crossing from SAME-orbit margins

Source PDF pp.35--36,60--61. One actual isolated orbit and its genuine
positive-branch data determine the reference crossing, full reference
horizon and all tolerances BEFORE every common rotation/current path.
The current path needs only closed continuity and actual interior
centered-field-plus-error jets. The literal radius chain rule supplies
its TRUE section derivative; the derived positive band and strict signs
then give a real crossing by existing IVT/MVT calculus.

The crossing is the unique root on the ENTIRE earlier interval ending
at the right band endpoint. Its time and outgoing-state errors retain
the actual uniform discrepancy Delta. No current crossing, section jet,
phase choice, global time-C1 extension or Euler existence is assumed.
The full provided Tplus horizon is honest; a truncated earlier physical
history alone does not give an outgoing crossing. The separate hierarchy
consumer must derive all current-path jets/errors and matched entry data.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceArcTransverseCrossing
open Set ConfigurationField

theorem exists_constants {a Rout:ℝ} (ha:a<0) (u:ℝ→VortexState)
    (hu:∀t∈Ioi a,HasDerivAt u (isolatedField (u t)) t)
    (hfree:∀t∈Ioi a,u t∈Vortex.collisionFree)
    (hA:Intrinsic.A (u 0).1 (u 0).2=1) (hV:ActualSaddle.V (u 0).1 (u 0).2=0)
    (hU:0<ActualSaddle.U (u 0).1 (u 0).2) (hC:0<Intrinsic.C (u 0).1 (u 0).2)
    (hRout:Intrinsic.R (u 0).1 (u 0).2<Rout) :
    ∃ Ta>0,Intrinsic.R (u Ta).1 (u Ta).2=Rout ∧
      (∀t∈Ici (0:ℝ),Intrinsic.R (u t).1 (u t).2=Rout →t=Ta) ∧
    ∃ Tplus>Ta,∃ b>0,b<Ta ∧Ta+b<Tplus ∧
    ∃ δ0>0,∃ ρ0>0,∃ Ctime>0,∃ Cstate>0,
    ∀q:Circle,∀Y E:ℝ→Configuration,∀Δ:ℝ,0≤Δ →Δ≤δ0 →
      ContinuousOn Y (Icc (0:ℝ) Tplus) →
      (∀t∈Ioo (0:ℝ) Tplus,
        HasDerivAt Y (SourceArcFieldLipschitz.centeredField (Y t)+E t) t) →
      (∀t∈Ioo (0:ℝ) Tplus,‖E t‖≤ρ0) →
      (∀t∈Icc (0:ℝ) Tplus,‖Y t-SourceArcCenteredReference.reference q u t‖≤Δ) →
      ∃ sout∈Ioo (Ta-b) (Ta+b),SourceSectionRadius.radius (Y sout)=Rout ∧
        HasDerivAt (fun t=>SourceSectionRadius.radius (Y t))
          (SourceSectionRadius.rate (Y sout)+(fderiv ℝ SourceSectionRadius.radius (Y sout)) (E sout)) sout ∧
        0<SourceSectionRadius.rate (Y sout)+(fderiv ℝ SourceSectionRadius.radius (Y sout)) (E sout) ∧
        (∀s∈Icc (0:ℝ) (Ta+b),SourceSectionRadius.radius (Y s)=Rout →s=sout) ∧
        |sout-Ta|≤Ctime*Δ ∧
        ‖Y sout-SourceArcCenteredReference.reference q u Ta‖≤Cstate*Δ := by
  obtain ⟨Ta,hTa,hCross,hUnique,Tplus,hTaTp,b,hb,hbTa,hRight,m,hm,margin,hMargin,
    ε,hε,Cg,hCg,Mref,hMref,hData⟩:=
    SourceArcSectionMargins.exists_margins ha u hu hfree hA hV hU hC hRout
  let δ0:=min ε (margin/(2*Cg))
  let ρ0:=m/Cg
  let Ctime:=Cg/m
  let Cstate:=1+Mref*(Cg/m)
  have hδ0:0<δ0:=by dsimp only [δ0];positivity
  have hρ0:0<ρ0:=div_pos hm hCg
  have hCtime:0<Ctime:=div_pos hCg hm
  have hCstate:0<Cstate:=by dsimp only [Cstate];positivity
  refine ⟨Ta,hTa,hCross,hUnique,Tplus,hTaTp,b,hb,hbTa,hRight,
    δ0,hδ0,ρ0,hρ0,Ctime,hCtime,Cstate,hCstate,?_⟩
  intro q Y E Δ hΔ0 hΔ hYC hYjet hE hClose
  let R:=SourceArcCenteredReference.reference q u
  let f:=fun t=>SourceSectionRadius.radius (Y t)-Rout
  have hQ:=hData q
  have hTplus:0<Tplus:=hTa.trans hTaTp
  have hLeft:0<Ta-b:=sub_pos.mpr hbTa
  have hBand:Icc (Ta-b) (Ta+b)⊆Icc (0:ℝ) Tplus:=Icc_subset_Icc hLeft.le hRight.le
  have hBandOpen:Icc (Ta-b) (Ta+b)⊆Ioo (0:ℝ) Tplus:=by
    intro t ht
    exact ⟨hLeft.trans_le ht.1,ht.2.trans_lt hRight⟩
  have hΔε:Δ≤ε:=hΔ.trans (min_le_left _ _)
  have hΔmargin:Cg*Δ≤margin/2:=by
    have hh:Δ≤margin/(2*Cg):=hΔ.trans (min_le_right _ _)
    have hh':Δ*(2*Cg)≤margin:=(le_div_iff₀ (by positivity : 0<2*Cg)).mp hh
    nlinarith only [hh']
  have hBounds (t:ℝ) (ht:t∈Icc (0:ℝ) Tplus):=
    hQ.2.2.2.2 t ht (Y t) ((hClose t ht).trans hΔε)
  have hValue (t:ℝ) (ht:t∈Icc (0:ℝ) Tplus) :
      |SourceSectionRadius.radius (Y t)-SourceSectionRadius.radius (R t)|≤Cg*Δ:=
    (hBounds t ht).2.2.trans (mul_le_mul_of_nonneg_left (hClose t ht) hCg.le)
  have hJet (t:ℝ) (ht:t∈Ioo (0:ℝ) Tplus) :
      HasDerivAt (fun s=>SourceSectionRadius.radius (Y s))
        (SourceSectionRadius.rate (Y t)+(fderiv ℝ SourceSectionRadius.radius (Y t)) (E t)) t:=by
    have hD:=(SourceSectionRadius.contDiffAt_radius (hBounds t (Ioo_subset_Icc_self ht)).1).differentiableAt
      (by simp)
    simpa only [Function.comp_def,map_add,SourceSectionRadius.rate] using
      hD.hasFDerivAt.comp_hasDerivAt t (hYjet t ht)
  have hFC:ContinuousOn f (Icc (0:ℝ) Tplus):=
    (SourceSectionRadius.continuous_radius.comp_continuousOn hYC).sub continuousOn_const
  have hDeriv (t:ℝ) (ht:t∈Icc (Ta-b) (Ta+b)) :
      m<SourceSectionRadius.rate (Y t)+(fderiv ℝ SourceSectionRadius.radius (Y t)) (E t):=by
    have hRate:=hQ.2.2.2.1 t ht (Y t) ((hClose t (hBand ht)).trans hΔε)
    have hNorm:‖(fderiv ℝ SourceSectionRadius.radius (Y t)) (E t)‖≤m:=by
      calc _≤‖fderiv ℝ SourceSectionRadius.radius (Y t)‖*‖E t‖:=
              (fderiv ℝ SourceSectionRadius.radius (Y t)).le_opNorm _
           _≤Cg*ρ0:=mul_le_mul (hBounds t (hBand ht)).2.1 (hE t (hBandOpen ht))
              (norm_nonneg _) hCg.le
           _=m:=by dsimp only [ρ0];field_simp
    rw [Real.norm_eq_abs] at hNorm
    linarith only [hRate,(abs_le.mp hNorm).1]
  have hBefore (t:ℝ) (ht:t∈Icc (0:ℝ) (Ta-b)) : f t<0:=by
    have htT:t∈Icc (0:ℝ) Tplus:=⟨ht.1,ht.2.trans (by linarith only [hb,hRight])⟩
    have hRef:=hQ.2.1 t ht
    have hVal:=hValue t htT
    dsimp only [f,R]
    linarith only [hRef,(abs_le.mp hVal).2,hΔmargin,hMargin]
  have hAfter:0<f (Ta+b):=by
    have hRef:=hQ.2.2.1
    have hVal:=hValue (Ta+b) ⟨by linarith only [hTa,hb],hRight.le⟩
    dsimp only [f,R]
    linarith only [hRef,(abs_le.mp hVal).1,hΔmargin,hMargin]
  have hab:Ta-b<Ta+b:=by linarith only [hb]
  have hfD (t:ℝ) (ht:t∈Ioo (Ta-b) (Ta+b)) :
      HasDerivAt f (SourceSectionRadius.rate (Y t)+(fderiv ℝ SourceSectionRadius.radius (Y t)) (E t)) t:=
    (hJet t (hBandOpen (Ioo_subset_Icc_self ht))).sub_const Rout
  have hd (t:ℝ) (ht:t∈Ioo (Ta-b) (Ta+b)) : m≤deriv f t:=by
    rw [(hfD t ht).deriv]
    exact (hDeriv t (Ioo_subset_Icc_self ht)).le
  obtain ⟨sout,hRoot,hRootUnique⟩:=TransverseCrossing.unique_zero hab (hFC.mono hBand)
    (fun t ht=>hm.trans_le (hd t ht))
    (hBefore (Ta-b) ⟨hLeft.le,le_rfl⟩) hAfter
  have hsout:Ioo (Ta-b) (Ta+b) sout:=by
    constructor
    · by_contra hh
      have he:sout=Ta-b:=le_antisymm (le_of_not_gt hh) hRoot.1.1
      have hz:=hRoot.2
      rw [he] at hz
      linarith only [hBefore (Ta-b) ⟨hLeft.le,le_rfl⟩,hz]
    · by_contra hh
      have he:sout=Ta+b:=le_antisymm hRoot.1.2 (le_of_not_gt hh)
      have hz:=hRoot.2
      rw [he] at hz
      linarith only [hAfter,hz]
  have hRefTa:SourceSectionRadius.radius (R Ta)=Rout:=by
    exact ((SourceSectionRadius.radius_rotation q _).trans
      (SourceSectionRadius.radius_central _ _)).trans hCross
  have hTime:|sout-Ta|≤Ctime*Δ:=by
    have hTaBand:Ta∈Icc (Ta-b) (Ta+b):=⟨by linarith only [hb],by linarith only [hb]⟩
    have hDist:=TransverseCrossing.root_distance_le (hFC.mono hBand) hd
      (fun t ht=>(hfD t ht).differentiableAt.differentiableWithinAt) hRoot.1 hTaBand hRoot.2
    have hVT:=hValue Ta ⟨hTa.le,hTaTp.le⟩
    rw [hRefTa] at hVT
    have hfTa:|f Ta|≤Cg*Δ:=hVT
    dsimp only [Ctime]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm).mpr
    nlinarith only [hDist,hfTa]
  have hState:‖Y sout-R Ta‖≤Cstate*Δ:=by
    have hDist:=hQ.1 Ta ⟨hTa.le,hTaTp.le⟩ sout (hBand hRoot.1)
    calc _≤‖Y sout-R sout‖+‖R sout-R Ta‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
         _≤Δ+Mref*(Ctime*Δ):=add_le_add (hClose sout (hBand hRoot.1))
            (hDist.trans (mul_le_mul_of_nonneg_left hTime hMref.le))
         _=Cstate*Δ:=by dsimp only [Cstate,Ctime];ring
  refine ⟨sout,hsout,sub_eq_zero.mp hRoot.2,hJet sout (hBandOpen hRoot.1),
    hm.trans (hDeriv sout hRoot.1),?_,hTime,hState⟩
  intro s hs hsR
  by_cases hLefts:s≤Ta-b
  · have hh:=hBefore s ⟨hs.1,hLefts⟩
    have hz:f s=0:=sub_eq_zero.mpr hsR
    linarith only [hh,hz]
  · exact hRootUnique s ⟨⟨le_of_not_ge hLefts,hs.2⟩,sub_eq_zero.mpr hsR⟩

end EulerLean.Vortex.SourceArcTransverseCrossing
