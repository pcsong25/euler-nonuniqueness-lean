import EulerLean.Patch.OriginalMeasuredDirection
import EulerLean.Scales.OriginalSectionSchedule

/-! Uniform numerical payments for the actual measured transmitted
angle. All thresholds precede every cutoff and every query on the
original physical schedule; the section rotation remains fixed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.OriginalMeasuredDirectionPayment
open Set Filter MeasureTheory Euler Vortex Scales SourceNormalizationJetsC1
open OriginalMeasuredDirection
open scoped Topology

/-- The true actual-line angle is small on the original upper-exclusive
schedule, including time zero and the empty top schedule. -/
theorem line_on_schedule {q ap Csched tol:ℝ} (hq:3≤q) (hap:0<ap) (hCs:0≤Csched) (htol:0<tol) :
    ∀ᶠ L:ℝ in atTop,∀k N:ℕ,∀δ T tout S:ℝ,∀Ω:ℝ→Plane→ℝ,
    ∀μ:ℕ→Fin 4→ℝ→Plane→ℝ,0≤tout→0≤S→δ≤1/64→
    tout≤Csched*OriginalSectionSchedule.duration q L (k+1) N→
    SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap T tout S k N Ω μ→
    let Cline:=2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    3*Cline*(tout/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k)≤tol ∧
      |2*Complex.arg (MaterialReceiverSectionPhase.line μ k tout)|≤tol := by
  let Cline:=2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let P:=3*Cline
  have hP:0≤P:=by dsimp only [P,Cline];positivity
  filter_upwards [EarlyReceiverClock.eventually_pay (M:=0) (c:=1) hq zero_lt_one
      (by norm_num) hP htol 0 0,
    SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one] with L hPay hClock
  intro k N δ T tout S Ω μ hte hS hδ hSchedule hLine
  have hSchedule':tout≤Csched*(∑j∈Finset.Icc (k+1) N,tau q L j*(1+ell q L j)):=
    hSchedule.trans (mul_le_mul_of_nonneg_left
      (OriginalSectionSchedule.le_inclusive hq hClock.1 (k+1) N) hCs)
  have hAge: tout/tau q L k≤1:=
    (hClock.2.2 k (k+1) N (Nat.lt_succ_self k) tout hte hSchedule').le
  have hL:=L_pos_of_log_eight_le hClock.1
  have hp:positionRatio q L k≤(D q L k)⁻¹:=by
    rw [D_eq_one_sub_radialRatio_div,inv_div,le_div_iff₀ (sub_pos.mpr (radialRatio_lt_one hL k))]
    exact mul_le_of_le_one_right (positionRatio_pos q L k).le
      (sub_le_self _ (radialRatio_pos L k).le)
  let base:=tau q L k*h L^beta q+positionRatio q L k
  have hBase:0≤base:=add_nonneg (mul_nonneg (tau_pos q L _).le
    (Real.rpow_nonneg (h_pos L).le _)) (positionRatio_pos _ _ _).le
  have hBase':base≤epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹:=by
    dsimp only [base,ReferenceBox.width]
    linarith only [hp,(epsilon_pos hL q k).le,sq_nonneg (eta q L k)]
  have hPaid: P*(epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹)≤tol:=by
    have hh:=(hPay k).2.1.trans (hPay k).2.2
    simpa only [pow_zero,mul_one,zero_mul,Real.exp_zero] using hh
  have hAngle:=(MaterialReceiverSectionPhase.at_entry hte hS hδ hLine).2
  have hb: P*((tout/tau q L k)*base)≤tol:=
    (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hBase hAge).trans hBase') hP).trans hPaid
  have hNumeric:3*Cline*(tout/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k)≤tol:=by
    calc
      _=P*((tout/tau q L k)*base):=by dsimp only [P,Cline,base];ring
      _≤tol:=hb
  exact ⟨hNumeric,hAngle.trans hNumeric⟩

/-- Every original ordinary lift has its physical-zero real anchor,
independent of the input rotation and of the measured section. -/
theorem fixed_offset {X:Type*} {q L C Cphase Ta hStar:ℝ} {n k:ℕ}
    {ta:X→ℝ} {μ:X→ℕ→Fin 4→ℝ→Plane→ℝ} {θ:X→ℝ→ℝ}
    (hθ:∀x,AngularData q L C Cphase (ta x) n (μ x) (θ x))
    {μQ:ℕ→Fin 4→ℝ→Plane→ℝ} {φQ:ℝ→ℝ}
    (hQuiet:OriginalReceiverStoppedCharts.QuietLift q L k μQ φQ) (Q:Circle) :
    ∀x,θ x 0+φQ 0+outgoingConstant Ta hStar Q+Real.pi/4=
      outgoingConstant Ta hStar Q+Real.pi/4 := by
  intro x
  rw [(hθ x).2.2.1,hQuiet.2.2.1,zero_add,zero_add]

/-- The measured arc's existing target controls its time error. Only a
fixed numerical tolerance is chosen; no second orbit or section is used. -/
theorem time_error_at_target
    {q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate C K δ rn ap
      Rp Cp Cg target T ta phase sout tol:ℝ} {N k:ℕ}
    {uRef uOut:ℝ→VortexState} {Q:Circle} {Ω:ℝ→Plane→ℝ}
    {μ:ℕ→Fin 4→ℝ→Plane→ℝ}
    (hState:0<Cstate) (hTime:0≤Ctime) (hTarget:Ctime*target≤4*Cstate*tol)
    (hArc:OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cp Cg target T ta phase uRef uOut Q N k Ω μ)
    (hs:sout∈Icc (0:ℝ) (Ta+b))
    (hRoot:OriginalMeasuredSectionContinuity.measuredRadius q L ta (k+1) (μ (k+1)) sout=8*K^2) :
    Ctime*arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ≤tol ∧ |sout-Ta|≤tol := by
  obtain ⟨s,_,_,_,_,_,_,hE,_⟩:=hArc.2.2
  have hΔ:4*Cstate*arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ≤target:=by
    have hb:=(le_max_right _ _).trans hE
    simpa only [arcError,mul_assoc] using hb
  have hBound:Ctime*arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ≤tol:=by
    apply (mul_le_mul_iff_right₀ (show 0<4*Cstate by positivity)).mp
    calc
      _=Ctime*(4*Cstate*arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ):=by ring
      _≤Ctime*target:=mul_le_mul_of_nonneg_left hΔ hTime
      _≤4*Cstate*tol:=hTarget
  exact ⟨hBound,(measured_time_error hArc hs hRoot).trans hBound⟩

/-- The original angular price and both genuine quiet primitive prices
are paid uniformly before every index and every finite cutoff. -/
theorem direction_price_on_schedule {q B C Cphase Cp Csched tol:ℝ}
    (hq:3≤q) (hCphase:0<Cphase) (hCp:0≤Cp) (htol:0<tol) :
    ∀ᶠ L:ℝ in atTop,∀n:ℕ,∀ta:ℝ,0<ta→ta≤1→
    ta/tau q L n≤Csched*(1+ell q L n)→
    Cphase*angularPrice q L C ta n*(ta/tau q L n)+
      2*Cp*|B| *ReferenceBox.width q L n≤tol := by
  filter_upwards [OriginalReceiverAngularIntegral.angular_price_small_uniform hq (half_pos htol) hCphase
      (HierarchySourceActionIntegralC1.actionConstant (2*C))
      (HierarchySourceStableBoundC1.stableConstant (2*C))
      (HierarchySourceMidpointScaleC1.offsetConstant (2*C)) (4*(2*C)*(8192+256)) Csched,
    ReferenceBox.eventually_all_small hq (show 0≤2*Cp*|B| from by positivity) (half_pos htol)]
    with L hPrice hWidth
  intro n ta hta hta1 hSchedule
  have hp:=hPrice n ta hta hta1 hSchedule
  have hw:=(hWidth.2 n).le
  change Cphase*angularPrice q L C ta n*(ta/tau q L n)≤tol/2 at hp
  linarith only [hp,hw]

/-- The quiet original lift's native drift price is uniformly small at
the same scheduled physical section, including its physical-zero case. -/
theorem quiet_price_on_schedule {q D Csched tol:ℝ}
    (hq:3≤q) (hD:0≤D) (hCs:0≤Csched) (htol:0<tol) :
    ∀ᶠ L:ℝ in atTop,∀k N:ℕ,∀tout:ℝ,0≤tout→
    tout≤Csched*OriginalSectionSchedule.duration q L (k+1) N→
    D*ReferenceBox.width q L k*((tout/tau q L k)+(tout/tau q L k)^2)≤tol := by
  filter_upwards [ReferenceBox.eventually_all_small hq (show 0≤2*D by positivity) htol,
    SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one] with L hWidth hClock
  intro k N tout hte hSchedule
  have hSchedule':tout≤Csched*(∑j∈Finset.Icc (k+1) N,tau q L j*(1+ell q L j)):=
    hSchedule.trans (mul_le_mul_of_nonneg_left
      (OriginalSectionSchedule.le_inclusive hq hClock.1 (k+1) N) hCs)
  have hs0:0≤tout/tau q L k:=div_nonneg hte (tau_pos q L k).le
  have hs1:tout/tau q L k≤1:=
    (hClock.2.2 k (k+1) N (Nat.lt_succ_self k) tout hte hSchedule').le
  have hs:(tout/tau q L k)+(tout/tau q L k)^2≤2:=by
    nlinarith only [hs0,hs1,mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hw:0≤ReferenceBox.width q L k:=add_nonneg
    (mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)) (sq_nonneg _)
  exact ((mul_le_mul_of_nonneg_left hs (mul_nonneg hD hw)).trans_eq (by ring)).trans
    (hWidth.2 k).le

/-- The physical upper-exclusive schedule controls the donor's own
native clock, without requiring a separate assumed logarithmic bound. -/
theorem own_clock_on_schedule {q Csched:ℝ} (hq:3≤q) (hCs:0≤Csched) :
    ∀ᶠ L:ℝ in atTop,∀n N:ℕ,n<N→∀t:ℝ,0≤t→
    t≤Csched*OriginalSectionSchedule.duration q L n N→
    t/tau q L n≤(Csched+1)*(1+ell q L n) := by
  filter_upwards [SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one]
    with L hClock
  intro n N hn t _ht hSchedule
  have hNon (j:ℕ):0≤tau q L j*(1+ell q L j):=
    mul_nonneg (tau_pos q L j).le (add_nonneg zero_le_one (ell_nonneg hq hClock.1 j))
  have hTail0:0≤Csched*OriginalSectionSchedule.duration q L (n+1) N:=
    mul_nonneg hCs (Finset.sum_nonneg (fun j _=>hNon j))
  have hTail:Csched*OriginalSectionSchedule.duration q L (n+1) N/tau q L n≤1:=
    (hClock.2.2 n (n+1) N (Nat.lt_succ_self n) _ hTail0
      (mul_le_mul_of_nonneg_left (OriginalSectionSchedule.le_inclusive hq hClock.1 (n+1) N) hCs)).le
  have hRec:OriginalSectionSchedule.duration q L n N=
      tau q L n*(1+ell q L n)+OriginalSectionSchedule.duration q L (n+1) N:=by
    unfold OriginalSectionSchedule.duration
    exact Finset.sum_eq_sum_Ico_succ_bot hn _
  have hb: t/tau q L n≤Csched*(1+ell q L n)+1:=by
    calc
      _≤Csched*OriginalSectionSchedule.duration q L n N/tau q L n:=
        (div_le_div_iff_of_pos_right (tau_pos q L n)).mpr hSchedule
      _=Csched*(1+ell q L n)+Csched*OriginalSectionSchedule.duration q L (n+1) N/tau q L n:=by
        rw [hRec]
        field_simp [(tau_pos q L n).ne']
      _≤_:=add_le_add le_rfl hTail
  exact hb.trans (by nlinarith only [ell_nonneg hq hClock.1 n])

/-- One scale pays all four terms in the original measured relative
direction law. The arc uses its existing fixed target tolerance. All
levels and cutoffs follow that single scale, and the actual physical
schedule is upper-exclusive. In particular tol may be 1/128. -/
theorem measured_prices_small {q B C Cphase Cp D Csched ap tol:ℝ}
    (hq:3≤q) (hap:0<ap) (hCs:0≤Csched) (hCphase:0<Cphase) (hCp:0≤Cp)
    (hD:0≤D) (htol:0<tol) :
    ∀ᶠ L:ℝ in atTop,
    ∀ {Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K δ rn Rp Cpair Cgrowth
      target T ta phase sout Tline Sline:ℝ} {N k:ℕ}
      {uRef uOut:ℝ→VortexState} {Q:Circle} {Ω:ℝ→Plane→ℝ}
      {μ:ℕ→Fin 4→ℝ→Plane→ℝ},
    0<Cstate→0≤Ctime→Ctime*target≤4*Cstate*(tol/4)→
    0<ta→ta≤1→k+1<N→
    let tout:=ta+tau q L (k+1)*sout
    0≤tout→0≤Sline→δ≤1/64→
    tout≤Csched*OriginalSectionSchedule.duration q L (k+1) N→
    OriginalOrdinaryArcStages.FullArcData q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate
      C K δ rn ap Rp Cpair Cgrowth target T ta phase uRef uOut Q N k Ω μ→
    sout∈Icc (0:ℝ) (Ta+b)→
    OriginalMeasuredSectionContinuity.measuredRadius q L ta (k+1) (μ (k+1)) sout=8*K^2→
    SelectedCurrentAdjacentLineHelper.CurrentAdjacentData q L δ ap Tline tout Sline k N Ω μ→
    let Cline:=2*(2*(256/(ap/2)^2+8/(ap/2))+272)
    let s:=tout/tau q L k
    Cphase*angularPrice q L C ta (k+1)*(ta/tau q L (k+1))+
      2*Cp*|B| *ReferenceBox.width q L (k+1)+
      Ctime*arcError q L Tplus cstar Cgeometry CArc C ta phase uRef (k+1) μ+
      D*ReferenceBox.width q L k*(s+s^2)+
      3*Cline*s*(tau q L k*h L^beta q+positionRatio q L k)≤tol := by
  have hQuarter:0<tol/4:=by positivity
  filter_upwards [direction_price_on_schedule (B:=B) (C:=C) (Cp:=Cp) (Csched:=Csched+1)
      hq hCphase hCp hQuarter,
    quiet_price_on_schedule hq hD hCs hQuarter,
    line_on_schedule hq hap hCs hQuarter,
    own_clock_on_schedule hq hCs] with L hDirection hQuiet hLinePay hOwnClock
  intro Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate K δ rn Rp Cpair Cgrowth
    target T ta phase sout Tline Sline N k uRef uOut Q Ω μ
    hState hTime hTarget hta hta1 hk
  dsimp only
  intro hTout hS hδ hSchedule hArc hs hRoot hLine
  have htaTout:ta≤ta+tau q L (k+1)*sout:=le_add_of_nonneg_right
    (mul_nonneg (tau_pos q L (k+1)).le hs.1)
  have hNative:ta/tau q L (k+1)≤(Csched+1)*(1+ell q L (k+1)):=
    ((div_le_div_iff_of_pos_right (tau_pos q L (k+1))).mpr htaTout).trans
      (hOwnClock (k+1) N hk _ hTout hSchedule)
  have hDirectionPaid:=hDirection (k+1) ta hta hta1 hNative
  have hTimePaid:=(time_error_at_target hState hTime hTarget hArc hs hRoot).1
  have hQuietPaid:=hQuiet k N (ta+tau q L (k+1)*sout) hTout hSchedule
  have hLinePaid:=(hLinePay k N δ Tline (ta+tau q L (k+1)*sout) Sline Ω μ
    hTout hS hδ hSchedule hLine).1
  linarith only [hDirectionPaid,hTimePaid,hQuietPaid,hLinePaid]

/-- A positive arc target satisfying the numerical time margin is
chosen once before the uniform scale and every finite family. -/
theorem exists_target {Ctime Cstate tol:ℝ} (hTime:0≤Ctime) (hState:0<Cstate) (htol:0<tol) :
    ∃target:ℝ,0<target ∧ Ctime*target≤4*Cstate*(tol/4) := by
  let target:=Cstate*tol/(1+Ctime)
  have hDen:0<1+Ctime:=by linarith only [hTime]
  refine ⟨target,div_pos (mul_pos hState htol) hDen,?_⟩
  calc
    _=(Cstate*tol)*(Ctime/(1+Ctime)):=by dsimp only [target];ring
    _≤(Cstate*tol)*1:=mul_le_mul_of_nonneg_left ((div_le_one hDen).mpr (by linarith))
      (mul_pos hState htol).le
    _=4*Cstate*(tol/4):=by ring

end EulerLean.Patch.OriginalMeasuredDirectionPayment
