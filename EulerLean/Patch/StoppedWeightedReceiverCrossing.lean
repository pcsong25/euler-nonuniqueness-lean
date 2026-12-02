import EulerLean.Foundation.CurrentWeightedDifferenceIntegral
import EulerLean.Foundation.ContinuousSupportStop
import Mathlib.Topology.Order.Lattice
import EulerLean.Vortex.ReceiverShootingPhaseInterval

/-! Scalar stopped sign and first-contact consequences of the source's
variation-of-constants argument, printed39/59. The AC dynamics and the
remaining signed forcing/error rows are explicit scalar inputs. This does
not supply the full Euler remainder or remove any other physical stop. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.StoppedWeightedReceiverCrossing
open Set Filter MeasureTheory CurrentWeightedDifferenceIntegral
open scoped Topology

/-- Genuine AC/AE dynamics supply the original integrating-factor identity. -/
theorem weighted_identity {a Δ F : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hΔ : AbsolutelyContinuousOnInterval Δ 0 S)
    (ha : IntegrableOn a (Icc (0:ℝ) S)) (hF : IntegrableOn F (Icc (0:ℝ) S))
    (hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt Δ (a s*Δ s+F s) s) :
    ContinuousOn (weight a) (Icc (0:ℝ) S) ∧
    IntegrableOn (fun s => weight a s*F s) (Icc (0:ℝ) S) ∧
    ∀ s ∈ Icc (0:ℝ) S, weight a s*Δ s=Δ 0+∫ v in 0..s,weight a v*F v := by
  let K : ℝ → ℝ := fun s => ∫ v in 0..s,a v
  let H : ℝ → ℝ := fun s => weight a s*Δ s
  have hai : IntervalIntegrable a volume 0 S :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha
  have hK : AbsolutelyContinuousOnInterval K 0 S :=
    hai.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hw : AbsolutelyContinuousOnInterval (weight a) 0 S :=
    IntegratedGronwall.absolutelyContinuous_exp hK.neg
  have hH : AbsolutelyContinuousOnInterval H 0 S := hw.fun_mul hΔ
  have hwC : ContinuousOn (weight a) (Icc (0:ℝ) S) := hw.continuousOn.mono Icc_subset_uIcc
  have hwF : IntegrableOn (fun s => weight a s*F s) (Icc (0:ℝ) S) :=
    hF.continuousOn_mul hwC isCompact_Icc
  have hHD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      deriv H s=weight a s*F s := by
    filter_upwards [IntegratedGronwall.ae_hasDerivAt_primitive hS hai,hD] with s hks hds
    have hd := hks.neg.exp.mul hds
    have hEq : HasDerivAt H (weight a s*F s) s := by
      convert hd using 1 <;> first | rfl | (dsimp only [weight,Pi.neg_apply]; ring)
    exact hEq.deriv
  have hHD' : deriv H =ᵐ[(volume:Measure ℝ).restrict (Icc 0 S)]
      (fun s => weight a s*F s) := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hHD
  refine ⟨hwC,hwF,?_⟩
  intro s hs
  have hSub : uIcc 0 s ⊆ uIcc (0:ℝ) S := by
    simpa only [uIcc_of_le hs.1,uIcc_of_le hS] using Icc_subset_Icc le_rfl hs.2
  have he := intervalIntegral.integral_congr_ae_restrict
    (hHD'.filter_mono (ae_mono (Measure.restrict_mono
      (by rw [uIoc_of_le hs.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs.2)) le_rfl)))
  rw [(hH.mono hSub).integral_deriv_eq_sub] at he
  simpa only [H,weight,intervalIntegral.integral_same,neg_zero,Real.exp_zero,one_mul]
    using (show H s=H 0+∫ v in 0..s,weight a v*F v by linarith only [he])

/-- The inherited term and the remaining absolute-integral error are separate.
No sign of the error, nor positivity of the initial difference, is assumed. -/
theorem strict_faces {a Δ g R : ℝ → ℝ} {S ent ε I J flo fhi lo hi : ℝ}
    (hS : 0 ≤ S) (hε : 0 < ε)
    (hΔ : AbsolutelyContinuousOnInterval Δ 0 S)
    (ha : IntegrableOn a (Icc (0:ℝ) S))
    (hg : IntegrableOn g (Icc (0:ℝ) S)) (hR : IntegrableOn R (Icc (0:ℝ) S))
    (hD : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt Δ (a s*Δ s+ε*g s+R s) s)
    (hInitial : |Δ 0| ≤ I*ε)
    (hSignal : ∀ s ∈ Icc ent S, flo ≤ ∫ v in 0..s,weight a v*g v ∧
      (∫ v in 0..s,weight a v*g v) ≤ fhi)
    (hError : ∀ s ∈ Icc ent S, (∫ v in 0..s,weight a v*|R v|) ≤ J*ε)
    (hEnt : 0 ≤ ent) (hLo : lo < flo-I-J) (hHi : fhi+I+J < hi) :
    ContinuousOn (weight a) (Icc (0:ℝ) S) ∧
    ∀ s ∈ Icc ent S, lo*ε < weight a s*Δ s ∧ weight a s*Δ s < hi*ε := by
  have hF : IntegrableOn (fun s => ε*g s+R s) (Icc (0:ℝ) S) := (hg.const_mul ε).add hR
  obtain ⟨hw,_,hVOC⟩ := weighted_identity hS hΔ ha hF (hD.mono fun s hs => by
    simpa only [add_assoc] using hs)
  have hwg := hg.continuousOn_mul hw isCompact_Icc
  have hwR := hR.continuousOn_mul hw isCompact_Icc
  refine ⟨hw,?_⟩
  intro s hs
  have hs0 : 0 ≤ s := hEnt.trans hs.1
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 S := Icc_subset_Icc le_rfl hs.2
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr (hwg.mono_set hsub)
  have hRi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs0).mpr (hwR.mono_set hsub)
  have hEq : weight a s*Δ s=Δ 0+ε*(∫ v in 0..s,weight a v*g v)+
      ∫ v in 0..s,weight a v*R v := by
    rw [hVOC s ⟨hs0,hs.2⟩]
    simp_rw [mul_add,show ∀ v,weight a v*(ε*g v)=ε*(weight a v*g v) by intro v;ring]
    rw [intervalIntegral.integral_add (hgi.const_mul ε) hRi,intervalIntegral.integral_const_mul]
    ring
  have hAbs : |∫ v in 0..s,weight a v*R v| ≤ J*ε := by
    have hh := intervalIntegral.abs_integral_le_integral_abs
      (μ:=volume) (f:=fun v => weight a v*R v) hs0
    have habs (v : ℝ) : |weight a v*R v|=weight a v*|R v| := by
      rw [abs_mul,abs_of_pos (show 0 < weight a v from Real.exp_pos _)]
    simpa only [habs] using hh.trans (by simpa only [habs] using hError s hs)
  have hInit := abs_le.mp hInitial
  have hRem := abs_le.mp hAbs
  have hSigLo := mul_le_mul_of_nonneg_left (hSignal s hs).1 hε.le
  have hSigHi := mul_le_mul_of_nonneg_left (hSignal s hs).2 hε.le
  have hStrictLo := mul_lt_mul_of_pos_right hLo hε
  have hStrictHi := mul_lt_mul_of_pos_right hHi hε
  constructor <;> nlinarith only [hEq,hInit.1,hInit.2,hRem.1,hRem.2,hSigLo,hSigHi,hStrictLo,hStrictHi]

/-- The fixed schedule constant is chosen before epsilon and its logarithm. -/
def schedule (lam ent c hStar : ℝ) : ℝ :=
  max (ent+1) ((2/lam)*(1+max 0 (Real.log (hStar/c))))

theorem schedule_exceeds {lam ent c hStar ε : ℝ}
    (hlam : 0 < lam) (hEnt : 0 ≤ ent) (hc : 0 < c) (hhStar : 0 < hStar)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let C := schedule lam ent c hStar
    let ell := Real.log (1/ε)
    ent < C*(1+ell) ∧ hStar < c*ε*Real.exp ((lam/2)*(C*(1+ell))) := by
  let C := schedule lam ent c hStar
  let ell := Real.log (1/ε)
  have hLog : ell = -Real.log ε := by simp only [ell,one_div,Real.log_inv]
  have he0 : 0 ≤ ell := by rw [hLog];exact neg_nonneg.mpr (Real.log_nonpos hε.le hε1)
  have hC : ent+1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith only [hC,hEnt]
  have hScale : (2/lam)*(1+max 0 (Real.log (hStar/c))) ≤ C := le_max_right _ _
  have hAlpha : 1+max 0 (Real.log (hStar/c)) ≤ (lam/2)*C := by
    have hh := mul_le_mul_of_nonneg_left hScale (half_pos hlam).le
    have heq : (lam/2)*((2/lam)*(1+max 0 (Real.log (hStar/c))))=
        1+max 0 (Real.log (hStar/c)) := by field_simp
    rwa [heq] at hh
  have hAlpha1 : 1 ≤ (lam/2)*C := by linarith only [hAlpha,le_max_left 0 (Real.log (hStar/c))]
  have hCoeff : Real.log (hStar/c) < (lam/2)*C := by
    linarith only [hAlpha,le_max_right 0 (Real.log (hStar/c))]
  have hεexp : ε=Real.exp (-ell) := by rw [hLog,neg_neg,Real.exp_log hε]
  have hConst : hStar < c*Real.exp ((lam/2)*C) := by
    calc
      hStar=c*Real.exp (Real.log (hStar/c)) := by rw [Real.exp_log (div_pos hhStar hc)];field_simp
      _ < _ := mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hCoeff) hc
  constructor
  · have hh : C ≤ C*(1+ell) := by nlinarith only [mul_nonneg hCpos.le he0]
    linarith only [hC,hh]
  · refine hConst.trans_le ?_
    change c*Real.exp ((lam/2)*C) ≤ c*ε*Real.exp ((lam/2)*(C*(1+ell)))
    rw [hεexp,mul_assoc,←Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hAlpha1) he0]

theorem weighted_growth {a Δ : ℝ → ℝ} {T lam c ε : ℝ}
    (hT : 0 ≤ T) (hc : 0 < c) (hε : 0 < ε)
    (ha : IntegrableOn a (Icc (0:ℝ) T))
    (hRate : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 T)), lam/2 ≤ a s)
    (hWeighted : c*ε ≤ weight a T*Δ T) :
    c*ε*Real.exp ((lam/2)*T) ≤ Δ T := by
  have hai := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ha
  have hRate' : ∀ᵐ s ∂((volume:Measure ℝ).restrict (Icc 0 T)),lam/2 ≤ a s := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hRate
  have hInt := intervalIntegral.integral_mono_ae_restrict hT intervalIntegrable_const hai
    hRate'
  have hLower : (lam/2)*T ≤ ∫ s in 0..T,a s := by
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm] using hInt
  have hw : weight a T ≤ Real.exp (-((lam/2)*T)) :=
    Real.exp_le_exp.mpr (neg_le_neg hLower)
  have hΔpos : 0 < Δ T :=
    (mul_pos_iff_of_pos_left (show 0 < weight a T from Real.exp_pos _)).mp
      ((mul_pos hc hε).trans_le hWeighted)
  have hCancel : Real.exp (-((lam/2)*T))*Real.exp ((lam/2)*T)=1 := by
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ ≤ (weight a T*Δ T)*Real.exp ((lam/2)*T) :=
      mul_le_mul_of_nonneg_right hWeighted (Real.exp_pos _).le
    _ ≤ (Real.exp (-((lam/2)*T))*Δ T)*Real.exp ((lam/2)*T) := by gcongr
    _ = Δ T := by rw [mul_right_comm,hCancel,one_mul]

/-- A genuine joint first contact. The scalar dynamics, signed signal and
absolute-integral residual bounds are required only on current stopped
prefixes. The other monitor is an honest alternative, not silently removed.
All prior joint guards and the positive level guard are retained. -/
theorem first_joint_contact {a Δ g R monitor : ℝ → ℝ}
    {lam ent ε I J flo fhi lo hi hStar : ℝ}
    (hlam : 0 < lam) (hEnt : 0 ≤ ent) (hLo0 : 0 < lo) (hhStar : 0 < hStar)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hLo : lo < flo-I-J) (hHi : fhi+I+J < hi)
    (hInitial : |Δ 0| ≤ I*ε) (hInitialFace : Δ 0 < hStar)
    (hΔ : ContinuousOn Δ (Icc 0 (schedule lam ent lo hStar*(1+Real.log (1/ε)))))
    (hMonitor : ContinuousOn monitor (Icc 0 (schedule lam ent lo hStar*(1+Real.log (1/ε)))))
    (hMonitor0 : monitor 0 < 1)
    (hRows : ∀ S ∈ Icc (0:ℝ) (schedule lam ent lo hStar*(1+Real.log (1/ε))),
      (∀ s ∈ Icc (0:ℝ) S, monitor s ≤ 1 ∧ Δ s ≤ hStar) →
      AbsolutelyContinuousOnInterval Δ 0 S ∧ IntegrableOn a (Icc (0:ℝ) S) ∧
      IntegrableOn g (Icc (0:ℝ) S) ∧ IntegrableOn R (Icc (0:ℝ) S) ∧
      (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), HasDerivAt Δ (a s*Δ s+ε*g s+R s) s) ∧
      (∀ᵐ s ∂((volume:Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) ∧
      (∀ s ∈ Icc ent S, flo ≤ ∫ v in 0..s,weight a v*g v ∧
        (∫ v in 0..s,weight a v*g v) ≤ fhi) ∧
      (∀ s ∈ Icc ent S, (∫ v in 0..s,weight a v*|R v|) ≤ J*ε) ∧
      (∀ s ∈ Icc (0:ℝ) (min ent S), |Δ s| < hStar)) :
    ∃ S ∈ Ioc (0:ℝ) (schedule lam ent lo hStar*(1+Real.log (1/ε))),
      (monitor S=1 ∨ (ent < S ∧ Δ S=hStar)) ∧
      (∀ s ∈ Ico (0:ℝ) S, monitor s < 1 ∧ Δ s < hStar) ∧
      (∀ s ∈ Icc (0:ℝ) S, monitor s ≤ 1 ∧ Δ s ≤ hStar) ∧
      (∀ s ∈ Icc ent S, lo*ε < weight a s*Δ s ∧ weight a s*Δ s < hi*ε) ∧
      (∀ s ∈ Icc (0:ℝ) S, -hStar < Δ s) := by
  let T := schedule lam ent lo hStar*(1+Real.log (1/ε))
  obtain ⟨hEntT,hExceed⟩ := schedule_exceeds hlam hEnt hLo0 hhStar hε hε1
  have hT : 0 ≤ T := hEnt.trans hEntT.le
  let M : ℝ → ℝ := fun s => max (monitor s) (Δ s/hStar)
  have hMC : ContinuousOn M (Icc (0:ℝ) T) := hMonitor.sup (hΔ.div_const hStar)
  have hM0 : M 0 < 1 := max_lt hMonitor0 ((div_lt_one hhStar).mpr hInitialFace)
  have toGuards (S : ℝ)
      (hM : ∀ s ∈ Icc (0:ℝ) S,M s ≤ 1) :
      ∀ s ∈ Icc (0:ℝ) S,monitor s ≤ 1 ∧ Δ s ≤ hStar := by
    intro s hs
    exact ⟨(le_max_left _ _).trans (hM s hs),
      (div_le_one hhStar).mp ((le_max_right _ _).trans (hM s hs))⟩
  have hBad : ∃ t ∈ Icc (0:ℝ) T, 1 ≤ M t := by
    by_contra hn
    have hBelow : ∀ t ∈ Icc (0:ℝ) T,M t < 1 := by
      intro t ht
      exact not_le.mp (fun hh => hn ⟨t,ht,hh⟩)
    have hGuards := toGuards T (fun t ht => (hBelow t ht).le)
    obtain ⟨hAC,ha,hg,hR,hD,hRate,hSignal,hError,_⟩ := hRows T ⟨hT,le_rfl⟩ hGuards
    obtain ⟨_,hFaces⟩ := strict_faces hT hε hAC ha hg hR hD hInitial hSignal hError hEnt hLo hHi
    have hGrowing := weighted_growth hT hLo0 hε ha hRate (hFaces T ⟨hEntT.le,le_rfl⟩).1.le
    exact (not_lt_of_ge ((hGrowing.trans (hGuards T ⟨hT,le_rfl⟩).2))) hExceed
  obtain ⟨S,hS,hHit,hPrior⟩ := ContinuousSupportStop.exists_first_contact hT hMC hM0 hBad
  have hSclosed : S ∈ Icc (0:ℝ) T := ⟨hS.1.le,hS.2⟩
  have hMclosed : ∀ s ∈ Icc (0:ℝ) S,M s ≤ 1 := by
    intro s hs
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · exact (hPrior s ⟨hs.1,hlt⟩).le
    · simpa only [heq] using hHit.le
  have hGuards := toGuards S hMclosed
  obtain ⟨hAC,ha,hg,hR,hD,_,hSignal,hError,hEarly⟩ := hRows S hSclosed hGuards
  obtain ⟨_,hFaces⟩ := strict_faces hS.1.le hε hAC ha hg hR hD hInitial hSignal hError hEnt hLo hHi
  have hFace : monitor S=1 ∨ Δ S=hStar := by
    rcases le_total (monitor S) (Δ S/hStar) with hle | hle
    · right
      change max (monitor S) (Δ S/hStar)=1 at hHit
      rw [max_eq_right hle] at hHit
      simpa only [one_mul] using (div_eq_iff hhStar.ne').mp hHit
    · left
      simpa only [M,max_eq_left hle] using hHit
  have hFace' : monitor S=1 ∨ (ent < S ∧ Δ S=hStar) := by
    rcases hFace with hm | hd
    · exact Or.inl hm
    · right
      refine ⟨?_,hd⟩
      by_contra hn
      have hsEnt : S ≤ ent := le_of_not_gt hn
      have hh := hEarly S ⟨hS.1.le,le_min hsEnt le_rfl⟩
      rw [hd,abs_of_pos hhStar] at hh
      exact (lt_irrefl _) hh
  refine ⟨S,hS,hFace',?_,hGuards,hFaces,?_⟩
  · intro s hs
    exact ⟨(le_max_left _ _).trans_lt (hPrior s hs),
      (div_lt_one hhStar).mp ((le_max_right _ _).trans_lt (hPrior s hs))⟩
  · intro s hs
    by_cases he : s ≤ ent
    · exact (abs_lt.mp (hEarly s ⟨hs.1,le_min he hs.2⟩)).1
    · have hh := (hFaces s ⟨(le_of_not_ge he),hs.2⟩).1
      have hp : 0 < Δ s :=
        (mul_pos_iff_of_pos_left (show 0 < weight a s from Real.exp_pos _)).mp
          ((mul_pos hLo0 hε).trans hh)
      linarith only [hp,hhStar]

/-- Literal manuscript faces: separate inherited/remainder budget at most
mStar/4 strictly improves cw=mStar/4 and CW=2, hence both provisional
faces cw/2 and 2*CW. This is numerical algebra, not a residual supplier. -/
theorem source_margins {I J : ℝ}
    (hBudget : I+J ≤ Vortex.ReceiverShootingPhaseInterval.mStar/4) :
    Vortex.ReceiverShootingPhaseInterval.cw <
      3*Vortex.ReceiverShootingPhaseInterval.mStar/4-I-J ∧
    1+Vortex.ReceiverShootingPhaseInterval.mStar/4+I+J <
      Vortex.ReceiverShootingPhaseInterval.CW := by
  have hm := Vortex.ReceiverShootingPhaseInterval.properties.1
  have hm1 := Vortex.ReceiverShootingPhaseInterval.properties.2.1
  dsimp only [Vortex.ReceiverShootingPhaseInterval.cw,Vortex.ReceiverShootingPhaseInterval.CW]
  constructor <;> linarith only [hBudget,hm,hm1]

end EulerLean.Patch.StoppedWeightedReceiverCrossing
