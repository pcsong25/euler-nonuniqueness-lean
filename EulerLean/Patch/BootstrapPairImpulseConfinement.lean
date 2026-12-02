import EulerLean.Patch.BootstrapPairImpulseRate
import EulerLean.Foundation.LogDistanceAC
import EulerLean.Foundation.SublinearMomentGronwall
import EulerLean.Euler.RestartedIntervalFlow

/-! Integrating the signed, neutral-pair estimate from its actual
outgoing time in Proposition 4.5. The ordinary entry uses the preceding
compact bound, while the finest configuration has zero signed offset. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapPairImpulseConfinement
open Set Filter MeasureTheory Euler Vortex Scales
open BootstrapFinitePair BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open HierarchySourceCurrentWeightedDefectC1 BootstrapPairImpulseRate
open scoped Topology

private theorem integrate_pair {I : ℝ → Plane} {a b M F : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hM : 0 ≤ M) (hF : 0 ≤ F) (hAC : AbsolutelyContinuousOnInterval I 0 1)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt I (deriv I t) t ∧ ‖deriv I t‖ ≤ M*‖I t‖+F) :
    ‖I b‖ ≤ (‖I a‖+F)*Real.exp M := by
  let S := b-a
  have hS : 0 ≤ S := sub_nonneg.mpr hab
  have hS1 : S ≤ 1 := by dsimp only [S]; linarith
  let y := fun t => I (a+t)
  have ht0 : a+0=a := add_zero _
  have htS : a+S=b := by dsimp only [S]; ring
  have hY : AbsolutelyContinuousOnInterval y 0 S := Flow.RestartedIntervalFlow.absolutelyContinuous_precomp_add (by
    rw [ht0,htS]
    exact hAC.mono (by rw [uIcc_of_le hab,uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb))
  have hN := LogDistanceAC.absolutelyContinuous_norm hY
  have hNd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      HasDerivAt (fun u => ‖y u‖) (deriv (fun u => ‖y u‖) t) t := by
    filter_upwards [hN.ae_differentiableAt.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem measurableSet_Ioo] with t ht htS'
    exact (ht (by simpa only [uIcc_of_le hS] using Ioo_subset_Icc_self htS')).hasDerivAt
  have hrate : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo 0 S)),
      deriv (fun u => ‖y u‖) t ≤ F+M*‖y t‖ := by
    filter_upwards [hNd,ae_restrict_mem measurableSet_Ioo] with t ht htS'
    have hat : a+t ∈ Ioo a b := ⟨lt_add_of_pos_right _ htS'.1,(add_lt_add_right htS'.2 a).trans_eq htS⟩
    have hi := hd (a+t) hat
    have hAdd : HasDerivAt (fun u : ℝ => a+u) 1 t := (hasDerivAt_id t).const_add a
    have hjet : HasDerivAt y (deriv I (a+t)) t := by
      simpa only [y,Function.comp_def,one_smul] using hi.1.scomp t hAdd
    exact (LogDistanceAC.norm_derivative_le hjet ht).trans (hi.2.trans_eq (add_comm _ _))
  have hi (c : ℝ) : Integrable (fun _ : ℝ => c) ((volume : Measure ℝ).restrict (Icc 0 S)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mp intervalIntegrable_const
  have hbound := SublinearMomentGronwall.linear_bound hS hN hNd (hi F) (hi M)
    (Eventually.of_forall fun _ => hF) (Eventually.of_forall fun _ => hM) hrate S ⟨hS,le_rfl⟩
  simp only [y,htS,ht0,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hbound
  exact hbound.trans (mul_le_mul (add_le_add_right (mul_le_of_le_one_left hF hS1) _)
    (Real.exp_le_exp.mpr (mul_le_of_le_one_left hM hS1)) (Real.exp_pos _).le (by positivity))

theorem eventually_all_cutoffs {q : ℝ} (hq : 3 ≤ q) {C : Constants} (hpos : C.positive)
    (hδ : C.δarc ≤ 1/128) (hcone : 4 ≤ C.c₀*C.Kout)
    (hχ : 512*(2*C.C₀*C.Kout+12+2*C.C₀) ≤ C.Cχ) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} {hq₀ : 1 < q} {h : Pair q L N hq₀} {H : ℝ}
      {B : BootstrapRegimeComparison.Constants} {r : Reference},
      Regime C B r h H → ∀ n ≤ N, ∀ t ∈ Icc (0 : ℝ) H,
        inStage q L N n H C.hStar C.Rout (tags h) 1 .pair t →
        ‖offset q L n (tags h 1) t‖ ≤ C.Cχ*(Scales.h L)^(2*beta q-1)*(R L n)^(4*alpha q) := by
  have hK : 0 < C.Kout := hpos.2.2.2.2.2.2.1
  have hC : 0 < C.C₀ := hpos.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [BootstrapPairImpulse.eventually_paid hq hK hC hχ,Scales.eventually_scale_admissible hq] with L hPay hAdm
  intro N hq₀ h H B r hreg n hn t ht hstage
  obtain ⟨_,te,hte,hout⟩ := hstage
  obtain ⟨ht0,hentry⟩ := BootstrapPairImpulseGeometry.entry_offset hreg hn hout
  have hr := hreg
  obtain ⟨_,_,_,_,hg,_⟩ := hr
  let F := BootstrapPairImpulse.forcing q L C.Kout C.C₀ n
  let M := 64*(Scales.h L)^beta q
  have hM : 0 ≤ M := by dsimp only [M]; positivity [h_pos L]
  have hF : 0 ≤ F := by dsimp only [F,BootstrapPairImpulse.forcing]; positivity [h_pos L,R_pos L n,d_pos q L n,Gamma_pos q L n]
  have hactual := physical_impulse h hq hn
  have hj := integrate_pair ht0.1 hte (ht.2.trans hg.1.2) hM hF hactual.1
    (fun u hu => on_pair hn hreg hδ hcone hAdm.1 hAdm.2 hout ⟨hu.1,hu.2.trans_le ht.2⟩)
  let A := 2*Gamma q L n*d q L n
  have hA : 0 < A := by dsimp only [A]; positivity [Gamma_pos q L n,d_pos q L n]
  rw [hactual.2 t ⟨ht.1,ht.2.trans hg.1.2⟩]
  rw [hactual.2 te ⟨ht0.1,ht0.2.trans hg.1.2⟩] at hentry
  have hb : ‖impulse h n t‖/A ≤ ((‖impulse h n te‖/A)+F/A)*Real.exp M := by
    apply (div_le_div_of_nonneg_right hj hA.le).trans_eq
    ring
  apply (hb.trans (mul_le_mul_of_nonneg_right (add_le_add_left hentry _) (Real.exp_pos _).le)).trans
  simpa only [F,A,M,BootstrapPairImpulse.pairSize,mul_assoc] using hPay n

end EulerLean.Patch.BootstrapPairImpulseConfinement
