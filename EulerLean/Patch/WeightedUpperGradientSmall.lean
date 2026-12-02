import EulerLean.Patch.PreparedWeightedUpperGradient
import EulerLean.Scales.SourceComparisonShortClock

/-! Uniform payment of the material upper-gradient terms of (5.22).
The four-way outgoing discrepancy has a fixed coefficient. Every other
term tends to zero with L before any cutoff or receiver index is fixed. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.WeightedUpperGradientSmall
open Set Filter MeasureTheory Scales CurrentWeightedDifferenceIntegral
open PreparedWeightedUpperGradient WeightedUpperGradientEnvelope
open scoped Topology

private theorem envelopes {q L : ℝ} (hq : 3 ≤ q) (hL : Real.log 8 ≤ L) (k : ℕ) (ζ : ℝ) :
    cost q L (ζ+(eta q L (k+1))^2) k ≤ ζ+(etaStar q L)^2+(h L)^alpha q+10*h L ∧
    tau q L k*h L^beta q+(D q L k)⁻¹ ≤ 3*h L := by
  have hL0 := L_pos_of_log_eight_le hL
  have hh := h_pos L
  have hh1 : h L ≤ 1 := (exp_neg_L_le_one_eighth hL).trans (by norm_num)
  have hη := pow_le_pow_left₀ (eta_pos q L (k+1)).le (SourceEtaSmall.eta_le_etaStar hq hL0.le (k+1)) 2
  have hρ (j : ℕ) : radialRatio L j ≤ h L := by
    rw [radialRatio_eq_exp,h]
    exact Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hL0.le (Nat.cast_nonneg j)])
  have hr : timeRatio q L k ≤ h L^alpha q := by
    rw [timeRatio_eq_radialRatio_rpow]
    exact Real.rpow_le_rpow (radialRatio_pos L _).le (hρ k) (alpha_pos hq).le
  have hA : tau q L k*h L^beta q ≤ h L := by
    rw [tau_eq_rpow_delta]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) (Real.rpow_le_one
      (d_pos q L _).le (d_le_one hq hL0.le k) (delta_pos hq).le)).trans (Real.rpow_le_self_of_le_one hh.le hh1 (one_lt_beta hq).le)
  have hp : positionRatio q L k ≤ h L := by
    rw [positionRatio_eq_rpow hq]
    exact mul_le_of_le_one_right hh.le (ExteriorHierarchySums.radius_power_le_one hL0.le (by linarith only [alpha_pos hq]) _)
  have hp2 : (positionRatio q L k)^2 ≤ h L := by
    rw [pow_two]
    exact (mul_le_of_le_one_right (positionRatio_pos q L _).le (hp.trans hh1)).trans hp
  have hG : radialRatio L (k+1)^(2*nu q) ≤ h L :=
    (Real.rpow_le_self_of_le_one (radialRatio_pos L _).le (radialRatio_lt_one hL0 _).le
      (by linarith only [two_lt_nu hq])).trans (hρ _)
  have hρ' : radialRatio L (k+1) ≤ radialRatio L k := by
    rw [radialRatio_eq_exp,radialRatio_eq_exp]; apply Real.exp_le_exp.mpr
    push_cast; nlinarith only [hL0]
  have hH : radialRatio L k^(nu q-3)*radialRatio L (k+1)^(2*nu q) ≤ 1 := by
    have hPow := Real.rpow_le_rpow (radialRatio_pos L _).le hρ' (show 0 ≤ 2*nu q by linarith only [nu_pos hq])
    apply (mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg (radialRatio_pos L k).le (nu q-3))).trans
    rw [←Real.rpow_add (radialRatio_pos L k)]
    exact ExteriorHierarchySums.radial_ratio_power_le_one hL0.le (by linarith only [two_lt_nu hq]) _
  have hMix := (mul_le_of_le_one_right (sq_nonneg (positionRatio q L k)) hH).trans hp2
  have hD : (D q L k)⁻¹ ≤ 2*h L := by
    rw [D_eq_one_sub_radialRatio_div,inv_div]
    apply (div_le_div_of_nonneg_left (positionRatio_pos q L _).le (by norm_num : (0:ℝ) < 1/2)
      (by linarith only [radialRatio_le_one_eighth hL k] : 1/2 ≤ 1-radialRatio L k)).trans
    linarith only [hp]
  refine ⟨?_,by linarith only [hA,hD]⟩
  dsimp only [cost]
  rw [div_eq_mul_inv]
  linarith only [hη,hr,hA,hp2,hG,hMix,hD]

/-- A single L threshold absorbs the polynomial gradient error at every
index and every cutoff. Its only surviving term is proportional to the
actual entry discrepancy. -/
theorem eventually_small {q A B tol : ℝ} (hq : 3 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (ζ s₀ : ℝ), 0 ≤ ζ → s₀ ∈ Icc (0:ℝ) 1 →
    A*(1+s₀)^6*cost q L (ζ+(eta q L (k+1))^2) k+B*(1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹)
      ≤ 64*A*ζ+tol := by
  have hh : Tendsto h atTop (𝓝 (0:ℝ)) := Real.tendsto_exp_neg_atTop_nhds_zero
  have hr : Tendsto (fun L => h L^alpha q) atTop (𝓝 (0:ℝ)) := by
    have hh' := ((Real.continuous_rpow_const (alpha_pos hq).le).tendsto (0:ℝ)).comp hh
    simpa only [Function.comp_def,Real.zero_rpow (alpha_pos hq).ne'] using hh'
  have hη := (SourceEtaSmall.etaStar_tendsto hq).pow 2
  have hMaj : Tendsto (fun L => 64*A*((etaStar q L)^2+h L^alpha q+10*h L)+6*B*h L) atTop (𝓝 (0:ℝ)) := by
    simpa only [ne_eq,zero_pow (by decide : 2≠0),zero_add,mul_zero,add_zero] using
      ((((hη.add hr).add (hh.const_mul (10:ℝ))).const_mul (64*A)).add (hh.const_mul (6*B)))
  filter_upwards [eventually_ge_atTop (Real.log 8),hMaj.eventually (gt_mem_nhds htol)] with L hL hPt
  intro k ζ s₀ hζ hs₀
  obtain ⟨hCost,hLine⟩ := envelopes hq hL k ζ
  have hh0 := h_pos L
  have hR := Real.rpow_nonneg hh0.le (alpha q)
  have ha6 : (1+s₀)^6 ≤ (64:ℝ) := by
    calc
      _ ≤ (2:ℝ)^6 := pow_le_pow_left₀ (by linarith only [hs₀.1]) (by linarith only [hs₀.2]) 6
      _ = _ := by norm_num
  have ht1 := mul_le_mul_of_nonneg_left hCost (mul_nonneg hA (by positivity : 0 ≤ (1+s₀)^6))
  have ht2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha6 hA)
    (show 0 ≤ ζ+(etaStar q L)^2+h L^alpha q+10*h L by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hLine (mul_nonneg hB (by linarith only [hs₀.1] : 0 ≤ 1+s₀))
  have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 1+s₀ ≤ 2 by linarith only [hs₀.2]) hB)
    (show 0 ≤ 3*h L by positivity)
  exact (add_le_add (ht1.trans ht2) (hm1.trans hm2)).trans (by linarith only [hPt])

/-- Pay the age from the actual finite elapsed schedule (3.5) on the
same scale that pays the upper-gradient error. -/
theorem eventually_on_schedule {q A B Csched tol : ℝ} (hq : 3 ≤ q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ k N : ℕ, ∀ te ≥ 0,
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      ∀ ζ ≥ 0, let s₀ := te/tau q L k
        A*(1+s₀)^6*cost q L (ζ+(eta q L (k+1))^2) k+B*(1+s₀)*(tau q L k*h L^beta q+(D q L k)⁻¹)
          ≤ 64*A*ζ+tol := by
  filter_upwards [eventually_small hq hA hB htol,SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one]
    with L hSmall hTime
  intro k N te hte hSchedule ζ hζ
  exact hSmall k ζ _ hζ ⟨div_nonneg hte (tau_pos q L _).le,(hTime.2.2 k (k+1) N (Nat.lt_succ_self k) te hte hSchedule).le⟩

open Vortex UpperGradientMaterialMeans MatchedOutgoingNeutralEnvelopes

/-- All prefixes use the signed physical gradient at the original two
means and the same fixed donor rotation. -/
def Prefixes (q L te Umax lam budget : ℝ) (N k : ℕ)
    (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ : ℝ) : Prop :=
  ∀ U ∈ Icc (0:ℝ) Umax, ∀ b : ℝ → ℝ, IntegrableOn b (Icc 0 U) →
    (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 U)), lam/2 ≤ b s) →
    WeightedPhysicalGradientTails.Weighted b (MaterialUpperGradientIntegral.fixedError q L te N k μ μQ u θ) U budget

/-- One threshold works for both sets of physical constants. The top
section keeps its positive horizon. Later sections use the finite elapsed
schedule and retain only a fixed multiple of the measured entry error. -/
theorem on_sections {q ap Cp Cg K C₀ Cpair Clit Cgeometry Wg Wm lam Csched tol : ℝ}
    (hq : 3 ≤ q) (hap : 0 < ap) (hC₀ : 0 ≤ C₀) (hWg : 0 ≤ Wg) (hWm : 0 ≤ Wm) (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    let C := gradientCoefficient K Cpair Clit Cgeometry (impulseCoefficient Cgeometry K) (costCoefficient Cgeometry K) C₀
    ∀ᶠ L : ℝ in atTop, ∀ (k N : ℕ) (μ μQ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState) (θ : ℝ),
      (InitialIntegral q L ap Cp Cg K C₀ Wg Wm lam k μ μQ u θ →
        ∃ Tg > 0, Tg ≤ 1 ∧ Prefixes q L 0 (Tg/tau q L k) lam tol (k+1) k μ μQ u θ) ∧
      ∀ te S ζ : ℝ, 0 ≤ te → 0 ≤ ζ → te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
        StageIntegral q L (ζ+(eta q L (k+1))^2) K Cpair Clit Cgeometry C₀ ap te S Wg Wm lam N k μ μQ u θ →
        Prefixes q L te (timeRatio q L k*S) lam (64*(Wg*|C|)*ζ+tol) N k μ μQ u θ := by
  dsimp only
  let A₀ := Wg*|gradientCoefficient K Cp Cg 4 (impulseCoefficient 4 K) (costCoefficient 4 K) C₀|
  let A := Wg*|gradientCoefficient K Cpair Clit Cgeometry (impulseCoefficient Cgeometry K) (costCoefficient Cgeometry K) C₀|
  let B := Wm*(2*(2*(256/(ap/2)^2+8/(ap/2))+272))*(C₀+4)
  have hA₀ : 0 ≤ A₀ := mul_nonneg hWg (abs_nonneg _)
  have hA : 0 ≤ A := mul_nonneg hWg (abs_nonneg _)
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  filter_upwards [eventually_small (B:=B) hq hA₀ hB htol,eventually_on_schedule (B:=B) hq hA hB hCs htol]
    with L hInitial hLater
  intro k N μ μQ u θ
  constructor
  · rintro ⟨T,hT,hT1,hIntegral⟩
    refine ⟨T,hT,hT1,?_⟩
    intro U hU b hb hRate
    obtain ⟨hc,hi,hwi,hbd⟩ := hIntegral U hU b hb hRate
    refine ⟨hc,hi,hwi,hbd.trans ?_⟩
    simpa only [add_zero,zero_add,one_pow,mul_one,mul_zero,A₀,B] using
      hInitial k 0 0 le_rfl ⟨le_rfl,zero_le_one⟩
  · intro te S ζ hte hζ hSchedule hIntegral U hU b hb hRate
    obtain ⟨hc,hi,hwi,hbd⟩ := hIntegral U hU b hb hRate
    exact ⟨hc,hi,hwi,hbd.trans (hLater k N te hte hSchedule ζ hζ)⟩

open Euler ConfigurationField CorrectedEnergyStatic SourceNormalizationJetsC1
open HierarchyQuietSelectedTriggeredInitializationC1 MatchedTriggeredOutgoingImpulse MatchedOutgoingPhysicalGradient
open ActivatedDeepGradientTails PhysicalNeutralGradientTails
open QuietHierarchyEulerParameterFamily (Parameters)
open scoped ENNReal

/-- On the original prepared family a single scale before all cutoffs
makes the actual weighted gradient error smaller than the prescribed
tolerance. The discrepancy threshold is fixed before L. Later sections
use their true measured angle, donor coverage and elapsed schedule. -/
theorem exists_family {Csched lam : ℝ} (hCs : 0 ≤ Csched) (hlam : 0 < lam) {q Cfr hQuietCap c rn ap δ:ℝ} (hq:3≤q)
    (hCfr:max 1 HierarchySourceDefectBoundC1.shapeConstant≤Cfr)
    (hQuietCap0:0≤hQuietCap)
    (hc:0<c) (hcmax:c≤1/4)
    (ε:ℝ) (hε:0<ε) (hδ:0<δ) (hδmax:δ≤1/64)
    (hrn:0<rn) (hap:0<ap) (hapmax:ap≤1/2) (hrnmax:rn≤ap/64)
    (degrees : Finset ℕ) (Lbase Kbase : ℝ) :
    ∃ B : ℝ, ∃ CQ ≥ 1, ∃ Rp > 0, Rp < 3*rn/4 ∧ Rp ≤ ap/64 ∧ ∃ Cp ≥ 1,
    ∃ K₀ ≥ max 16 Kbase, ∀ K ≥ K₀, ∃ Cg ≥ 1, ∃ a < 0, ∃ uOut : ℝ → VortexState, ∃ C₀ > 0,
      TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a C₀ uOut ∧
      ∀ {hStar Cinit : ℝ}, 0 < hStar → hStar < 1/16 → 1 ≤ Cinit →
      ∃ ε > 0, ∃ uRef : ℝ → VortexState, FixedPositiveReferenceArcHelper.IncomingReferenceData hStar ε uRef ∧
      ∃ Ta > 0, Intrinsic.R (uRef Ta).1 (uRef Ta).2 = 8*K^2 ∧
      ∃ Tplus > Ta, ∃ b > 0, b < Ta ∧ Ta+b < Tplus ∧ ∃ qSection : Circle,
        RotationNormalization.rotateState qSection (uOut 0) = uRef Ta ∧
        (∀ s ∈ Ioi (max a ((-ε)-Ta)), uRef (Ta+s) = RotationNormalization.rotateState qSection (uOut s)) ∧
      ∃ δarc > 0, ∃ cstar > 0, ∃ Cgeometry ≥ 4, ∃ CArc ≥ 1, ∃ Ctime > 0, ∃ Cstate > 0,
      ∃ Rtop > 0, ∃ Ctop ≥ 1, ∃ Gtop ≥ 1, ∃ Rpair > 0, Rpair < 3*rn/4 ∧ Rpair ≤ ap/64 ∧ ∃ Cpair ≥ 1, ∃ Cgrowth ≥ 1, ∃ Cliteral ≥ 1,
      ∀ tol > 0, ∀ target > 0, ∃ threshold > 0, ∀ Lrequest : ℝ, ∃ L ≥ max Lbase Lrequest, Scales.ScaleMarginsAt q L ∧
        (Real.log 8 ≤ L ∧ Real.log 2 ≤ 3*Scales.alpha q*L ∧ 136*Scales.h L^Scales.beta q < δ ∧
          (∀ n : ℕ, 3*(Scales.d q L n*rn) ≤ δ*Scales.R L n) ∧
          ∀ err ≤ Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth,
            Cgrowth*(err+320*Scales.h L^Scales.beta q) ≤ 1/8) ∧
        ∀ N : ℕ,
          ∃ eQ : ∀ p : Parameters q L B N, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (QuietHierarchyEulerParameterFamily.initial q L B p),
          ∃ p : Parameters q L B N, QuietData q L B δ rn CQ N (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ p ∧
          (∀ n ≤ N, ∀ t ∈ Icc (0:ℝ) 1, QuietEstimate q L t N n
            (QuietHierarchyInitialCarrier.tag (hq:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ p)) ∧
          ∃ e : ∀ ψ : ℝ, LagrangianEulerEvolution q (lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq)
            (TriggeredHierarchyInitialData.initial q L B p (uOut 0) ψ),
          TriggeredHierarchyTopInitializationUniformC1.TopInitializationData q L B rn ap Rtop Ctop Gtop K N p uOut
            (hq₁ := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) e ∧
          LowerMatchingData q L B N p uOut (hq0:=lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) eQ e ∧
          ∀ ψ : ℝ,
            let Ω := (e ψ).vorticity
            let μ := TriggeredHierarchyFiniteTagDataC1.tag
              (hq := lt_of_lt_of_le (by norm_num : (1:ℝ)<3) hq) p (uOut 0) e ψ
            ChosenScaleDeepPrefix.Prefix q L K δ N μ Ω ∧
            (∀ k : ℕ, N=k+1 → CoveredUpperGradientMaterialMeans.InitialExpansion q L δ rn ap Rp Cp Cg K C₀ k Ω μ
              (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ ∧
                (∃ Tg > 0, Tg ≤ 1 ∧ Prefixes q L 0 (Tg/tau q L k) lam tol N k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut ψ) ∧ ∀ T > 0, T ≤ 1 →
                OutgoingMeasuredDiscrepancy.entry T q L 0 N Ω μ uOut (Circle.exp ψ)=0) ∧
            MatchedStagesWith q L Tplus Ta b δarc cstar Cgeometry CArc Ctime Cstate Cinit K hStar δ
              ap threshold (min target (Scales.OutgoingPairGrowthGuardSmall.allowance Cgrowth)) uRef qSection N Ω μ
              fun k T ta sout S E rot =>
                PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cgrowth K N k Ω μ uOut ta sout S E rot ∧
                ∀ θ : ℝ, rot=Circle.exp θ →
                  let τ := tau q L (k+1)
                  let te := time ta τ sout
                  let ζ := OutgoingMeasuredDiscrepancy.entry T q L te (k+1) Ω μ uOut (Circle.exp θ)
                  let E' := ζ+(eta q L (k+1))^2
                  0 ≤ ζ ∧ E' ≤ target ∧ PhysicalStageEstimate T q L δ Tplus Cgeometry rn ap Rpair Cpair Cliteral K
                    N k Ω μ uOut ta sout S E' (Circle.exp θ) ∧
                  (ActivatedCoverage q L δ Cgeometry K te (te+τ*S) N k Ω μ →
                    (∀ v ∈ Icc (0:ℝ) S, Expansion q L E' K Cpair Cliteral Cgeometry (impulseCoefficient Cgeometry K)
                      (costCoefficient Cgeometry K) C₀ te N k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut θ v) ∧
                    (te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
                     Prefixes q L te (timeRatio q L k*S) lam tol N k μ (QuietHierarchyInitialCarrier.tag eQ p) uOut θ)) := by
  obtain ⟨Wg,hWg,Wm,hWm,B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,hOuter⟩ :=
    PreparedWeightedUpperGradient.exists_family hlam hq hCfr hQuietCap0 hc hcmax ε hε hδ hδmax hrn hap hapmax hrnmax degrees Lbase Kbase
  refine ⟨B,CQ,hCQ,Rp,hRp,hRrn,hRap,Cp,hCp,K₀,hK₀,?_⟩
  intro K hK
  obtain ⟨Cg,hCg,a₀,ha,u,C₀,hC₀,hSource,hSections⟩ := hOuter K hK
  refine ⟨Cg,hCg,a₀,ha,u,C₀,hC₀,hSource,?_⟩
  intro hStar Cinit hStar0 hStar16 hCi
  obtain ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,Clit,hLit,hTarget⟩ :=
    hSections hStar0 hStar16 hCi
  refine ⟨εarc,hεarc,uRef,hRef,Ta,hTa,hTr,Tplus,hTp,b,hb,hbTa,hTb,qSection,hRot,hOrbit,
    δarc,hδarc,cstar,hcstar,Cgeometry,hCgeom,CArc,hCArc,Ctime,hCtime,Cstate,hCstate,
    Rtop,hRtop,Ctop,hCtop,Gtop,hGtop,Rpair,hRpair,hPairRn,hPairAp,Cpair,hCpair,Cgrow,hGrow,Clit,hLit,?_⟩
  intro tol htol target htarget
  let C := gradientCoefficient K Cpair Clit Cgeometry (impulseCoefficient Cgeometry K) (costCoefficient Cgeometry K) C₀
  let price := 64*(Wg*|C|)
  have hPrice : 0 ≤ price := by dsimp only [price]; positivity
  let budget := min target (tol/(2*(price+1)))
  have hBudget : 0 < budget := lt_min htarget (div_pos htol (by positivity))
  obtain ⟨threshold,hTh,hChoose⟩ := hTarget budget hBudget
  obtain ⟨Lmin,hAfter⟩ := eventually_atTop.mp (on_sections (Cp:=Cp) (Cg:=Cg) (K:=K) (Cpair:=Cpair)
    (Clit:=Clit) (Cgeometry:=Cgeometry) (lam:=lam) hq hap hC₀.le hWg.le hWm.le hCs (half_pos htol))
  refine ⟨threshold,hTh,?_⟩
  intro request
  obtain ⟨L,hL,hMargins,hNum,hFamily⟩ := hChoose (max request Lmin)
  have hSmall := hAfter L ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  refine ⟨L,(max_le_max_left Lbase (le_max_left _ _)).trans hL,hMargins,hNum,?_⟩
  intro N
  obtain ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,hHistory⟩ := hFamily N
  refine ⟨eQ,p,hQ,hQuiet,e,hPrimitive,hMatch,?_⟩
  intro ψ
  obtain ⟨hPrefix,hInitial,hMeasured⟩ := hHistory ψ
  refine ⟨hPrefix,?_,?_⟩
  · intro k hk
    subst N
    obtain ⟨hInit,hIntegral,hZero⟩ := hInitial k rfl
    obtain ⟨T,hT,hT1,hSmallT⟩ := (hSmall k (k+1) _ _ u ψ).1 hIntegral
    refine ⟨hInit,⟨T,hT,hT1,?_⟩,hZero⟩
    intro U hU bRate hb hRate
    obtain ⟨hc,hi,hwi,hpay⟩ := hSmallT U hU bRate hb hRate
    exact ⟨hc,hi,hwi,hpay.trans (half_le_self htol.le)⟩
  · intro k hk T ta hT hT1 hta
    dsimp only
    intro hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport A U V φ ξ hBox0 hξ hConfig hClose
    obtain ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,hTarget0,hInherit,hOut⟩ :=
      hMeasured k hk T ta hT hT1 hta hArcEnd hMacro radius hRadius hSep hCore hChart hEnergy hM24 hSupport
        A U V φ ξ hBox0 hξ hConfig hClose
    refine ⟨hCon,hArc,sout,hBand,hCross,hTrans,hUnique,hTime,hState,
      hTarget0.trans (min_le_min_right _ (min_le_left _ _)),hInherit,?_⟩
    intro S hS hEnd
    obtain ⟨hOld,hLiteral⟩ := hOut S hS hEnd
    refine ⟨hOld,?_⟩
    intro θ hθ
    obtain ⟨hζ,hPay,hPhys,hCovered⟩ := hLiteral θ hθ
    refine ⟨hζ,hPay.trans (min_le_left _ _),hPhys,?_⟩
    intro hCover
    obtain ⟨hExpansion,hIntegral⟩ := hCovered hCover
    refine ⟨hExpansion,?_⟩
    intro hSchedule Uend hU bRate hb hRate
    have he0 : 0 ≤ time ta (tau q L (k+1)) sout :=
      add_nonneg hta (mul_nonneg (tau_pos q L _).le ((sub_pos.mpr hbTa).trans hBand.1).le)
    obtain ⟨hc,hi,hwi,hbd⟩ := (hSmall k N _ _ u θ).2 _ _ _ he0 hζ hSchedule hIntegral Uend hU bRate hb hRate
    refine ⟨hc,hi,hwi,hbd.trans ?_⟩
    let ζ := OutgoingMeasuredDiscrepancy.entry T q L (time ta (tau q L (k+1)) sout) (k+1)
      (e ψ).vorticity (TriggeredHierarchyFiniteTagDataC1.tag p (u 0) e ψ) u (Circle.exp θ)
    have hz : ζ ≤ budget := (le_add_of_nonneg_right (sq_nonneg _)).trans hPay
    have hz' := (le_div_iff₀ (show 0 < 2*(price+1) by positivity)).mp (hz.trans (min_le_right _ _))
    change price*ζ+tol/2 ≤ tol
    change 0 ≤ ζ at hζ
    linarith only [hz',hζ]

end EulerLean.Patch.WeightedUpperGradientSmall
