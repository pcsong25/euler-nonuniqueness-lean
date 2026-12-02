import EulerLean.Euler.PrescribedPatchStreamMomentum
import EulerLean.Euler.UniformCanonicalTopConvergence
import EulerLean.Euler.WeightedLpInterpolation

/-!
# Actual strong L2 relative-vorticity flux and its bounded K-div image

Source PDF p.86, a time-regularity prerequisite for testing the relative
velocity equation with its actual L2 difference. Genuine scalar density
L1/L3 paths come from the two given active-patch flows and SAME L1/top
initial data. Actual interpolation gives strong L2 density paths; the
canonical estimate gives strong L-infinity SELF-velocity paths. A smooth
compact spacetime exterior has a true strong L-infinity path by its
primary global Lipschitz bound and a finite RAW essential supremum bound.

Primary Holder bilinearity supplies actual L2 product classes BEFORE
forming the literal normalized relative vorticity flux
  F=(omega1-omega2)*(u_self,1+V)+omega2*(u_self,1-u_self,2).
Thus its actual L2 classes are continuous without any density-L-infinity
time continuity or individual global velocity-L2 assumption.

The actual class -(2*pi)*correction(F) is then continuous, genuinely
Bochner-integrable on every clamped finite time interval, and has norm
at most 16*pi*||F||2. This is an actual operator-defined right side;
identifying it with the relative velocity time derivative still requires
the genuine transport/curl primitive argument. No assigned derivative,
projected PDE, energy identity or uniqueness conclusion is asserted.
-/

noncomputable section
namespace EulerLean.Euler.PrescribedPatchFlux
open Set Filter MeasureTheory PrescribedPatchWeakTransport
open scoped ENNReal Topology

theorem compact_field_top_path {V : ℝ × Plane → Plane}
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    StrongLpPath (Function.curry V) ⊤ le_top volume := by
  obtain ⟨M,hM⟩ := hcV.exists_bound_of_continuous hV.continuous
  have hm (t : ℝ) : MemLp (fun x => V (t,x)) ⊤ volume :=
    memLp_top_of_bound (hV.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      M (Eventually.of_forall fun x => hM (t,x))
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcV hV (by simp)
  have hB (s t : Icc (0 : ℝ) 1) :
      ‖(hm s).toLp (fun x => V (s,x))-(hm t).toLp (fun x => V (t,x))‖ ≤
        (L : ℝ) * dist s t := by
    rw [←MemLp.toLp_sub,Lp.norm_toLp]
    have hb : ∀ᵐ x ∂(volume : Measure Plane), ‖V (s,x)-V (t,x)‖ ≤ (L : ℝ)*dist s t := by
      filter_upwards [] with x
      have hh := hL.dist_le_mul (s,x) (t,x)
      rw [←dist_eq_norm]
      simpa only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg),Subtype.dist_eq] using hh
    simpa only [Pi.sub_def,eLpNorm_exponent_top,ENNReal.toReal_ofReal (by positivity : 0≤(L : ℝ)*dist s t)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)
  refine ⟨fun t _ => hm t,continuous_iff_continuousAt.mpr ?_⟩
  intro t
  change Tendsto (fun s : Icc (0 : ℝ) 1 => (hm s).toLp (fun x => V (s,x))) (𝓝 t)
    (𝓝 ((hm t).toLp (fun x => V (t,x))))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hd : Continuous (fun s : Icc (0 : ℝ) 1 => dist s t) := continuous_id.dist continuous_const
  have hh := (hd.tendsto t).const_mul (L : ℝ)
  simp only [dist_self,mul_zero] at hh
  exact squeeze_zero (fun _ => norm_nonneg _) (fun s => hB s t) hh

theorem add_path {f g : ℝ → Plane → Plane} {p : ℝ≥0∞} {hp : 1≤p}
    (hf : StrongLpPath f p hp volume) (hg : StrongLpPath g p hp volume) :
    StrongLpPath (fun t x => f t x+g t x) p hp volume := by
  have : Fact (1≤p) := ⟨hp⟩
  refine ⟨fun t ht => (hf.memLp t ht).add (hg.memLp t ht),?_⟩
  simpa only [←MemLp.toLp_add,Pi.add_def] using hf.continuous.add hg.continuous

theorem sub_path {f g : ℝ → Plane → Plane} {p : ℝ≥0∞} {hp : 1≤p}
    (hf : StrongLpPath f p hp volume) (hg : StrongLpPath g p hp volume) :
    StrongLpPath (fun t x => f t x-g t x) p hp volume := by
  have : Fact (1≤p) := ⟨hp⟩
  refine ⟨fun t ht => (hf.memLp t ht).sub (hg.memLp t ht),?_⟩
  simpa only [←MemLp.toLp_sub,Pi.sub_def] using hf.continuous.sub hg.continuous

theorem smul_path {ρ : ℝ → Plane → ℝ} {v : ℝ → Plane → Plane}
    (hρ : StrongLpPath ρ 2 (by norm_num) volume) (hv : StrongLpPath v ⊤ le_top volume) :
    StrongLpPath (fun t x => ρ t x • v t x) 2 (by norm_num) volume := by
  let B : Lp ℝ 2 (volume : Measure Plane) →L[ℝ]
      Lp Plane ⊤ (volume : Measure Plane) →L[ℝ] Lp Plane 2 (volume : Measure Plane) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume 2 ⊤ 2
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : MemLp (fun x => ρ t x • v t x) 2 volume :=
    (hv.memLp t ht).smul (hρ.memLp t ht)
  have he (t : Icc (0 : ℝ) 1) : (hm t t.2).toLp (fun x => ρ t x • v t x) =
      B ((hρ.memLp t t.2).toLp (ρ t)) ((hv.memLp t t.2).toLp (v t)) := by
    apply Lp.ext
    filter_upwards [(hm t t.2).coeFn_toLp,
      (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r:=2)
        ((hρ.memLp t t.2).toLp (ρ t)) ((hv.memLp t t.2).toLp (v t)),
      (hρ.memLp t t.2).coeFn_toLp,(hv.memLp t t.2).coeFn_toLp] with x hx hB hρx hvx
    rw [hx]
    calc
      _ = (((hρ.memLp t t.2).toLp (ρ t)) x) • (((hv.memLp t t.2).toLp (v t)) x) := by
        rw [hρx,hvx]
      _ = _ := hB.symm
  refine ⟨hm,?_⟩
  exact ((B.continuous.comp hρ.continuous).clm_apply hv.continuous).congr (fun t => (he t).symm)

theorem regularity_of_flows {ω₁ ω₂ : ℝ → Plane → ℝ} {ν : Plane → ℝ}
    {V : ℝ × Plane → Plane} {X₁ Y₁ X₂ Y₂ : ℝ → Plane → Plane}
    (hflow₁ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₁ V) X₁ Y₁)
    (hflow₂ : Flow.IsInvertibleRegularLagrangianFlow (drift ω₂ V) X₂ Y₂)
    (htransport₁ : Flow.ExactTransport ω₁ ν X₁) (htransport₂ : Flow.ExactTransport ω₂ ν X₂)
    (h1 : MemLp ν 1 volume) (hTop : MemLp ν ⊤ volume)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hcV : HasCompactSupport V) :
    StrongLpPath (fun t => RelativeCorrectedCurl.transportFlux (ω₁ t) (ω₂ t) (fun x => V (t,x)))
      2 (by norm_num) volume := by
  obtain ⟨h₁1,h₁3,_⟩ := PrescribedPatchL2Path.regularity_of_flow hflow₁ htransport₁ h1 hTop hV hcV
  obtain ⟨h₂1,h₂3,_⟩ := PrescribedPatchL2Path.regularity_of_flow hflow₂ htransport₂ h1 hTop hV hcV
  have h₁q : StrongLpPath ω₁ (ENNReal.ofReal (3 : ℝ)) (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₁3
  have h₂q : StrongLpPath ω₂ (ENNReal.ofReal (3 : ℝ)) (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₂3
  have h₁2 : StrongLpPath ω₁ 2 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₁1.interpolate_one (by norm_num : (1 : ℝ)<2)
      (by norm_num : (2 : ℝ)≤3) h₁q
  have h₂2 : StrongLpPath ω₂ 2 (by norm_num) volume := by
    simpa only [ENNReal.ofReal_ofNat] using h₂1.interpolate_one (by norm_num : (1 : ℝ)<2)
      (by norm_num : (2 : ℝ)≤3) h₂q
  have hc₁ := isCanonicalVelocity_of_memLp_one_top h₁1.memLp
    (fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow₁ htransport₁ hTop t ht).1)
  have hc₂ := isCanonicalVelocity_of_memLp_one_top h₂1.memLp
    (fun t ht => (Invariants.memLp_and_eLpNorm_at_every_time hflow₂ htransport₂ hTop t ht).1)
  have hu₁ := UniformCanonicalTopConvergence.strong_top (by norm_num : (2 : ℝ)<3) h₁1 h₁q hc₁
  have hu₂ := UniformCanonicalTopConvergence.strong_top (by norm_num : (2 : ℝ)<3) h₂1 h₂q hc₂
  exact add_path
    (smul_path (NeutralCanonicalL2Stability.sub_path h₁2 h₂2) (add_path hu₁ (compact_field_top_path hV hcV)))
    (smul_path h₂2 (sub_path hu₁ hu₂))

/-- This is an actual L2 operator application, with no time-derivative assertion. -/
def rhsClass {F : ℝ → Plane → Plane} (hF : StrongLpPath F 2 (by norm_num) volume)
    (t : Icc (0 : ℝ) 1) : CanonicalDivL2.VectorL2 :=
  -(2 * Real.pi) • CanonicalDivL2.correction ((hF.memLp t t.2).toLp (F t))

theorem continuous_rhsClass {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) : Continuous (rhsClass hF) := by
  change Continuous (fun t : Icc (0 : ℝ) 1 => -(2 * Real.pi) •
    CanonicalDivL2.correction ((hF.memLp t t.2).toLp (F t)))
  exact (continuous_const : Continuous (fun _ : Icc (0 : ℝ) 1 => (-(2 * Real.pi) : ℝ))).smul
    (CanonicalDivL2.correction.continuous.comp hF.continuous)

theorem norm_rhsClass_le {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) (t : Icc (0 : ℝ) 1) :
    ‖rhsClass hF t‖ ≤ 16 * Real.pi * (eLpNorm (F t) 2 volume).toReal := by
  calc
    _ = (2 * Real.pi) * ‖CanonicalDivL2.correction ((hF.memLp t t.2).toLp (F t))‖ := by
      simp only [rhsClass,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity : 0<2*Real.pi)]
    _ ≤ (2 * Real.pi) * (8 * ‖(hF.memLp t t.2).toLp (F t)‖) :=
      mul_le_mul_of_nonneg_left (CanonicalDivL2.norm_correction_apply_le _) (by positivity)
    _ = _ := by rw [Lp.norm_toLp]; ring

theorem intervalIntegrable_rhsClass {F : ℝ → Plane → Plane}
    (hF : StrongLpPath F 2 (by norm_num) volume) (s t : ℝ) :
    IntervalIntegrable (fun a => rhsClass hF (projIcc 0 1 zero_le_one a)) volume s t :=
  ((continuous_rhsClass hF).comp (continuous_projIcc (h:=zero_le_one))).intervalIntegrable s t

end EulerLean.Euler.PrescribedPatchFlux
