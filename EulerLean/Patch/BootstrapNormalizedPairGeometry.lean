import EulerLean.Patch.MatchedTriggeredOutgoingImpulse
import EulerLean.Patch.BootstrapOutgoingPairReference

/-!
# Physical outgoing geometry from exactly the consumed orbital facts

The two proofs retain MatchedOutgoingPhysicalGeometry literally except
for the module namespace and the source predicate: only the seven actual
orbital facts, not unused forcing/moment certificates, are required.

Proposition 4.4, pages 35–37. The unit vector is the direction of the fixed
rotated comparison orbit. The actual pair vectors and midpoint separation
use the centroids of the original four Euler components at physical time.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapNormalizedPairGeometry
open Set Vortex ConfigurationField GeneralPairs OutgoingAsymptotics
open TransportMoment SourceNormalizationJetsC1

/-- The isolated positive branch has uniformly bounded transverse separation.
Its signed determinant gives the forward projection at every outgoing time. -/
private theorem reference_bounds {a K : ℝ} {u : ℝ → VortexState}
    (ha : a < 0) (hK : 1024 ≤ K)
    (hsource : BootstrapOutgoingPairReference.NormalizedOrbit K a u)
    (r : Circle) (s : ℝ) (hs : 0 ≤ s) :
    let z := SourceArcCenteredReference.reference r u
    let e := rotation r (outDirection u)
    ‖e‖ = 1 ∧
    ‖d₁ (z s) - d₁ (z 0)‖ ≤ 512 / K^2 ∧ ‖d₂ (z s) - d₂ (z 0)‖ ≤ 512 / K^2 ∧
    7/16 * (K+s) ≤ inner ℝ (GeneralPairs.q (z s)) e ∧
    |inner ℝ (GeneralPairs.q (z s)) (perp e)| ≤ 3 := by
  obtain ⟨_,hu,hA,hV,hU,hC,hR,_⟩ := hsource
  have hj t ht := (hu t ht).2
  have hf t ht := (hu t ht).1
  have h16 : 16 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hx : 0 < K+s := by linarith
  have htime := time_estimates ha h16 hj hf hA hV hU hC hR s hs
  obtain ⟨_,_,_,he,hvlim,hv⟩ := vector_asymptotics ha h16 hj hf hA hV hU hC hR
  have htail₀ : ‖vector u 0 - vectorLimit u‖ ≤ 256/K^2 := by
    simpa only [add_zero] using hv 0 (by simp)
  have htail := hv s hs
  have hmove : ‖vector u s - vector u 0‖ ≤ 512/K^2 := by
    have hsq := pow_le_pow_left₀ hKpos.le (le_add_of_nonneg_right hs : K ≤ K+s) 2
    have hb := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (256:ℝ)) (sq_pos_of_pos hKpos) hsq
    have htri := norm_sub_le_norm_sub_add_norm_sub (vector u s) (vectorLimit u) (vector u 0)
    rw [norm_sub_rev (vectorLimit u) (vector u 0)] at htri
    exact (htri.trans (add_le_add (htail.trans hb) htail₀)).trans_eq (by ring)
  let m := midpoint u s
  let v := vector u s
  let e := outDirection u
  have hm : ‖m‖ ≤ 3*(K+s) := htime.2.2.2.1
  have hv' : ‖perp e-v‖ ≤ 256/(K+s)^2 := by
    rw [norm_sub_rev,←hvlim]
    exact htail
  have herror : ‖m‖ * ‖perp e-v‖ ≤ 768/(K+s) := by
    calc
      _ ≤ (3*(K+s))*(256/(K+s)^2) := mul_le_mul hm hv' (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hb := BranchInvariant.positive_branch_state isOpen_Ioi isPreconnected_Ioi
    (show (0:ℝ) ∈ Ioi a from ha) hj hf hA hV hU hC s (ha.trans_le hs)
  have hfree := hf s (ha.trans_le hs)
  have hp := Outgoing.pair_geometry hfree.1 hfree.2.1 hb.1 hb.2.1 hb.2.2.2.2.1
  have hdot : inner ℝ m v = 1/2 := hp.2.2.1
  have hdet : Outgoing.determinant m v = Real.sqrt (2*Intrinsic.R (u s).1 (u s).2-1)/2 := hp.2.2.2
  have hD := (ReferenceMargins.abs_determinant_le m (perp e-v)).trans herror
  rw [ReferenceMargins.determinant_sub_right,ReferenceMargins.determinant_perp,hdet] at hD
  have hI := (abs_real_inner_le_norm m (perp e-v)).trans herror
  rw [inner_sub_right,hdot] at hI
  have hroot := Real.sqrt_le_sqrt (show Intrinsic.R (u s).1 (u s).2 ≤ 2*Intrinsic.R (u s).1 (u s).2-1 by
    linarith only [hb.2.2.2.1])
  have hsmall : 768/(K+s) ≤ 1 := (div_le_iff₀ hx).mpr (by linarith)
  have hlong : 7/16*(K+s) ≤ inner ℝ (m+m) e := by
    rw [inner_add_left]
    linarith only [(abs_le.mp hD).1,hsmall,htime.1,hroot,hK,hs]
  have htrans : |inner ℝ (m+m) (perp e)| ≤ 3 := by
    rw [inner_add_left,abs_le]
    constructor <;> linarith only [(abs_le.mp hI).1,(abs_le.mp hI).2,hsmall]
  let z := SourceArcCenteredReference.reference r u
  have h₁ t : d₁ (z t) = rotation r (vector u t) := by
    change rotation r _ - rotation r _ = _
    rw [←map_sub]
    exact congrArg (rotation r) (ReferenceMargins.central_d₁ _ _)
  have h₂ t : d₂ (z t) = rotation r (-vector u t) := by
    change rotation r _ - rotation r _ = _
    rw [←map_sub]
    exact congrArg (rotation r) (ReferenceMargins.central_d₂ _ _)
  have hq : GeneralPairs.q (z s) = rotation r (m+m) := by
    simp only [z,SourceArcCenteredReference.reference,RotationNormalization.rotateConfiguration,
      GeneralPairs.q,m₁,m₂,centralState_zero,centralState_one,centralState_two,centralState_three,
      rotation_apply,m,OutgoingAsymptotics.midpoint,Outgoing.pairMidpoint]
    ring
  change ‖rotation r e‖ = 1 ∧ _ ∧ _ ∧ _ ≤ inner ℝ (GeneralPairs.q (z s)) (rotation r e) ∧
    |inner ℝ (GeneralPairs.q (z s)) (perp (rotation r e))| ≤ 3
  refine ⟨(rotation r).norm_map e |>.trans he,?_,?_,?_,?_⟩
  · change ‖d₁ (z s) - d₁ (z 0)‖ ≤ _
    simpa only [h₁,←map_sub,LinearIsometryEquiv.norm_map] using hmove
  · change ‖d₂ (z s) - d₂ (z 0)‖ ≤ _
    rw [h₂,h₂,←map_sub,LinearIsometryEquiv.norm_map,neg_sub_neg,norm_sub_rev]
    exact hmove
  · simpa only [hq,LinearIsometryEquiv.inner_map_map] using hlong
  · simpa only [hq,RotationNormalization.perp_rotation,LinearIsometryEquiv.inner_map_map] using htrans

/-- One choice of section, followed by a tolerance for the measured entry and
one lower scale threshold, gives the two pair-vector estimates and the three
physical separation estimates on the whole closed outgoing interval. -/
theorem exists_geometry_threshold {q ε₀ : ℝ} (hq : 3 ≤ q) (hε : 0 < ε₀) (hεmax : ε₀ ≤ 1/8) :
    ∃ Kmin ≥ (1024:ℝ), ∀ K ≥ Kmin, ∀ Cgrow ≥ (1:ℝ), ∃ target > 0,
    ∀ Lbase : ℝ, ∃ L₀ ≥ Lbase, ∀ L ≥ L₀,
    ∀ {a T tin S rn ap Rpair Cpair E : ℝ} {u : ℝ → VortexState} {N n : ℕ}
      {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} (r : Circle),
    a < 0 → BootstrapOutgoingPairReference.NormalizedOrbit K a u →
    0 ≤ tin → 0 ≤ S → tin + Scales.tau q L n*S ≤ T → T ≤ 1 → E ≤ target →
    MatchedTriggeredOutgoingImpulse.OutgoingStageData q L T tin S rn ap Rpair Cpair Cgrow K E N n Ω μ u r →
    let d := Scales.d q L n
    let e := rotation r (outDirection u)
    let b := fun t i => CorrectedEnergyStatic.center (μ n i t)
    ∀ t ∈ Icc tin (tin+Scales.tau q L n*S),
      let len := K*d + Scales.Gamma q L n/d * (t-tin)
      ‖e‖ = 1 ∧ ‖d₁ (b t) - d₁ (b tin)‖ ≤ ε₀/2*d ∧ ‖d₂ (b t) - d₂ (b tin)‖ ≤ ε₀/2*d ∧
      3/8*len ≤ inner ℝ (GeneralPairs.q (b t)) e ∧ ‖GeneralPairs.q (b t)‖ ≤ 7*len ∧
      |inner ℝ (GeneralPairs.q (b t)) (perp e)| ≤ ε₀/2 * inner ℝ (GeneralPairs.q (b t)) e := by
  refine ⟨max 1024 (64/ε₀),le_max_left _ _,?_⟩
  intro K hKmin Cgrow hCg
  have hK := (le_max_left _ _).trans hKmin
  have hKε := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hKmin)
  have hC : 0 < Cgrow := zero_lt_one.trans_le hCg
  let guard := 2*Cgrow/ε₀
  have hguard : 1 ≤ guard := (le_div_iff₀ hε).mpr (by linarith)
  let target := Scales.OutgoingPairGrowthGuardSmall.allowance guard
  have htarget : Cgrow*target = ε₀/32 := by
    dsimp [target,Scales.OutgoingPairGrowthGuardSmall.allowance,guard]
    field_simp
    ring
  refine ⟨target,by dsimp [target,Scales.OutgoingPairGrowthGuardSmall.allowance]; positivity,?_⟩
  intro Lbase
  obtain ⟨_,_,L₀,hL₀,_,hcap⟩ := Scales.OutgoingPairGrowthGuardSmall.exists_threshold hq hguard Lbase
  refine ⟨L₀,hL₀,?_⟩
  intro L hL a T tin S rn ap Rpair Cpair E u N n Ω μ r ha hsource htin hS hEnd hT hE hStage
  let d := Scales.d q L n
  let τ := Scales.tau q L n
  let Md := HierarchyRemoteClockCapsC1.clockCap q L n
  let α := Cgrow*(E+Md*S)
  let ν := SourceNormalizationExteriorC1.components tin τ d (μ n)
  let y := fun s i => TransportMoment.centroid (ν i) s
  let z := SourceArcCenteredReference.reference r u
  let e := rotation r (outDirection u)
  let b := fun t i => CorrectedEnergyStatic.center (μ n i t)
  have hd : 0 < d := Scales.d_pos q L n
  have hτ : 0 < τ := Scales.tau_pos q L n
  obtain ⟨hMd,hclock,_⟩ := HierarchyRemoteClockCapsC1.stage_duration htin hS hEnd hT
  have hα : α ≤ ε₀/16 := by
    calc
      _ ≤ Cgrow*(target+target) := mul_le_mul_of_nonneg_left (add_le_add hE
        (hclock.trans (hcap L hL).2.1)) hC.le
      _ = ε₀/16 := by rw [mul_add,htarget];ring
  obtain ⟨_,_,_,_,_,_,_,_,_,hMom,_,_,_,_,hGrowth,hGeom,_⟩ := hStage
  have hEv (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) :
      ‖d₁ (y s)-d₁ (z s)‖+‖d₂ (y s)-d₂ (z s)‖ ≤ α :=
    ((hGrowth s hs).1).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl E) (mul_le_mul_of_nonneg_left hs.2 hMd.le)) hC.le)
  have hbody (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) (i : Fin 4) :
      b (time tin τ s) i = d • y s i := by
    rw [show y s i = d⁻¹ • b (time tin τ s) i from (hMom s hs i).2.2,smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
  have hphys₁ (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : d₁ (b (time tin τ s)) = d • d₁ (y s) := by simp only [d₁,hbody s hs,smul_sub]
  have hphys₂ (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : d₂ (b (time tin τ s)) = d • d₂ (y s) := by simp only [d₂,hbody s hs,smul_sub]
  have hphysQ (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : GeneralPairs.q (b (time tin τ s)) = d • GeneralPairs.q (y s) := by
    simp only [GeneralPairs.q,m₁,m₂,hbody s hs,Complex.real_smul]
    ring
  have hz : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,hS⟩
  dsimp only
  intro t ht
  let s := (t-tin)/τ
  have hs : s ∈ Icc (0:ℝ) S := ⟨div_nonneg (sub_nonneg.mpr ht.1) hτ.le,
    (div_le_iff₀ hτ).mpr (by linarith only [ht.2, mul_comm τ S])⟩
  have ht' : time tin τ s = t := by dsimp [time,s]; field_simp;ring
  have hzero : time tin τ 0 = tin := by simp [time]
  let len := K*d+Scales.Gamma q L n/d*(t-tin)
  have hlen : len = d*(K+s) := by
    have hΓ := (Scales.Gamma_pos q L n).ne'
    dsimp only [len,s,τ,Scales.tau,d]
    field_simp [Scales.d_pos q L n |>.ne',hΓ]
  obtain ⟨he,href₁,href₂,hforward,htrans⟩ := reference_bounds ha hK hsource r s hs.1
  have href : 512/K^2 ≤ ε₀/8 := by
    have hKp : 0 < K := by linarith
    apply (div_le_iff₀ (sq_pos_of_pos hKp)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hKε hKp.le,hK]
  have hp (D : Configuration → Plane) (hc : ∀ v ∈ Icc (0:ℝ) S, ‖D (y v)-D (z v)‖ ≤ α)
      (hr : ‖D (z s)-D (z 0)‖ ≤ 512/K^2)
      (hphys : ∀ v ∈ Icc (0:ℝ) S, D (b (time tin τ v)) = d • D (y v)) :
      ‖D (b t)-D (b tin)‖ ≤ ε₀/2*d := by
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (D (y s)) (D (z s)) (D (y 0))
    have h₂ := norm_sub_le_norm_sub_add_norm_sub (D (z s)) (D (z 0)) (D (y 0))
    have hback : ‖D (z 0)-D (y 0)‖ ≤ α := by rw [norm_sub_rev];exact hc 0 hz
    have hvar : ‖D (y s)-D (y 0)‖ ≤ ε₀/2 := by
      linarith only [h₁,h₂,hc s hs,hback,hr,href,hα,hε]
    have hnow := hphys s hs
    have hentry := hphys 0 hz
    rw [ht'] at hnow
    rw [hzero] at hentry
    rw [hnow,hentry,←smul_sub,norm_smul,Real.norm_of_nonneg hd.le,mul_comm (ε₀/2)]
    exact mul_le_mul_of_nonneg_left hvar hd.le
  have hb₁ := hp d₁ (fun v hv => (le_add_of_nonneg_right (norm_nonneg _)).trans (hEv v hv)) href₁ hphys₁
  have hb₂ := hp d₂ (fun v hv => (le_add_of_nonneg_left (norm_nonneg _)).trans (hEv v hv)) href₂ hphys₂
  have hδ : ‖GeneralPairs.q (y s)-GeneralPairs.q (z s)‖ ≤ α*(K+s) := (hGeom s hs).1
  have hproj (v : Plane) (hv : ‖v‖ = 1) :
      |inner ℝ (GeneralPairs.q (y s)) v-inner ℝ (GeneralPairs.q (z s)) v| ≤ α*(K+s) := by
    have hpv := abs_real_inner_le_norm (GeneralPairs.q (y s)-GeneralPairs.q (z s)) v
    rw [inner_sub_left,hv,mul_one] at hpv
    exact hpv.trans hδ
  have hpar := (abs_le.mp (hproj e he)).1
  have hperp := hproj (perp e) ((NeighborBootstrap.norm_perp _).trans he)
  have hx : 0 ≤ K+s := by linarith only [hK,hs.1]
  have hδ₁ : α*(K+s) ≤ (1/16)*(K+s) :=
    mul_le_mul_of_nonneg_right (by linarith only [hα,hεmax] : α ≤ 1/16) hx
  have hδ₂ := mul_le_mul_of_nonneg_right hα hx
  have hpar' : 3/8*(K+s) ≤ inner ℝ (GeneralPairs.q (y s)) e := by
    linarith only [hforward,hpar,hδ₁]
  have hεx : 64 ≤ ε₀*(K+s) := by nlinarith only [hKε,mul_nonneg hε.le hs.1]
  have htrans' : |inner ℝ (GeneralPairs.q (y s)) (perp e)| ≤ ε₀/2*inner ℝ (GeneralPairs.q (y s)) e := by
    have hbound := abs_add_le (inner ℝ (GeneralPairs.q (y s)) (perp e)-inner ℝ (GeneralPairs.q (z s)) (perp e))
      (inner ℝ (GeneralPairs.q (z s)) (perp e))
    rw [sub_add_cancel] at hbound
    have hlower := mul_le_mul_of_nonneg_left hpar' hε.le
    linarith only [hbound,hperp,htrans,hδ₂,hεx,hlower]
  change ‖e‖ = 1 ∧ _ ∧ _ ∧ 3/8*len ≤ inner ℝ (GeneralPairs.q (b t)) e ∧
    ‖GeneralPairs.q (b t)‖ ≤ 7*len ∧ |inner ℝ (GeneralPairs.q (b t)) (perp e)| ≤ ε₀/2*inner ℝ (GeneralPairs.q (b t)) e
  refine ⟨he,hb₁,hb₂,?_⟩
  rw [←ht',hphysQ s hs,hlen,real_inner_smul_left,real_inner_smul_left,norm_smul,
    Real.norm_of_nonneg hd.le,abs_mul,abs_of_pos hd]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hpar' hd.le]
  · nlinarith only [mul_le_mul_of_nonneg_left (hGeom s hs).2.2.2.2.1.le hd.le]
  · nlinarith only [mul_le_mul_of_nonneg_left htrans' hd.le]

end EulerLean.Patch.BootstrapNormalizedPairGeometry
