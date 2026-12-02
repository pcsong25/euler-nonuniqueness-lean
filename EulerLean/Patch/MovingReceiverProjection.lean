import EulerLean.Patch.ReceiverAffineChartReplacement
import EulerLean.Patch.MaterialReceiverSectionPhase
import EulerLean.Patch.WeightedUpperGradientSmall

/-! Projection of the signed material tensor on the actual moving chart,
with the relative angle measured at the original section, printed pp. 56–58. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.MovingReceiverProjection
open Set Filter MeasureTheory Euler Vortex Scales ConfigurationField SourceNormalizationJetsC1
open SignedMoment RemoteGradient KernelGradient KernelGradientCancellation ReceiverCoefficient
open CorrectedEnergyStatic SelectedCurrentAdjacentLineHelper MaterialLineQuadrupole
open PhysicalUpperExpandingProjectionC1 CurrentWeightedDifferenceIntegral WeightedPhysicalGradientTails
open scoped ENNReal Topology

/-- Receiver-normalized signed U forcing from the moving line between
the two triggered means, projected in the given material receiver chart. -/
def signal (q L te : ℝ) (k : ℕ) (μ : ℕ → Fin 4 → ℝ → Plane → ℝ) (u : ℝ → VortexState)
    (θ : ℝ) (p : ℝ → FullChartSmooth.Parameters) (s : ℝ) : ℝ :=
  affineU (p s) (moving q L te k μ u θ s)/epsilon q L k

private theorem moving_continuous {q L te S δ ap T K a₀ C₀ : ℝ} {k N : ℕ}
    {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {Ω : ℝ → Plane → ℝ} {u : ℝ → VortexState}
    (hL : 0 < L) (hte : 0 ≤ te) (ha : a₀ < 0)
    (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u)
    (hLine : CurrentAdjacentData q L δ ap T te S k N Ω μ) (θ : ℝ) :
    ContinuousOn (moving q L te k μ u θ) (Icc (0:ℝ) S) := by
  let τ := tau q L k
  let dR := d q L k
  let r := timeRatio q L k
  let gap := R L k-R L (k+1)
  let c := fun j t => SourceMeanCenter.mean (fun i : Fin 4 => TransportMoment.centroid (μ j i)) t
  let X := fun s => dR⁻¹ • (c k (time te τ s)-c (k+1) (time te τ s))
  let z := fun s => gap⁻¹ • (c k (time te τ s)-c (k+1) (time te τ s))
  let γ := Gamma q L (k+1)/Gamma q L k
  let M := fun s => γ^2 • actualMoment u r θ s
  have hGap : 0 < gap := hLine.1.1
  have hD := D_pos hL q k
  have hSub : Icc (0:ℝ) S ⊆ Icc (-(te/τ)) S := Icc_subset_Icc (neg_nonpos.mpr (div_nonneg hte (tau_pos q L k).le)) le_rfl
  have hX (s : ℝ) : X s=D q L k • z s := by
    dsimp only [X,z,D,dR,gap]; rw [smul_smul]; congr 1
    field_simp [show R L k-R L (k+1) ≠ 0 from hGap.ne']
  have hXC : ContinuousOn X (Icc (0:ℝ) S) := ((hLine.1.2.2.2.2.1.mono hSub).const_smul (D q L k)).congr (fun s _ => hX s)
  have hX0 (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : X s ≠ 0 := by
    rw [hX]
    exact smul_ne_zero hD.ne' (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hLine.2.2.2 s (hSub hs)).2))
  have hM : ContinuousOn M (Icc (0:ℝ) S) := (moment_continuous ha (timeRatio_pos q L k) hSource θ).const_smul (γ^2)
  have hCoef : ContinuousOn (fun s => -3*Complex.I*star ((M s) 1+Complex.I*(M s) Complex.I)) (Icc (0:ℝ) S) :=
    (((hM.clm_apply continuousOn_const).add ((hM.clm_apply continuousOn_const).const_mul Complex.I)).star).const_mul (-3*Complex.I)
  have hAnti := continuous_antiLinear.comp_continuousOn
    (((hXC.star.inv₀ (fun s hs => star_ne_zero.mpr (hX0 s hs))).pow 4).mul hCoef)
  have hc (j : ℕ) (t : ℝ) : c j t=SourceRigidResidual.mean (fun i => center (μ j i t)) := by
    simp only [c,SourceMeanCenter.mean,TransportMoment.centroid,CorrectedEnergyStatic.center,SourceRigidResidual.mean,Vortex.centroid,
      Fin.sum_univ_four,Fintype.card_fin,Nat.cast_ofNat,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]
    exact inv_mul_eq_div _ _
  apply hAnti.congr
  intro s hs
  change moving q L te k μ u θ s=antiLinear ((star (X s))⁻¹^4*(-3*Complex.I*star ((M s) 1+Complex.I*(M s) Complex.I)))
  rw [←thirdContraction_eq_antiLinear (hX0 s hs) (M s)]
  dsimp only [moving,X,M]
  rw [hc,hc]

private theorem weighted_triangle {S c d : ℝ} {a f g h : ℝ → ℝ} (hS : 0 ≤ S)
    (ha : IntegrableOn a (Icc 0 S)) (hf : ContinuousOn f (Icc (0:ℝ) S)) (hh : ContinuousOn h (Icc (0:ℝ) S))
    (hfg : Weighted a (fun s => |f s-g s|) S c) (hgh : Weighted a (fun s => |g s-h s|) S d) :
    Weighted a (fun s => |f s-h s|) S (c+d) := by
  have hw : ContinuousOn (weight a) (Icc (0:ℝ) S) := (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha).absolutelyContinuousOnInterval_intervalIntegral
    (by simp)).continuousOn.mono Icc_subset_uIcc |>.neg.rexp
  have hC := (hf.sub hh).abs
  have hWI : IntegrableOn (fun s => weight a s*|f s-h s|) (Icc 0 S) := (hw.mul hC).integrableOn_compact isCompact_Icc
  have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hfg.2.2.1
  have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hgh.2.2.1
  have hB := intervalIntegral.integral_mono_on hS ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hWI)
    (h1.add h2) (fun s _ => (mul_le_mul_of_nonneg_left (abs_sub_le (f s) (g s) (h s)) (Real.exp_pos _).le).trans_eq (mul_add _ _ _))
  rw [intervalIntegral.integral_add h1 h2] at hB
  exact ⟨hC,hC.integrableOn_compact isCompact_Icc,hWI,hB.trans (add_le_add hfg.2.2.2 hgh.2.2.2)⟩

/-- Every fixed normalized allowance pays the full line-freezing cost
on the moving receiver, with one large scale before all stages. -/
theorem line_on_schedule {lam q ap C₀ Csched tol : ℝ} (hlam : 0 < lam) (hq : 3 ≤ q)
    (hap : 0 < ap) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Csched) (htol : 0 < tol) :
    ∀ᶠ L : ℝ in atTop, ∀ {k N : ℕ} {te S T δ K a₀ : ℝ} {Ω : ℝ → Plane → ℝ}
      {μ : ℕ → Fin 4 → ℝ → Plane → ℝ} {u : ℝ → VortexState},
      a₀ < 0 → TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u →
      0 ≤ te → 0 ≤ S → δ ≤ 1/64 →
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      CurrentAdjacentData q L δ ap T te S k N Ω μ →
      ∀ θ : ℝ, ∀ p : ℝ → FullChartSmooth.Parameters, ContinuousOn p (Icc (0:ℝ) S) →
      (∀ s ∈ Icc (0:ℝ) S, (p s).1 ∈ smallSaddleBox ∧ ‖(p s).2.2‖ ≤ 1/16) →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
      ContinuousOn (signal q L te k μ u θ p) (Icc (0:ℝ) S) ∧
      Weighted a (fun s => |signal q L te k μ u θ p s-affineU (p s) (B (actualMoment u (timeRatio q L k) θ s))|) S tol := by
  obtain ⟨C,hC,hCompare⟩ := ReceiverAffineChartReplacement.bounds
  obtain ⟨W,hW,hFreeze⟩ := MaterialLineQuadrupole.weighted hlam
  let G := 2*(2*(256/(ap/2)^2+8/(ap/2))+272)
  let P := C*W*G*(C₀+4)
  have hP : 0 ≤ P := by dsimp only [P,G]; positivity
  filter_upwards [WeightedUpperGradientSmall.eventually_on_schedule (A:=0) hq le_rfl hP hCs htol,
    eventually_ge_atTop (Real.log 8)] with L hPay hL
  intro k N te S T δ K a₀ Ω μ u ha₀ hSource hte hS hδ hSched hLine θ p hp hBox a ha hRate
  have hL0 := L_pos_of_log_eight_le hL
  let ε := epsilon q L k
  let r := timeRatio q L k
  let Q := moving q L te k μ u θ
  let M := fun s => B (actualMoment u r θ s)
  let err := fun s => |signal q L te k μ u θ p s-affineU (p s) (M s)|
  have hε : 0 < ε := epsilon_pos hL0 q k
  have hQ : ContinuousOn Q (Icc (0:ℝ) S) := moving_continuous hL0 hte ha₀ hSource hLine θ
  have hM : ContinuousOn M (Icc (0:ℝ) S) := by
    dsimp only [M]; simp_rw [B_eq_antiLinear]
    have h := MaterialLineQuadrupole.moment_continuous (S:=S) ha₀ (timeRatio_pos q L k) hSource θ
    exact continuous_antiLinear.comp_continuousOn (((h.clm_apply continuousOn_const).add ((h.clm_apply continuousOn_const).const_mul Complex.I)).star.const_mul (-3*Complex.I))
  have hSig : ContinuousOn (signal q L te k μ u θ p) (Icc (0:ℝ) S) :=
    (ReceiverAffineChartReplacement.continuous_affine hp hQ hBox).div_const ε
  have hE : ContinuousOn err (Icc (0:ℝ) S) := (hSig.sub (ReceiverAffineChartReplacement.continuous_affine hp hM hBox)).abs
  have hPr := hFreeze hq hL hap hδ hte hS ha₀ hC₀ hSource hLine θ a ha hRate
  have hPt (s : ℝ) (hs : s ∈ Icc (0:ℝ) S) : err s ≤ C*freezingError q L te k μ u θ s := by
    obtain ⟨hB,hξ⟩ := hBox s hs
    have hh := (hCompare (p s) (p s) hB hB hξ hξ (Q s) (ε • M s)).1
    have he : affineU (p s) (ε • M s)=ε*affineU (p s) (M s) :=
      congrArg (fun y : SourceShapeProjection.Shape => y.2.1) (SourceShapeProjection.projected_smul (p s) ε (fun x => M s x))
    rw [sub_self,norm_zero,mul_zero,zero_add,he] at hh
    have hdiv : affineU (p s) (Q s)/ε-affineU (p s) (M s)=(affineU (p s) (Q s)-ε*affineU (p s) (M s))/ε := by field_simp
    change |affineU (p s) (Q s)/ε-affineU (p s) (M s)| ≤ C*(‖Q s-ε • M s‖/ε)
    rw [hdiv,abs_div,abs_of_pos hε,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hh hε.le
  obtain ⟨_,_,hWeight⟩ := FullAgeQuadraticWeightedCostHelper.bounds hlam
  have hw := (hWeight (s0:=0) (r:=0) hS le_rfl le_rfl zero_le_one a ha hRate).1
  have hWI : IntegrableOn (fun s => weight a s*err s) (Icc 0 S) := (hw.mul hE).integrableOn_compact isCompact_Icc
  have hInt := intervalIntegral.integral_mono_on hS ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hWI)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr hPr.2.2.1).const_mul C) (fun s hs =>
      (mul_le_mul_of_nonneg_left (hPt s hs) (Real.exp_pos _).le).trans_eq (by dsimp only [weight]; ring))
  rw [intervalIntegral.integral_const_mul] at hInt
  have hBd := hInt.trans (mul_le_mul_of_nonneg_left hPr.2.2.2 hC.le)
  have hSmall := hPay k N te hte hSched 0 le_rfl
  simp only [zero_mul,mul_zero,zero_add] at hSmall
  have hρ : positionRatio q L k ≤ (D q L k)⁻¹ := by
    rw [D_eq_one_sub_radialRatio_div,inv_div,le_div_iff₀ (sub_pos.mpr (radialRatio_lt_one hL0 k))]
    exact mul_le_of_le_one_right (positionRatio_pos q L k).le (sub_le_self _ (radialRatio_pos L k).le)
  have hAge : 0 ≤ 1+te/tau q L k := add_nonneg zero_le_one (div_nonneg hte (tau_pos q L k).le)
  refine ⟨hSig,hE,hE.integrableOn_compact isCompact_Icc,hWI,hBd.trans ?_⟩
  change C*(W*G*(C₀+4)*(1+te/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k)) ≤ tol
  calc
    _ = P*(1+te/tau q L k)*(tau q L k*h L^beta q+positionRatio q L k) := by dsimp only [P]; ring
    _ ≤ P*(1+te/tau q L k)*(tau q L k*h L^beta q+(D q L k)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hρ) (mul_nonneg hP hAge)
    _ ≤ tol := hSmall

/-- The provisional comparison in (5.24) gives the early distance
needed by the projection, using only the upper bound on the true rate. -/
theorem early_distance {q L S b M age Ccmp Rquiet φ₀ : ℝ} {k : ℕ} (hL : 0 < L)
    (hS : 0 ≤ S) (hb : 0 ≤ b) (hM : 0 ≤ M) (hAge : age ∈ Icc (0:ℝ) 1)
    (hC : 0 ≤ Ccmp) (hR : 0 ≤ Rquiet) (p pQ : ℝ → FullChartSmooth.Parameters) (a : ℝ → ℝ)
    (ha : IntegrableOn a (Icc 0 S)) (hRate : ∀ s ∈ Icc (0:ℝ) S, a s ≤ M)
    (hTrack : ∀ s ∈ Icc (0:ℝ) S, ‖p s-ReferenceChartUpperGradientProjection.reference φ₀ s‖ ≤
      ‖p s-pQ s‖+Rquiet*ReferenceBox.width q L k*(1+age+s)^2)
    (hDiff : ∀ s ∈ Icc (0:ℝ) (min b S), weight a s*‖p s-pQ s‖ ≤ Ccmp*(epsilon q L k+(eta q L k)^2)) :
    ∀ s ∈ Icc (0:ℝ) (min b S), ‖p s-ReferenceChartUpperGradientProjection.reference φ₀ s‖ ≤
      (Ccmp+4*Rquiet)*(1+b)^2*Real.exp (M*b)*(epsilon q L k+ReferenceBox.width q L k+(D q L k)⁻¹) := by
  let w := ReferenceBox.width q L k
  let e := epsilon q L k+(eta q L k)^2
  let base := epsilon q L k+w+(D q L k)⁻¹
  let Eb := Real.exp (M*b)
  let Pb := (1+b)^2
  have hε := epsilon_pos hL q k
  have hτ : 0 ≤ tau q L k*h L^beta q := mul_nonneg (tau_pos q L k).le (Real.rpow_nonneg (h_pos L).le _)
  have hw : 0 ≤ w := add_nonneg hτ (sq_nonneg _)
  have hid : 0 ≤ (D q L k)⁻¹ := inv_nonneg.mpr (D_pos hL q k).le
  have hE : 1 ≤ Eb := Real.one_le_exp (mul_nonneg hM hb)
  have hP : 1 ≤ Pb := by dsimp only [Pb]; nlinarith only [hb,sq_nonneg b]
  have hbase : 0 ≤ base := add_nonneg (add_nonneg hε.le hw) hid
  have he : e ≤ base := by dsimp only [e,base,w,ReferenceBox.width]; linarith only [hτ,hid]
  have hwB : w ≤ base := by dsimp only [base]; linarith only [hε.le,hid]
  intro s hs
  have hsS := hs.2.trans (min_le_right b S)
  have hsb := hs.2.trans (min_le_left b S)
  have hsI : s ∈ Icc (0:ℝ) S := ⟨hs.1,hsS⟩
  let I := ∫ t in 0..s,a t
  have hAI : IntervalIntegrable a volume 0 s := ((intervalIntegrable_iff_integrableOn_Icc_of_le hS).mpr ha).mono_set
    (by rw [uIcc_of_le hs.1,uIcc_of_le hS]; exact Icc_subset_Icc_right hsS)
  have hi := intervalIntegral.integral_mono_on hs.1 hAI (intervalIntegrable_const (b:=s) (c:=M))
    (fun v hv => hRate v ⟨hv.1,hv.2.trans hsS⟩)
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hi
  have hiB : Real.exp I ≤ Eb := Real.exp_le_exp.mpr (hi.trans ((mul_comm s M).trans_le (mul_le_mul_of_nonneg_left hsb hM)))
  have hd : ‖p s-pQ s‖ ≤ Ccmp*Pb*Eb*base := by
    have hx : Real.exp I*weight a s=1 := by dsimp only [weight,I]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = Real.exp I*(weight a s*‖p s-pQ s‖) := by rw [←mul_assoc,hx,one_mul]
      _ ≤ Real.exp I*(Ccmp*base) := mul_le_mul_of_nonneg_left ((hDiff s hs).trans (mul_le_mul_of_nonneg_left he hC)) (Real.exp_pos _).le
      _ ≤ Eb*(Ccmp*base) := mul_le_mul_of_nonneg_right hiB (mul_nonneg hC hbase)
      _ ≤ Ccmp*Pb*Eb*base := by
        calc
          _ = Ccmp*Eb*base := by ring
          _ ≤ (Ccmp*Pb)*Eb*base := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hP) (zero_le_one.trans hE)) hbase
  have hp : (1+age+s)^2 ≤ 4*Pb := by
    have h1 : 0 ≤ 1+age+s := by linarith only [hAge.1,hs.1]
    have h2 : 1+age+s ≤ 2*(1+b) := by linarith only [hAge.2,hsb,hb]
    exact (pow_le_pow_left₀ h1 h2 2).trans_eq (by dsimp only [Pb]; ring)
  have hq : Rquiet*w*(1+age+s)^2 ≤ 4*Rquiet*Pb*Eb*base := by
    calc
      _ ≤ (Rquiet*base)*(4*Pb) := mul_le_mul (mul_le_mul_of_nonneg_left hwB hR) hp (sq_nonneg _) (mul_nonneg hR hbase)
      _ = (4*Rquiet*Pb)*base := by ring
      _ ≤ ((4*Rquiet*Pb)*Eb)*base := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (mul_nonneg (by norm_num) hR) (zero_le_one.trans hP)) hE) hbase
  exact (hTrack s hsI).trans ((add_le_add hd hq).trans_eq (by dsimp only [Pb,Eb,base,w]; ring))

/-- The normalized moving tensor differs from the forcing at the actual
relative section angle by an arbitrarily small weighted integral. The
same fixed L works for every donor angle, section and cutoff. -/
theorem on_schedule {lam q ap C₀ Csched tol M c Ccmp Rquiet K a₀ : ℝ}
    (hlam : 0 < lam) (hq : 3 ≤ q) (hap : 0 < ap) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Csched)
    (htol : 0 < tol) (hM : 0 ≤ M) (hc : 0 < c) (hMc : M*c ≤ 1/4) (hC : 0 ≤ Ccmp) (hR : 0 ≤ Rquiet)
    (u : ℝ → VortexState) (ha₀ : a₀ < 0) (hSource : TriggeredHierarchyTopInitializationUniformC1.SelectedSourceData K a₀ C₀ u) :
    ∀ᶠ L : ℝ in atTop, ∀ {k N : ℕ} {te S T δ : ℝ} {Ω : ℝ → Plane → ℝ} {μ : ℕ → Fin 4 → ℝ → Plane → ℝ},
      let τ := tau q L k
      let r := timeRatio q L k
      let b := c*Real.log (D q L k)
      0 ≤ te → 0 ≤ S → δ ≤ 1/64 →
      te ≤ Csched*(∑ j ∈ Finset.Icc (k+1) N, tau q L j*(1+ell q L j)) →
      CurrentAdjacentData q L δ ap T te S k N Ω μ →
      ∀ θ : ℝ, ∀ φQ : ℝ → ℝ, ∀ p pQ : ℝ → FullChartSmooth.Parameters, ContinuousOn p (Icc (0:ℝ) S) →
      (∀ s ∈ Icc (0:ℝ) S, (p s).1 ∈ smallSaddleBox ∧ ‖(p s).2.2‖ ≤ 1/16) →
      (∀ s ∈ Icc (0:ℝ) S, ‖p s-ReferenceChartUpperGradientProjection.reference (φQ te) s‖ ≤
        ‖p s-pQ s‖+Rquiet*ReferenceBox.width q L k*(1+te/τ+s)^2) →
      ∀ a : ℝ → ℝ, IntegrableOn a (Icc 0 S) → (∀ s ∈ Icc (0:ℝ) S, a s ≤ M) →
      (∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo 0 S)), lam/2 ≤ a s) →
      (∀ s ∈ Icc (0:ℝ) (min b S), weight a s*‖p s-pQ s‖ ≤ Ccmp*(epsilon q L k+(eta q L k)^2)) →
      ContinuousOn (signal q L te k μ u θ p) (Icc (0:ℝ) S) ∧
      Weighted a (fun s => |signal q L te k μ u θ p s-actualForcing u r (MaterialReceiverSectionPhase.relative μ k te θ φQ) s|) S tol := by
  obtain ⟨C,_,W,_,hAff⟩ := ReceiverAffineChartReplacement.on_hierarchy hlam
  have ht : 0 < tol/3 := by linarith only [htol]
  have hA : 0 ≤ Ccmp+4*Rquiet := by positivity
  filter_upwards [line_on_schedule hlam hq hap hC₀ hCs ht,MaterialReceiverSectionPhase.on_schedule hlam hq hap hC₀ hCs ht,
    hAff u hq ha₀ hC₀ hSource hc hMc hA ht 2,SourceComparisonShortClock.eventually_finite_schedule hq hCs zero_lt_one,
    EarlyReceiverClock.eventually_log_distance hq 0] with L hLinePay hPhasePay hChart hClock hLog
  intro k N te S T δ Ω μ
  dsimp only
  intro hte hS hδ hSchedule hLine θ φQ p pQ hp hBox hTrack a ha hUp hLow hDiff
  let r := timeRatio q L k
  let angle := MaterialReceiverSectionPhase.relative μ k te θ φQ
  have hAge : te/tau q L k ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hte (tau_pos q L k).le,
    (hClock.2.2 k (k+1) N (Nat.lt_succ_self k) te hte hSchedule).le⟩
  have hEarly := early_distance (L_pos_of_log_eight_le hClock.1) hS (mul_nonneg hc.le (hLog k)) hM hAge hC hR p pQ a ha hUp hTrack hDiff
  obtain ⟨hCsg,hC1⟩ := hLinePay ha₀ hSource hte hS hδ hSchedule hLine θ p hp hBox a ha hLow
  obtain ⟨hC2,hSmall⟩ := hChart k S hS θ (φQ te) p hp hBox hEarly a ha hLow
  have hC3 := hPhasePay ha₀ hSource hte hS hδ hSchedule hLine θ φQ a ha hLow
  have hF (φ : ℝ) : ContinuousOn (actualForcing u r φ) (Icc (0:ℝ) S) :=
    (continuousOn_actualForcing ha₀ (timeRatio_pos q L k) (fun t ht => (hSource.1 t ht).2) φ).mono (fun _ hs => hs.1)
  have h12 := weighted_triangle hS ha hCsg (hF (θ+φQ te+Real.pi/4)) hC1 hC2
  have h123 := weighted_triangle hS ha hCsg (hF angle) h12 hC3
  exact ⟨hCsg,h123.1,h123.2.1,h123.2.2.1,h123.2.2.2.trans (by linarith only [hSmall])⟩

end EulerLean.Patch.MovingReceiverProjection
