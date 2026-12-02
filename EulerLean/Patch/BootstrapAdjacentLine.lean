import EulerLean.Patch.BootstrapAdjacentPole
import EulerLean.Patch.BootstrapModelPoleTranslation
import EulerLean.Patch.UpperGradientMaterialMeans

/-! Return from the physical exterior pole to the actual line joining
the triggered means. An observer may move within any fixed multiple of
the receiver length while the model stays on that same central line. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapAdjacentLine
open Set Filter MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapSectionTimes Definition41
open BootstrapOutgoingPairReference KernelGradient RemoteGradient
open private nominal_le line_bounds from EulerLean.Patch.UpperGradientMaterialMeans
open scoped ENNReal
variable {q L H tin t:ℝ} {N k:ℕ} {hq:1<q} {C:Constants}
variable {B:BootstrapRegimeComparison.Constants} {r:Reference} {h:Pair q L N hq}

def mean (h:Pair q L N hq) (b:Fin 2) (k:ℕ) (t:ℝ) : Plane :=
  SourceRigidResidual.mean (fun i=>center (canonicalTags h b k i t))

theorem mean_mem (hg:Regime C B r h H) (b:Fin 2) (hk:k≤N) (ht:t∈Icc (0:ℝ) H) :
    mean h b k t∈Metric.closedBall (reference h b t+(R L k:Plane)) (C.δloc*R L k) := by
  exact NeutralClusterVelocityTaylor.mean_mem_closedBall (fun i=>center (canonicalTags h b k i t))
    (BootstrapArcMaterial.macro_centroid hg b ht hk)

theorem observer (hg:Regime C B r h H) (b:Fin 2) (hk:k≤N) (ht:t∈Icc (0:ℝ) H)
    {W:ℝ} (hsize:W*d q L k≤C.δloc*R L k) {X:Plane} (hX:X∈Metric.closedBall (mean h b k t) (W*d q L k)) :
    X∈Metric.closedBall (reference h b t+(R L k:Plane)) (2*C.δloc*R L k) := by
  apply Metric.closedBall_subset_closedBall' _ hX
  have hh:=Metric.mem_closedBall.mp (mean_mem hg b hk ht)
  linarith only [hh,hsize]

theorem shift (hg:Regime C B r h H) (hK:16≤C.Kout) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*alpha q*L) (hsmall:136*Scales.h L^beta q<C.δloc) (hk:k+1≤N)
    (hout:outgoing q L N (k+1) H C.hStar C.Rout (tags h)=some tin) (ht:t∈Icc tin H)
    {W:ℝ} (hW:0≤W) (hsize:W*d q L k≤C.δloc*R L k) (X:Plane)
    (hX:X∈Metric.closedBall (mean h 1 k t) (W*d q L k)) (θ:ℝ) {s:ℝ} (hs:0≤s) :
    let dR:=d q L k
    let γ:=Gamma q L (k+1)/Gamma q L k
    let ρ:=timeRatio q L k
    let M:=γ^2 • ReceiverCoefficient.actualMoment (normalizedShift r) ρ θ s
    let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L (k+1)) (canonicalTags h 1 (k+1)) tin t
    let z:=dR⁻¹ • X-dR⁻¹ • c
    let X₀:=dR⁻¹ • (mean h 1 k t-mean h 1 (k+1) t)
    let A:=BootstrapModelPoleTranslation.orbitConstant C r*ρ+4*s
    0<‖z‖ → R L k/2≤‖z‖*dR → γ^2/‖z‖^4≤16*epsilon q L k →
      D q L k/2≤‖X₀‖ ∧ ‖X₀‖≤2*D q L k ∧
      ‖thirdContraction z M-thirdContraction X₀ M‖/epsilon q L k≤
        36864*C.δloc*radialRatio L k*A+12288*W*A/D q L k := by
  let dR:=d q L k
  let Rn:=R L k
  let RD:=R L (k+1)
  let δ:=C.δloc
  let c:=CanonicalClusterExteriorReferenceC1.reference 1 (h.evolution 1).vorticity (Gamma q L (k+1)) (canonicalTags h 1 (k+1)) tin t
  let z:=dR⁻¹ • X-dR⁻¹ • c
  let X₀:=dR⁻¹ • (mean h 1 k t-mean h 1 (k+1) t)
  let Dext:=‖z‖
  let Dnom:=D q L k
  let ρ:=radialRatio L k
  let A:=BootstrapModelPoleTranslation.orbitConstant C r*timeRatio q L k+4*s
  have hd:0<dR:=d_pos q L k
  have hR:0<Rn:=R_pos L k
  have hRD:0<RD:=R_pos L (k+1)
  have hδ:0<δ:=hg.2.1.1.1
  have hδmax:δ≤1/64:=hg.2.1.1.2.1.le
  have hρ:0<ρ:=radialRatio_pos L k
  have hρ1:ρ≤1/8:=radialRatio_le_one_eighth hL k
  have htH:t∈Icc (0:ℝ) H:=⟨(BootstrapOutgoingPairGeometry.entry_mem hg hk hout).1.trans ht.1,ht.2⟩
  have hT:=mean_mem hg 1 ((Nat.le_succ k).trans hk) htH
  have hD:=mean_mem hg 1 hk htH
  have hline:=line_bounds (q:=q) hL hδ.le hδmax _ _ _ hT hD
  have hb:=BootstrapAdjacentPole.confined hg hL hScale hsmall hk hout ht
  have hdisp:‖mean h 1 (k+1) t-c‖≤3*δ*RD:=by
    have hh:=dist_triangle (mean h 1 (k+1) t) (reference h 1 t+(RD:Plane)) c
    rw [dist_comm (reference h 1 t+(RD:Plane)) c] at hh
    have h1:=Metric.mem_closedBall.mp hD
    have h2:=Metric.mem_closedBall.mp hb
    change dist (mean h 1 (k+1) t) (reference h 1 t+(RD:Plane))≤δ*RD at h1
    change dist c (reference h 1 t+(RD:Plane))≤2*δ*RD at h2
    rw [←dist_eq_norm]
    linarith only [hh,h1,h2]
  have hdisp':‖dR⁻¹ • (mean h 1 (k+1) t-c)‖*dR≤3*δ*RD:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,mul_comm (dR⁻¹),inv_mul_cancel_right₀ hd.ne']
    exact hdisp
  dsimp only
  intro hz hlo hscale
  change 0<Dext at hz
  change Rn/2≤Dext*dR at hlo
  have hfac:0≤6*δ*ρ:=by positivity
  have hp:=mul_le_mul_of_nonneg_left hlo hfac
  have hprod:(6*δ*ρ)*(Rn/2)=3*δ*RD:=by change (6*δ*(RD/Rn))*(Rn/2)=3*δ*RD;field_simp;norm_num
  rw [hprod] at hp
  have hdonor:‖dR⁻¹ • (mean h 1 (k+1) t-c)‖≤6*δ*ρ*Dext:=
    (mul_le_mul_iff_of_pos_right hd).mp (hdisp'.trans (hp.trans_eq (by ring)))
  have hobs:‖dR⁻¹ • (X-mean h 1 k t)‖≤W:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le]
    have hh:‖X-mean h 1 k t‖≤W*dR:=by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hX
    exact (mul_le_mul_of_nonneg_left hh (inv_pos.mpr hd).le).trans_eq (by field_simp)
  have hsum:‖z-X₀‖≤W+6*δ*ρ*Dext:=by
    have he:z-X₀=dR⁻¹ • (X-mean h 1 k t)+dR⁻¹ • (mean h 1 (k+1) t-c):=by
      simp only [z,X₀,smul_sub];abel
    rw [he];exact (norm_add_le _ _).trans (add_le_add hobs hdonor)
  have hwrat:W≤2*δ*Dext:=by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    exact hsize.trans (by nlinarith only [mul_le_mul_of_nonneg_left hlo hδ.le])
  have hRatHalf:2*δ+6*δ*ρ≤1/2:=by
    nlinarith only [hδmax,mul_le_mul hδmax hρ1 hρ.le (by norm_num : (0:ℝ)≤1/64)]
  have hhalf:‖z-X₀‖≤Dext/2:=hsum.trans ((add_le_add hwrat le_rfl).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right hRatHalf hz.le]))
  have hpay:=(BootstrapModelPoleTranslation.estimate hg.2.1 hK (timeRatio_pos q L k)
    (epsilon_pos (L_pos_of_log_eight_le hL) q k) θ hs z (z-X₀) hz hhalf hscale).2.2
  rw [sub_sub_cancel] at hpay
  have hnom:Dnom≤2*Dext:=nominal_le (L_pos_of_log_eight_le hL) hz hscale
  have hn:0<Dnom:=D_pos (L_pos_of_log_eight_le hL) q k
  have hWR:W/Dext≤2*W/Dnom:=(div_le_div_iff₀ hz hn).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hnom hW])
  have hratio:‖z-X₀‖/Dext≤6*δ*ρ+2*W/Dnom:=by
    apply (div_le_div_of_nonneg_right hsum hz.le).trans
    rw [add_div,mul_div_cancel_right₀ _ hz.ne']
    linarith only [hWR]
  have hA:0≤A:=(norm_nonneg _).trans (BootstrapModelPoleTranslation.moment hg.2.1 hK (timeRatio_pos q L k) θ hs).2
  exact ⟨hline.1,hline.2,hpay.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hratio (by norm_num : (0:ℝ)≤6144)) hA).trans_eq (by ring))⟩

end EulerLean.Patch.BootstrapAdjacentLine
