import EulerLean.Patch.BootstrapSharpImpulseRow

/-! The second line of (5.10) with the printed fine maximum and the
quartic age polynomial. Only the active unit impulse guard is used. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.BootstrapImpulsePrice
open Set MeasureTheory Euler Vortex ConfigurationField Scales CorrectedEnergyStatic
open BootstrapFinitePair BootstrapFiniteMaterial BootstrapRegimeGeometry BootstrapRegimeComparison Definition41
open BootstrapCoarserGraphHistory HierarchyQuietSelectedLowerCoordinateC1 SourceNormalizationJetsC1
open ReceiverImpulseWeightedIntegral ReceiverFineWeightedIntegral

def fineMaximum (p:ℝ) (D:FullChartSmooth.Parameters) : ℝ :=
  max ‖D.1‖ (max |D.2.1| ‖p⁻¹ • D.2.2‖)

theorem norm_le_fine {p:ℝ} (hp:0<p) (hp1:p≤1) (D:FullChartSmooth.Parameters) : ‖D‖≤fineMaximum p D := by
  have he:D.2.2=p • (p⁻¹ • D.2.2):=by rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  have hχ:‖D.2.2‖≤‖p⁻¹ • D.2.2‖:=by
    calc ‖D.2.2‖=p*‖p⁻¹ • D.2.2‖:=by conv_lhs => rw [he,norm_smul,Real.norm_of_nonneg hp.le]
         _≤_:=mul_le_of_le_one_left (norm_nonneg _) hp1
  change max ‖D.1‖ (max ‖D.2.1‖ ‖D.2.2‖)≤_
  rw [Real.norm_eq_abs]
  exact max_le_max le_rfl (max_le_max le_rfl hχ)

def coefficient (Cy Cc Cv Ct:ℝ) : ℝ :=
  let Ce:=BootstrapQuietOffsetGrowth.coefficient
  32+(1044480+552960*Cy)*Ce+2048*Cc*Ce+Ct*(65+Ce)+2048*Cv

private theorem price_le {Cy Cc Cv Ct A x p X E F F₀ e η:ℝ}
    (hy:0≤Cy) (hc:0≤Cc) (hv:0≤Cv) (ht:0≤Ct) (hA:0≤A) (hx:0≤x)
    (hp:0≤p) (hp1:p≤1) (hX:0≤X) (hX1:X≤1) (hE:0≤E) (hF:0≤F) (hF₀:F₀≤F) (he:0≤e) :
    let Ce:=BootstrapQuietOffsetGrowth.coefficient
    let Tail:=Ct*e*(1+x)^2
    (32*A+Tail)*X+(1044480+552960*Cy)*(Ce*p^2)*E+2048*Cc*(Ce*p^2)*F₀+
      Tail*(Ce*p^2*x+64)+2048*Cv*p^2*η^2 ≤
    coefficient Cy Cc Cv Ct*(A*X+p^2*(F+E)+e*(1+x)^4+p^2*η^2) := by
  let Ce:=BootstrapQuietOffsetGrowth.coefficient
  let Tail:=Ct*e*(1+x)^2
  let M:=coefficient Cy Cc Cv Ct
  have hCe:0≤Ce:=BootstrapQuietOffsetGrowth.coefficient_pos.le
  have hs:1≤(1+x)^2:=by nlinarith only [sq_nonneg x,hx]
  have hsx:x≤(1+x)^2:=by nlinarith only [sq_nonneg x,hx]
  have hpx:p^2*x≤(1+x)^2:=(mul_le_of_le_one_left hx (pow_le_one₀ hp hp1)).trans hsx
  have hgroup:X+(Ce*p^2*x+64)≤(65+Ce)*(1+x)^2:=by
    nlinarith only [hX1,mul_le_mul_of_nonneg_left hpx hCe,hs]
  have hTail:0≤Tail:=by dsimp only [Tail];positivity
  have hsource:Tail*(X+(Ce*p^2*x+64))≤(Ct*(65+Ce))*(e*(1+x)^4):=
    (mul_le_mul_of_nonneg_left hgroup hTail).trans_eq (by dsimp only [Tail];ring)
  let a:=(1044480+552960*Cy)*Ce
  let b:=2048*Cc*Ce
  let c:=Ct*(65+Ce)
  let v:=2048*Cv
  have ka:0≤a:=by dsimp only [a];positivity
  have kb:0≤b:=by dsimp only [b];positivity
  have kc:0≤c:=by dsimp only [c];positivity
  have kv:0≤v:=by dsimp only [v];positivity
  have hM:M=32+a+b+c+v:=rfl
  have hM0:32≤M:=by linarith only [hM,ka,kb,kc,kv]
  have hM1:a≤M:=by linarith only [hM,kb,kc,kv]
  have hM2:b≤M:=by linarith only [hM,ka,kc,kv]
  have hM3:c≤M:=by linarith only [hM,ka,kb,kv]
  have hM4:v≤M:=by linarith only [hM,ka,kb,kc]
  have h0:=mul_le_mul_of_nonneg_right hM0 (mul_nonneg hA hX)
  have h1:=mul_le_mul_of_nonneg_right hM1 (mul_nonneg (sq_nonneg p) hE)
  have h2: b*(p^2*F₀)≤M*(p^2*F):=(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF₀
    (sq_nonneg p)) kb).trans (mul_le_mul_of_nonneg_right hM2 (mul_nonneg (sq_nonneg p) hF))
  have h3:=hsource.trans (mul_le_mul_of_nonneg_right hM3 (mul_nonneg he (by positivity)))
  have h4:=mul_le_mul_of_nonneg_right hM4 (mul_nonneg (sq_nonneg p) (sq_nonneg η))
  dsimp only [a,b,v] at h1 h2 h4
  change (32*A+Tail)*X+(1044480+552960*Cy)*(Ce*p^2)*E+2048*Cc*(Ce*p^2)*F₀+
    Tail*(Ce*p^2*x+64)+2048*Cv*p^2*η^2≤M*(A*X+p^2*(F+E)+e*(1+x)^4+p^2*η^2)
  linarith only [h0,h1,h2,h3,h4]

theorem at_time {q L κ te s Cc:ℝ} {N n:ℕ} {hq:1<q} {h:Pair q L N hq}
    (C:BootstrapRegimeGeometry.Constants) (r:Reference) (K:Parameters) (Φ:Phases n) (G:Graphs n)
    (h3:3≤q) (hL:Real.log 8≤L) (hy:0≤K.Cy) (hc:0≤Cc) (hv:0≤C.Crot)
    (ht:0≤time te (tau q L n) s) (hX:‖actualImpulse q L te n (canonicalTags h) Φ s‖≤1) :
    let t:=time te (tau q L n) s
    let μ:=canonicalTags h
    let p:=positionRatio q L n
    let A:=tau q L n*Scales.h L^beta q
    let F:=fineMaximum p (actualDifference q L te n μ Φ s)
    let E:=coordinateMaximum q L κ K.Λ μ n Φ G t
    BootstrapSharpImpulseRow.Price h C r κ K Cc n Φ G te s ≤
      coefficient K.Cy Cc C.Crot (BootstrapCoarserSourceWeights.coefficient C r)*
        (A*‖actualImpulse q L te n μ Φ s‖+p^2*(F+E)+epsilon q L n*(1+t/tau q L n)^4+p^2*(eta q L n)^2) := by
  let p:=positionRatio q L n
  let D:=actualDifference q L te n (canonicalTags h) Φ s
  have hP:0<p:=positionRatio_pos q L n
  have hp1:p≤1:=(positionRatio_le_one_eighth h3 hL n).trans (by norm_num)
  have hF:=norm_le_fine hP hp1 D
  exact price_le hy hc hv (BootstrapCoarserSourceWeights.positive C r).le
    (mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)) (div_nonneg ht (tau_pos q L n).le)
    hP.le hp1 (norm_nonneg _) hX (by unfold coordinateMaximum;positivity) ((norm_nonneg _).trans hF) hF
    (epsilon_pos (L_pos_of_log_eight_le hL) q n).le

end EulerLean.Patch.BootstrapImpulsePrice
