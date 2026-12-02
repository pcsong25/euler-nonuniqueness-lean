import EulerLean.Patch.NonselfSpatialAllDerivatives

/-!
# Literal centroid-ball spatial estimates from actual component geometry

Source: PDF page32, the concentric centroid balls in the SPATIAL part
of(4.5). Center separation cstar*d and actual other-component carriers
of radius cstar*d/32 give a genuine ACTIVE pole gap(cstar/2)*d on the
entire CLOSED cstar*d/4 receiving ball. Primary dist_triangle4 and
closedBall_subset_closedBall' provide the geometry; no gap is assumed.

The literal Gaussian scales give d_k<=h*R_k. Thus the SINGLE index-free
large-L margin h*cstar/4<=delta places these centroid balls inside the
original doubled configuration ball simultaneously for every index.
No radius containment is inserted as an independent analytic premise.

The actual nonself all-order theorem yields signed original kernel/DK
row integrability, genuine spatial C-infinity and all orders nu>=1 with
constants512/cstar^2 and16/cstar. ANY smaller radius is allowed, including
both source concentric radii cstar*d/8 and cstar*d/4 and smaller pair balls.
The final specialization uses literal RAW current first moments and first
proves their genuine weighted L1 from the existing L1/carrier data, with
no incoming centroid certificate or L-infinity density value.

Current geometric localization/separation remain honest stopped-regime
hypotheses. This does not construct that simultaneous regime, crossings,
material derivatives or joint space-time C-infinity.
-/

noncomputable section
namespace EulerLean.Patch.NonselfCentroidBallSpatial
open Set MeasureTheory Euler

theorem d_le_h_mul_radius {q L:ℝ} (hq:3≤q) (hL:0≤L) (k:ℕ):
    Scales.d q L k≤Scales.h L*Scales.R L k:=by
  rw [Scales.d_eq_exp,Scales.h,Scales.R,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hrho:0≤Scales.rho q-1:=sub_nonneg.mpr (Scales.one_lt_rho hq).le
  nlinarith only [mul_nonneg hL (mul_nonneg hrho (sq_nonneg (k:ℝ)))]

theorem observation_radius_le {q L cstar δ:ℝ} (hq:3≤q) (hL:0≤L) (hc:0≤cstar)
    (hMargin:Scales.h L*cstar/4≤δ) (k:ℕ):
    cstar*Scales.d q L k/4≤δ*Scales.R L k:=by
  calc
    _≤cstar*(Scales.h L*Scales.R L k)/4:=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (d_le_h_mul_radius hq hL k) hc) (by norm_num)
    _=(Scales.h L*cstar/4)*Scales.R L k:=by ring
    _≤δ*Scales.R L k:=mul_le_mul_of_nonneg_right hMargin (Scales.R_pos L k).le

theorem active_gap {cstar d:ℝ} (hc:0<cstar) (hd:0<d)
    (b:Fin 4→Plane) (μ:Fin 4→Plane→ℝ) (i:Fin 4)
    (hsep:∀j∈Finset.univ.erase i,cstar*d≤‖b i-b j‖)
    (hcarrier:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (b j) (cstar*d/32)→μ j y=0)
    {x:Plane} (hx:x∈Metric.closedBall (b i) (cstar*d/4)):
    ∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),μ j y≠0→(cstar/2)*d≤‖x-y‖:=by
  intro j hj
  have hix:dist (b i) x≤cstar*d/4:=by
    simpa only [Metric.mem_closedBall,dist_comm] using hx
  filter_upwards [hcarrier j hj] with y hy hμ
  have hyB:y∈Metric.closedBall (b j) (cstar*d/32):=by
    by_contra hn
    exact hμ (hy hn)
  have hyj:=Metric.mem_closedBall.mp hyB
  have ht:=dist_triangle4 (b i) x y (b j)
  have hs:cstar*d≤dist (b i) (b j):=by simpa only [dist_eq_norm] using hsep j hj
  rw [dist_eq_norm x y] at ht
  nlinarith only [hs,hix,hyj,ht,mul_pos hc hd]

theorem bounds_on_ball {q L δ cstar r:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<cstar) (hc1:cstar≤1) (hMargin:Scales.h L*cstar/4≤δ)
    {k N:ℕ} (hkN:k≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (b:Fin 4→Plane) (i:Fin 4) (Z:Plane)
    (h1:∀j≤N,∀l,Integrable (μ j l) volume)
    (hpos:∀j≤N,∀l,∀ᵐy ∂(volume:Measure Plane),0≤μ j l y)
    (hmass:∀j≤N,∀l,(∫y:Plane,μ j l y)=1)
    (hcarrier:∀j≤N,∀l,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j l y=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k))
    (hsep:∀j∈Finset.univ.erase i,cstar*Scales.d q L k≤‖b i-b j‖)
    (hLocal:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (b j) (cstar*Scales.d q L k/32)→μ k j y=0)
    (hr:r≤cstar*Scales.d q L k/4):
    ∀x∈Metric.closedBall (b i) r,
      (∀j≤N,∀l,j≠k∨l≠i→
        Integrable (fun y:Plane=>((Scales.Gamma q L j*ε l)*μ j l y) • kernel (x-y)) volume ∧
        Integrable (fun y:Plane=>((Scales.Gamma q L j*ε l)*μ j l y) • fderiv ℝ kernel (x-y)) volume) ∧
      ContDiffAt ℝ (⊤:ℕ∞) (HierarchyVelocitySplitting.nonself q L N k i ε μ) x ∧
      ∀ν:ℕ,1≤ν→‖iteratedFDeriv ℝ ν (HierarchyVelocitySplitting.nonself q L N k i ε μ) x‖≤
        (512/cstar^2)*(16/cstar)^ν*(ν.factorial:ℝ)/
          (Scales.tau q L k*(Scales.d q L k)^(ν-1)):=by
  have hRadius:=observation_radius_le hq (Scales.L_pos_of_log_eight_le hL).le hc.le hMargin k
  have hBall:Metric.closedBall (b i) r⊆
      Metric.closedBall (Z+(Scales.R L k:Plane)) (2*δ*Scales.R L k):=
    Metric.closedBall_subset_closedBall' (by
      have hh:=Metric.mem_closedBall.mp hbi
      linarith only [hr,hRadius,hh])
  have hC:NonselfSpatialAllDerivatives.boundConstant (cstar/2)=512/cstar^2:=by
    dsimp only [NonselfSpatialAllDerivatives.boundConstant]
    field_simp
    ring
  have hB:NonselfSpatialAllDerivatives.analyticAllowance (cstar/2)=16/cstar:=by
    dsimp only [NonselfSpatialAllDerivatives.analyticAllowance]
    field_simp
    norm_num
  intro x hx
  have hGap:=active_gap hc (Scales.d_pos q L k) b (μ k) i hsep hLocal
    (Metric.closedBall_subset_closedBall hr hx)
  have hh (ν:ℕ) (hν:1≤ν):=NonselfSpatialAllDerivatives.all_orders hq hL hScale hδ hδmax
    (half_pos hc) (by linarith only [hc1]) hkN ε hε μ i Z x h1 hpos hmass hcarrier (hBall hx) hGap ν hν
  refine ⟨(hh 1 le_rfl).1,(hh 1 le_rfl).2.1,?_⟩
  intro ν hν
  simpa only [hC,hB] using (hh ν hν).2.2.2

theorem centroid_bounds {q L δ cstar r:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<cstar) (hc1:cstar≤1) (hMargin:Scales.h L*cstar/4≤δ)
    {k N:ℕ} (hkN:k≤N) (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (i:Fin 4) (Z:Plane)
    (h1:∀j≤N,∀l,Integrable (μ j l) volume)
    (hpos:∀j≤N,∀l,∀ᵐy ∂(volume:Measure Plane),0≤μ j l y)
    (hmass:∀j≤N,∀l,(∫y:Plane,μ j l y)=1)
    (hcarrier:∀j≤N,∀l,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j l y=0)
    (hbi:(∫y:Plane,μ k i y • y)∈
      Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k))
    (hsep:∀j∈Finset.univ.erase i,cstar*Scales.d q L k≤
      ‖(∫y:Plane,μ k i y • y)-(∫y:Plane,μ k j y • y)‖)
    (hLocal:∀j∈Finset.univ.erase i,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (∫z:Plane,μ k j z • z) (cstar*Scales.d q L k/32)→μ k j y=0)
    (hr:r≤cstar*Scales.d q L k/4):
    (∀j:Fin 4,Integrable (fun y:Plane=>μ k j y • y) volume) ∧
    ∀x∈Metric.closedBall (∫y:Plane,μ k i y • y) r,
      ContDiffAt ℝ (⊤:ℕ∞) (HierarchyVelocitySplitting.nonself q L N k i ε μ) x ∧
      ∀ν:ℕ,1≤ν→‖iteratedFDeriv ℝ ν (HierarchyVelocitySplitting.nonself q L N k i ε μ) x‖≤
        (512/cstar^2)*(16/cstar)^ν*(ν.factorial:ℝ)/
          (Scales.tau q L k*(Scales.d q L k)^(ν-1)):=by
  have hMoment (j:Fin 4):Integrable (fun y:Plane=>μ k j y • y) volume:=by
    let center:=Z+(Scales.R L k:Plane)
    let B:=‖center‖+δ*Scales.R L k
    apply ((h1 k hkN j).norm.const_mul B).mono'
      ((h1 k hkN j).aestronglyMeasurable.smul aestronglyMeasurable_id)
    filter_upwards [hcarrier k hkN j] with y hy
    change ‖μ k j y • y‖≤B*‖μ k j y‖
    by_cases hz:μ k j y=0
    · simp [hz]
    · have hyB:y∈Metric.closedBall center (δ*Scales.R L k):=by
        by_contra hn
        exact hz (hy hn)
      have hNorm:‖y‖≤B:=by
        have hh:=Metric.mem_closedBall.mp hyB
        rw [dist_eq_norm] at hh
        exact (norm_le_norm_sub_add y center).trans (by dsimp only [B];linarith only [hh])
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _)).trans_eq (mul_comm _ _)
  refine ⟨hMoment,?_⟩
  intro x hx
  exact (bounds_on_ball hq hL hScale hδ hδmax hc hc1 hMargin hkN ε hε μ
    (fun j=>∫y:Plane,μ k j y • y) i Z h1 hpos hmass hcarrier hbi hsep hLocal hr x hx).2

end EulerLean.Patch.NonselfCentroidBallSpatial
