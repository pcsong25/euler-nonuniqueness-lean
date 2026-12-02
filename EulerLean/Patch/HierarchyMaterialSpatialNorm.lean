import EulerLean.Patch.HierarchyMaterialFiniteRate

/-!
# Genuine spatial essential norms of the finite material integral

Source: PDF pages30--32, the material-integral estimate in(4.3).
The explicit measurable second-kernel operator gives a product-measurable
proxy. Positive ACTIVE source gaps identify each proxy row with the
ORIGINAL fderiv(fderiv K) row before passing to the observation ball.
No equality at the kernel pole is asserted. The actual canonical total
velocity's spatial measurability is derived from the component densities.

The actual geometric finite-rate bound then establishes MemLp-infinity
and a finite RAW extended essential norm BEFORE taking its real value.
The constant is(131072/c)*h^(2*beta-1), with the original inclusive cutoff,
all four signed components and the actual frozen observed velocity.
No material-time derivative, temporal measurability or joint space-time
smoothness follows from this current-slice theorem; those remain separate.
-/

noncomputable section
namespace EulerLean.Patch.HierarchyMaterialSpatialNorm
open Set MeasureTheory Euler KernelSecondOperator KernelSecondDifference
open scoped ENNReal

/-- A measurable integral proxy; physical equality is used only with a true pole gap. -/
def proxy (ω:Plane→ℝ) (b:Plane) (u:Plane→Plane) (x:Plane):Plane→L[ℝ]Plane:=
  ∫y:Plane,ω y • secondOperator (x-y) (b-u y)

theorem proxy_aestronglyMeasurable {ω:Plane→ℝ} {u:Plane→Plane} (b:Plane)
    (hω:AEStronglyMeasurable ω volume) (hu:AEStronglyMeasurable u volume):
    AEStronglyMeasurable (proxy ω b u) volume:=by
  have hωp:AEStronglyMeasurable (fun p:Plane×Plane=>ω p.2) (volume.prod volume):=
    hω.comp_snd
  have hup:AEStronglyMeasurable (fun p:Plane×Plane=>u p.2) (volume.prod volume):=
    hu.comp_snd
  have hA:AEStronglyMeasurable (fun p:Plane×Plane=>secondOperator (p.1-p.2))
      (volume.prod volume):=
    (measurable_secondOperator.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hApply:Continuous (fun p:(Plane→L[ℝ](Plane→L[ℝ]Plane))×Plane=>p.1 p.2):=
    continuous_fst.clm_apply continuous_snd
  have hm:AEStronglyMeasurable
      (fun p:Plane×Plane=>ω p.2 • secondOperator (p.1-p.2) (b-u p.2))
      (volume.prod volume):=
    hωp.smul (hApply.comp_aestronglyMeasurable
      (hA.prodMk (aestronglyMeasurable_const.sub hup)))
  exact hm.integral_prod_right'

/-- Active positive gaps permit the genuine off-pole derivative formula inside the integral. -/
theorem original_eq_proxy {ω:Plane→ℝ} {x b:Plane} {u:Plane→Plane} {d:ℝ}
    (hd:0<d) (hgap:∀ᵐy ∂(volume:Measure Plane),ω y≠0→d≤‖x-y‖):
    (∫y:Plane,ExteriorMaterialRate.materialDensity ω x b u y)=proxy ω b u x:=by
  apply integral_congr_ae
  filter_upwards [hgap] with y hy
  by_cases hω:ω y=0
  · ext v
    simp [ExteriorMaterialRate.materialDensity,hω]
  · rw [ExteriorMaterialRate.materialDensity,
      fderiv_fderiv_kernel (norm_pos_iff.mp (hd.trans_le (hy hω)))]

theorem rate_aestronglyMeasurable {q L δ:ℝ} (hL:Real.log 8≤L)
    (hδ:0≤δ) (hδmax:δ≤1/64) {n N:ℕ}
    (ε:Fin 4→ℝ) (μ:ℕ→Fin 4→Plane→ℝ) (b:Fin 4→Plane)
    (P:Finset (Fin 4)) (i:Fin 4) (Z:Plane)
    (hμ:∀k≤N,∀j,AEStronglyMeasurable (μ k j) volume)
    (hcarrier:∀k≤N,∀j,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k j y=0):
    AEStronglyMeasurable (HierarchyMaterialFiniteRate.rate q L N n ε μ b P i)
      ((volume:Measure Plane).restrict
        (Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))):=by
  let s:Finset ℕ:=(Finset.range (N+1)).erase n
  let u:=canonicalVelocity (HierarchyVelocitySplitting.density q L N ε μ)
  let F:=FrozenComponentVelocity.physical q L N n ε μ b P i
  have hDensity:AEStronglyMeasurable (HierarchyVelocitySplitting.density q L N ε μ) volume:=by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k hk
    apply Finset.aestronglyMeasurable_fun_sum
    intro l _
    exact aestronglyMeasurable_const.mul (hμ k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) l)
  have hu:AEStronglyMeasurable u volume:=aestronglyMeasurable_canonicalVelocity hDensity
  let W:Plane→Plane→L[ℝ]Plane:=fun x=>∑k∈s,∑l:Fin 4,
    proxy (fun y=>(Scales.Gamma q L k*ε l)*μ k l y) F u x
  have hW:AEStronglyMeasurable W volume:=by
    apply Finset.aestronglyMeasurable_fun_sum
    intro k hk
    apply Finset.aestronglyMeasurable_fun_sum
    intro l _
    exact proxy_aestronglyMeasurable F
      (aestronglyMeasurable_const.mul
        (hμ k (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)) l)) hu
  have he:∀x∈Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n),
      HierarchyMaterialFiniteRate.rate q L N n ε μ b P i x=W x:=by
    intro x hx
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro l _
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    have hell:0<max (Scales.R L n) (Scales.R L k):=
      (Scales.R_pos L n).trans_le (le_max_left _ _)
    have hg:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax
      (Finset.mem_erase.mp hk).1.symm Z x (Metric.ball_subset_closedBall hx) (hcarrier k hkN l)
    apply original_eq_proxy (half_pos hell)
    filter_upwards [hg] with y hy hω
    exact hy (fun hz=>hω (by rw [hz,mul_zero]))
  exact hW.restrict.congr ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono
    (fun x hx=>(he x hx).symm))

/-- All raw finiteness and membership conclusions precede the numerical real norm. -/
theorem essential_norm_bound {q L δ c:ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hsep:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    (hc:0<c) (hc1:c≤1) {n N:ℕ} (hnN:n≤N)
    (ε:Fin 4→ℝ) (hε:∀j,|ε j|=1) (μ:ℕ→Fin 4→Plane→ℝ)
    (b:Fin 4→Plane) (P:Finset (Fin 4)) (i:Fin 4) (Z:Plane)
    (h1:∀j≤N,∀a,MemLp (μ j a) 1 volume) (hTop:∀j≤N,∀a,MemLp (μ j a) ⊤ volume)
    (hpos:∀j≤N,∀a,∀ᵐy ∂(volume:Measure Plane),0≤μ j a y)
    (hmass:∀j≤N,∀a,(∫y:Plane,μ j a y)=1)
    (hcarrier:∀j≤N,∀a,∀ᵐy ∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L j:Plane)) (δ*Scales.R L j)→μ j a y=0)
    (hbi:b i∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))
    (hpoint:∀j∈P.erase i,c*Scales.d q L n≤‖b i-b j‖)
    (hpatch:∀j∈Finset.univ\P,∀ᵐy ∂(volume:Measure Plane),
      μ n j y≠0→c*Scales.d q L n≤‖b i-y‖)
    (hsame:∀k∈(Finset.range (N+1)).erase n,∀l:Fin 4,
      ∀ᵐy ∂(volume:Measure Plane),μ k l y≠0→
        ∀j∈Finset.univ.erase l,∀ᵐz ∂(volume:Measure Plane),μ k j z≠0→c*Scales.d q L k≤‖y-z‖):
    let S:=Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)
    let F:=HierarchyMaterialFiniteRate.rate q L N n ε μ b P i
    let C:=(131072/c)*Scales.h L^(2*Scales.beta q-1)
    AEStronglyMeasurable F ((volume:Measure Plane).restrict S) ∧
      MemLp F ⊤ ((volume:Measure Plane).restrict S) ∧
      eLpNorm F ⊤ ((volume:Measure Plane).restrict S)≤ENNReal.ofReal C ∧
      eLpNorm F ⊤ ((volume:Measure Plane).restrict S)<⊤ ∧
      (eLpNorm F ⊤ ((volume:Measure Plane).restrict S)).toReal≤C:=by
  dsimp only
  have hASM:=rate_aestronglyMeasurable (q:=q) (n:=n) hL hδ hδmax ε μ b P i Z
    (fun k hk l=>(h1 k hk l).aestronglyMeasurable) hcarrier
  have hbound:∀ᵐx ∂((volume:Measure Plane).restrict
      (Metric.ball (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n))),
      ‖HierarchyMaterialFiniteRate.rate q L N n ε μ b P i x‖≤
        (131072/c)*Scales.h L^(2*Scales.beta q-1):=by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (HierarchyMaterialFiniteRate.bound hq hL hsep hδ hδmax hc hc1 hnN ε hε μ b P i Z x
      h1 hTop hpos hmass hcarrier hbi (Metric.ball_subset_closedBall hx) hpoint hpatch hsame).2
  have hraw:=eLpNormEssSup_le_of_ae_bound hbound
  rw [←eLpNorm_exponent_top] at hraw
  have hfinite:=hraw.trans_lt ENNReal.ofReal_lt_top
  have hC:0≤(131072/c)*Scales.h L^(2*Scales.beta q-1):=
    mul_nonneg (div_nonneg (by norm_num) hc.le)
      (Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  exact ⟨hASM,memLp_top_of_bound hASM _ hbound,hraw,hfinite,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hraw).trans_eq (ENNReal.toReal_ofReal hC)⟩

end EulerLean.Patch.HierarchyMaterialSpatialNorm
