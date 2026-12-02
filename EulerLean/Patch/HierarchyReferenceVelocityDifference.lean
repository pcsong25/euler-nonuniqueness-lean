import EulerLean.Patch.HierarchyNormalizedSourceIdentificationC1
import EulerLean.Patch.SeparatedCanonicalDifference
import EulerLean.Patch.HierarchySharedVelocity
import EulerLean.Euler.ActiveTransportTransfer

/-!
# Actual hierarchy velocity relative to the SAME translation point

Source PDF p.34, the endpoint split before the quiet enclosing-disk
improvement. Genuine source gaps at BOTH observation endpoints precede
kernel integrability and the exact kernel-difference bound. No segment
through smaller configurations is assigned a gradient. All four signed
source tags and the removed observed configuration are retained.
The explicit universal coefficient136 is independent of q,L,n,N/history.
This selected-slice estimate proves no mean/reference ODE or nonexit.
-/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Patch.HierarchyReferenceVelocityDifference
open Set Filter MeasureTheory Euler
open scoped ENNReal

private theorem reference_gap {δ R : ℝ} (hR : 0<R) (hδ : δ≤1/64)
    (Z y : Plane) (hy : y∈Metric.closedBall (Z+(R:Plane)) (δ*R)) : R/2≤‖Z-y‖ := by
  have hh:=norm_sub_le_norm_sub_add_norm_sub (Z+(R:Plane)) y Z
  have hdist : ‖(Z+(R:Plane))-y‖≤δ*R:=by
    simpa only [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] using hy
  have hnorm : ‖(Z+(R:Plane))-Z‖=R:=by
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg hR.le]
  rw [hnorm,norm_sub_rev y Z] at hh
  have hd:=mul_le_mul_of_nonneg_right hδ hR.le
  linarith only [hh,hdist,hd,hR]

private theorem norm_at_reference {μ : Plane→ℝ} (hμ : Integrable μ volume)
    (hpos : ∀ᵐy∂(volume:Measure Plane),0≤μ y) (hmass : (∫y:Plane,μ y)=1)
    {R : ℝ} (hR : 0<R) (Z:Plane)
    (hgap : ∀ᵐy∂(volume:Measure Plane),μ y≠0→R/2≤‖Z-y‖) :
    Integrable (fun y:Plane=>μ y • kernel (Z-y)) volume ∧
      ‖canonicalVelocity μ Z‖≤2/R := by
  have hI:=(HierarchyExteriorGradient.canonical_gradient_bound hμ hpos hmass (half_pos hR) hgap).1
  have hb : ∀ᵐy∂(volume:Measure Plane),‖μ y • kernel (Z-y)‖≤(2/R)*μ y:=by
    filter_upwards [hpos,hgap] with y hy hg
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy,norm_kernel]
    by_cases hz:μ y=0
    · simp only [hz,zero_mul,mul_zero,le_refl]
    · have hn : 0<‖Z-y‖:=(half_pos hR).trans_le (hg hz)
      have hh:=((inv_le_inv₀ hn (half_pos hR)).mpr (hg hz))
      have he : (R/2)⁻¹=2/R:=by field_simp
      rw [he] at hh
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh hy
  refine ⟨hI,?_⟩
  change ‖∫y:Plane,μ y • kernel (Z-y)‖≤_
  have hh:=norm_integral_le_of_norm_le ((hμ.const_mul (2/R))) hb
  simpa only [integral_const_mul,hmass,mul_one] using hh

/-- All endpoint rows are genuine before the finite endpoint decomposition. -/
theorem current_bound {q L δ : ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    (μ:ℕ→Fin 4→Plane→ℝ) (Z x:Plane)
    (hμ:∀k≤N,∀i,Integrable (μ k i) volume)
    (hpos:∀k≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ k i y)
    (hmass:∀k≤N,∀i,(∫y:Plane,μ k i y)=1)
    (hcarrier:∀k≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)) :
    (∀k≤N,∀i,Integrable (fun y:Plane=>μ k i y • kernel (Z-y)) volume) ∧
    (∀k∈(Finset.range (N+1)).erase n,∀i,
      Integrable (fun y:Plane=>μ k i y • kernel (x-y)) volume) ∧
    ‖HierarchyExteriorFiniteGradient.field q L N n ε μ x-
      HierarchyVelocitySplitting.total q L N ε μ Z‖≤136*Scales.h L^Scales.beta q*Scales.R L n := by
  let J:Finset ℕ:=(Finset.range (N+1)).erase n
  let M:ℝ:=Scales.h L^Scales.beta q
  have hM:0≤M:=(Real.rpow_pos_of_pos (Scales.h_pos L) _).le
  have hZgap (k:ℕ) (hk:k≤N) (i:Fin 4) :
      ∀ᵐy∂(volume:Measure Plane),μ k i y≠0→Scales.R L k/2≤‖Z-y‖:=by
    filter_upwards [hcarrier k hk i] with y hy hn
    exact reference_gap (Scales.R_pos L k) hδmax Z y (by_contra fun ho=>hn (hy ho))
  have hZ (k:ℕ) (hk:k≤N) (i:Fin 4):=
    norm_at_reference (hμ k hk i) (hpos k hk i) (hmass k hk i) (Scales.R_pos L k) Z (hZgap k hk i)
  have hSource (k:ℕ) (hk:k∈J) (i:Fin 4):=by
    have hkN:k≤N:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_erase.mp hk).2)
    have hg:=StoppedHierarchySeparation.active_source_gap hL hδ hδmax
      (Finset.mem_erase.mp hk).1.symm Z x hx (hcarrier k hkN i)
    have hp:0<max (Scales.R L n) (Scales.R L k):=(Scales.R_pos L n).trans_le (le_max_left _ _)
    exact SeparatedCanonicalDifference.bound (hμ k hkN i) (hpos k hkN i) (hmass k hkN i)
      (half_pos hp) (half_pos (Scales.R_pos L k)) hg (hZgap k hkN i)
  have hSum : (∑k∈J,Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k)*Scales.R L k))≤4*M:=by
    calc
      _≤∑k∈J,Scales.Gamma q L k/(Scales.R L k)^2:=by
        apply Finset.sum_le_sum
        intro k hk
        apply div_le_div_of_nonneg_left (Scales.Gamma_pos q L k).le (sq_pos_of_pos (Scales.R_pos L k))
        simpa only [pow_two] using mul_le_mul_of_nonneg_right (le_max_right (Scales.R L n) _) (Scales.R_pos L k).le
      _≤∑k∈Finset.range (N+1),Scales.Gamma q L k/(Scales.R L k)^2:=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun k _ _=>div_nonneg (Scales.Gamma_pos q L k).le (sq_nonneg _))
      _≤4*M:=by
        simpa only [Finset.range_zero,Finset.sum_empty,add_zero,M] using
          Scales.ExteriorHierarchySums.gradient_mass_sum_le hq hL hScale (N+1) 0
  have hRemote : ‖HierarchyExteriorFiniteGradient.field q L N n ε μ x-
      HierarchyExteriorFiniteGradient.field q L N n ε μ Z‖≤64*M*‖x-Z‖:=by
    have he : HierarchyExteriorFiniteGradient.field q L N n ε μ x-
        HierarchyExteriorFiniteGradient.field q L N n ε μ Z=
        ∑k∈J,∑i:Fin 4,(Scales.Gamma q L k*ε i) •
          (canonicalVelocity (μ k i) x-canonicalVelocity (μ k i) Z):=by
      simp only [HierarchyExteriorFiniteGradient.field,J,smul_sub,Finset.sum_sub_distrib]
    rw [he]
    have hTerm (k:ℕ) (hk:k∈J) (i:Fin 4) :
        ‖(Scales.Gamma q L k*ε i) • (canonicalVelocity (μ k i) x-canonicalVelocity (μ k i) Z)‖≤
          4*‖x-Z‖*(Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k)*Scales.R L k)):=by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L k),hε i,mul_one]
      have hh:=mul_le_mul_of_nonneg_left (hSource k hk i).2.2.2.2 (Scales.Gamma_pos q L k).le
      convert hh using 1 <;> first | rfl | ring
    calc
      _≤∑k∈J,∑i:Fin 4,‖(Scales.Gamma q L k*ε i) •
          (canonicalVelocity (μ k i) x-canonicalVelocity (μ k i) Z)‖:=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _=>norm_sum_le _ _))
      _≤∑k∈J,∑i:Fin 4,4*‖x-Z‖*(Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k)*Scales.R L k)):=
        Finset.sum_le_sum (fun k hk=>Finset.sum_le_sum (fun i _=>hTerm k hk i))
      _=16*‖x-Z‖*∑k∈J,Scales.Gamma q L k/(max (Scales.R L n) (Scales.R L k)*Scales.R L k):=by
        norm_num only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _≤16*‖x-Z‖*(4*M):=mul_le_mul_of_nonneg_left hSum (by positivity)
      _=64*M*‖x-Z‖:=by ring
  have hOwn : ‖HierarchyVelocitySplitting.configuration q L ε μ n Z‖≤8*M*Scales.R L n:=by
    have hTerm (i:Fin 4) : ‖(Scales.Gamma q L n*ε i) • canonicalVelocity (μ n i) Z‖≤
        Scales.Gamma q L n*(2/Scales.R L n):=by
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (Scales.Gamma_pos q L n),hε i,mul_one]
      exact mul_le_mul_of_nonneg_left (hZ n hnN i).2 (Scales.Gamma_pos q L n).le
    have hPower : Scales.Gamma q L n/(Scales.R L n)^2≤M:=by
      rw [Scales.ExteriorHierarchySums.Gamma_div_radius_pow]
      simpa only [Nat.cast_ofNat,mul_one,M] using mul_le_mul_of_nonneg_left
        (Scales.ExteriorHierarchySums.radius_power_le_one (Scales.L_pos_of_log_eight_le hL).le
          (sub_pos.mpr (Scales.two_lt_nu hq)).le n) hM
    have hR:=Scales.R_pos L n
    have hGR : Scales.Gamma q L n/Scales.R L n≤M*Scales.R L n:=by
      have hh:=(div_le_iff₀ (sq_pos_of_pos hR)).mp hPower
      exact (div_le_iff₀ hR).mpr (by nlinarith only [hh])
    calc
      _≤∑i:Fin 4,‖(Scales.Gamma q L n*ε i) • canonicalVelocity (μ n i) Z‖:=norm_sum_le _ _
      _≤∑i:Fin 4,Scales.Gamma q L n*(2/Scales.R L n):=Finset.sum_le_sum (fun i _=>hTerm i)
      _=8*(Scales.Gamma q L n/Scales.R L n):=by norm_num;ring
      _≤8*(M*Scales.R L n):=mul_le_mul_of_nonneg_left hGR (by norm_num)
      _=8*M*Scales.R L n:=by ring
  have hxZ : ‖x-Z‖≤2*Scales.R L n:=by
    have hh:=norm_sub_le_norm_sub_add_norm_sub x (Z+(Scales.R L n:Plane)) Z
    have hx':‖x-(Z+(Scales.R L n:Plane))‖≤2*δ*Scales.R L n:=by
      simpa only [Metric.mem_closedBall,dist_eq_norm] using hx
    have he:‖(Z+(Scales.R L n:Plane))-Z‖=Scales.R L n:=by
      rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (Scales.R_pos L n).le]
    rw [he] at hh
    have hd:=mul_le_mul_of_nonneg_right hδmax (Scales.R_pos L n).le
    have hr:=Scales.R_pos L n
    linarith only [hh,hx',hd,hr]
  refine ⟨fun k hk i=>(hZ k hk i).1,fun k hk i=>(hSource k hk i).1,?_⟩
  rw [HierarchyVelocitySplitting.total_split q L hnN]
  have hh:=norm_sub_le (HierarchyExteriorFiniteGradient.field q L N n ε μ x-
    HierarchyExteriorFiniteGradient.field q L N n ε μ Z) (HierarchyVelocitySplitting.configuration q L ε μ n Z)
  have he : HierarchyExteriorFiniteGradient.field q L N n ε μ x-
      (HierarchyExteriorFiniteGradient.field q L N n ε μ Z+HierarchyVelocitySplitting.configuration q L ε μ n Z)=
      (HierarchyExteriorFiniteGradient.field q L N n ε μ x-
        HierarchyExteriorFiniteGradient.field q L N n ε μ Z)-HierarchyVelocitySplitting.configuration q L ε μ n Z:=by abel
  rw [he]
  have hR:=mul_le_mul_of_nonneg_left hxZ (show 0≤64*M by positivity)
  change _≤136*M*Scales.R L n
  nlinarith only [hh,hRemote,hOwn,hR]

/-- Original initial partition and SAME canonical flow discharge every current certificate. -/
theorem transported_bound {T q L δ : ℝ} (hq:3≤q) (hL:Real.log 8≤L)
    (hScale:Real.log 2≤3*Scales.alpha q*L) (hδ:0≤δ) (hδmax:δ≤1/64)
    {n N:ℕ} (hnN:n≤N) (ε:Fin 4→ℝ) (hε:∀i,|ε i|=1)
    {Ω:ℝ→Plane→ℝ} {Ω₀:Plane→ℝ} {X Y:ℝ→Plane→Plane}
    (hflow:Flow.IsInvertibleRegularLagrangianFlowOn T (fun t=>canonicalVelocity (Ω t)) X Y)
    (hΩtr:Flow.ExactTransportOn T Ω Ω₀ X)
    (μ:ℕ→Fin 4→ℝ→Plane→ℝ) (μ₀:ℕ→Fin 4→Plane→ℝ)
    (htr:∀k≤N,∀i,Flow.ExactTransportOn T (μ k i) (μ₀ k i) X)
    (hInit:Ω₀=ᵐ[volume]HierarchyVelocitySplitting.density q L N ε μ₀)
    (h1:∀k≤N,∀i,MemLp (μ₀ k i) 1 volume)
    (hTop:∀k≤N,∀i,MemLp (μ₀ k i) ⊤ volume)
    (hpos:∀k≤N,∀i,∀ᵐy∂(volume:Measure Plane),0≤μ₀ k i y)
    (hmass:∀k≤N,∀i,(∫y:Plane,μ₀ k i y)=1)
    (t:ℝ) (ht:t∈Icc (0:ℝ) T) (Z x:Plane)
    (hcarrier:∀k≤N,∀i,∀ᵐy∂(volume:Measure Plane),
      y∉Metric.closedBall (Z+(Scales.R L k:Plane)) (δ*Scales.R L k)→μ k i t y=0)
    (hx:x∈Metric.closedBall (Z+(Scales.R L n:Plane)) (2*δ*Scales.R L n)) :
    (∀k≤N,∀i,Integrable (fun y:Plane=>μ k i t y • kernel (Z-y)) volume) ∧
    (∀k∈(Finset.range (N+1)).erase n,∀i,
      Integrable (fun y:Plane=>μ k i t y • kernel (x-y)) volume) ∧
    ‖ClusterVarianceDynamics.exteriorField (fun i=>Scales.Gamma q L n*ε i) (μ n)
      (fun s=>canonicalVelocity (Ω s)) t x-canonicalVelocity (Ω t) Z‖≤
      136*Scales.h L^Scales.beta q*Scales.R L n := by
  have hp (k:ℕ) (hk:k≤N) (i:Fin 4):=
    ActiveTransportTransfer.properties_of_original_transport (hflow.inverse_at t ht)
      (htr k hk i t ht) (memLp_one_iff_integrable.mp (h1 k hk i)) (hpos k hk i)
  have hCurrent1 (i:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
    hflow (htr n hnN i) (h1 n hnN i) t ht).1
  have hCurrentTop (i:Fin 4):=(Flow.RegularFlowStrongTransport.memLp_and_eLpNorm_at
    hflow (htr n hnN i) (hTop n hnN i) t ht).1
  have hB:=current_bound hq hL hScale hδ hδmax hnN ε hε (fun k i=>μ k i t) Z x
    (fun k hk i=>(hp k hk i).1) (fun k hk i=>(hp k hk i).2.1)
    (fun k hk i=>(hp k hk i).2.2.trans (hmass k hk i)) hcarrier hx
  have hX:=HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN ε
    hflow hΩtr μ μ₀ htr hInit h1 hTop t ht x
  have hZ:=HierarchyNormalizedSourceIdentificationC1.physical_exterior q L hnN ε
    hflow hΩtr μ μ₀ htr hInit h1 hTop t ht Z
  have hCluster:=ClusterImpulse.canonical_vorticity (fun i=>Scales.Gamma q L n*ε i)
    (fun i=>μ n i t) hCurrent1 hCurrentTop Z
  have hTotal : canonicalVelocity (Ω t) Z=HierarchyVelocitySplitting.total q L N ε (fun k i=>μ k i t) Z:=by
    rw [HierarchyVelocitySplitting.total_split q L hnN]
    have hh:=hZ.2.2
    change canonicalVelocity (Ω t) Z-
      canonicalVelocity (ClusterEnergy.vorticity (fun i=>Scales.Gamma q L n*ε i) (fun i=>μ n i t)) Z=_ at hh
    rw [hCluster] at hh
    exact sub_eq_iff_eq_add.mp hh
  refine ⟨hB.1,hB.2.1,?_⟩
  rw [hX.2.2,hTotal]
  exact hB.2.2

end EulerLean.Patch.HierarchyReferenceVelocityDifference
