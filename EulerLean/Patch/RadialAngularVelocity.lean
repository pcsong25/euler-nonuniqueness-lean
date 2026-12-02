/-
The actual angular boundary velocity is <Je,W(R e)>/R. Genuine bounds
and a Lipschitz estimate for the positive radial profile, together with
the actual spatial Osgood modulus of W, imply a scalar Osgood modulus.
The circle and contour Lipschitz bounds are proved by the true circle
jet and the mean value theorem. No angular velocity modulus, angular
trajectory, boundary correspondence or transport is assumed as a result.
The analytic chart supplies the profile hypotheses separately.
-/
import EulerLean.Patch.RadialBoundaryCharacteristics
import EulerLean.Patch.AngularOsgoodCharacteristics

noncomputable section
namespace EulerLean.Patch.RadialAngularVelocity
open Set Euler RadialNormalProjection
open scoped Topology

def velocity (R : ℝ→ℝ) (W : Plane→Plane) (θ : ℝ) : ℝ :=
  inner ℝ (perp (kernelCircle 1 θ)) (W (R θ • kernelCircle 1 θ))/R θ

theorem circle_lipschitz (a b : ℝ) : ‖kernelCircle 1 a-kernelCircle 1 b‖≤|a-b| := by
  have hc : LipschitzWith 1 (kernelCircle 1) := lipschitzWith_of_nnnorm_deriv_le
    (fun θ=>(hasDerivAt_kernelCircle 1 θ).differentiableAt) (fun θ=>by
      rw [(hasDerivAt_kernelCircle 1 θ).deriv]
      exact_mod_cast (show ‖perp (kernelCircle 1 θ)‖≤(1:ℝ) by simp only [norm_perp,norm_kernelCircle_eq_abs,abs_one,le_refl]))
  simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_one,one_mul] using hc.dist_le_mul a b

theorem contour_lipschitz {R : ℝ→ℝ} (hR : ∀θ,|R θ|≤2)
    (hLip : ∀a b,|R a-R b|≤|a-b|) (a b : ℝ) :
    ‖R a • kernelCircle 1 a-R b • kernelCircle 1 b‖≤3*|a-b| := by
  have he : R a • kernelCircle 1 a-R b • kernelCircle 1 b=
      R a • (kernelCircle 1 a-kernelCircle 1 b)+(R a-R b) • kernelCircle 1 b := by module
  rw [he]
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,norm_kernelCircle_eq_abs,abs_one,mul_one]
  have h1 := mul_le_mul (hR a) (circle_lipschitz a b) (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  linarith [hLip a b]

theorem speed {R : ℝ→ℝ} {W : Plane→Plane} {U : ℝ}
    (hR : ∀θ,(1:ℝ)/2≤R θ) (hW : ∀z,‖W z‖≤U) (θ : ℝ) :
    |velocity R W θ|≤2*U := by
  have hRa : 0<R θ := lt_of_lt_of_le (by norm_num) (hR θ)
  have hN : |inner ℝ (perp (kernelCircle 1 θ)) (W (R θ • kernelCircle 1 θ))|≤U := by
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [norm_perp,norm_kernelCircle_eq_abs,abs_one,one_mul] using hW _)
  have hU : 0≤U := (norm_nonneg (W 0)).trans (hW 0)
  rw [velocity,abs_div,abs_of_pos hRa]
  apply (div_le_iff₀ hRa).mpr
  nlinarith [hR θ]

theorem modulus {R : ℝ→ℝ} {W : Plane→Plane} {U A C : ℝ}
    (hA : 0<A) (hC : 0≤C)
    (hRlo : ∀θ,(1:ℝ)/2≤R θ) (hRhi : ∀θ,R θ≤2)
    (hLip : ∀a b,|R a-R b|≤|a-b|)
    (hW : ∀z,‖W z‖≤U)
    (hMod : ∀x y,‖x-y‖≤3*A→‖W x-W y‖≤C*Osgood.osgoodModulus (3*A) ‖x-y‖)
    (a b : ℝ) (hab : |a-b|≤A) :
    |velocity R W a-velocity R W b|≤6*(U+C)*Osgood.osgoodModulus A |a-b| := by
  let d := |a-b|
  let φ := Osgood.osgoodModulus A d
  let x := R a • kernelCircle 1 a
  let y := R b • kernelCircle 1 b
  let N := fun θ=>inner ℝ (perp (kernelCircle 1 θ)) (W (R θ • kernelCircle 1 θ))
  have hd : 0≤d := abs_nonneg _
  have hU : 0≤U := (norm_nonneg (W 0)).trans (hW 0)
  have hRa : 0<R a := lt_of_lt_of_le (by norm_num) (hRlo a)
  have hRb : 0<R b := lt_of_lt_of_le (by norm_num) (hRlo b)
  have hRabs : ∀θ,|R θ|≤2 := fun θ=>by rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (hRlo θ))];exact hRhi θ
  have hxy : ‖x-y‖≤3*d := contour_lipschitz hRabs hLip a b
  have hφ : d≤φ := Osgood.le_osgoodModulus hd hab
  have hφ0 : 0≤φ := hd.trans hφ
  have hscale : Osgood.osgoodModulus (3*A) (3*d)=3*φ := by
    have he : (3*A)/(3*d)=A/d := mul_div_mul_left A d (by norm_num : (3:ℝ)≠0)
    simp only [Osgood.osgoodModulus,he,φ]
    ring
  have hwm : ‖W x-W y‖≤3*C*φ := by
    have hh := hMod x y (hxy.trans (mul_le_mul_of_nonneg_left hab (by norm_num)))
    have hm := Osgood.monotoneOn_osgoodModulus (by positivity : 0<3*A)
      (show ‖x-y‖∈Icc (0:ℝ) (3*A) from ⟨norm_nonneg _,hxy.trans (by nlinarith)⟩)
      (show 3*d∈Icc (0:ℝ) (3*A) from ⟨by positivity,by nlinarith⟩) hxy
    exact hh.trans ((mul_le_mul_of_nonneg_left hm hC).trans_eq (by rw [hscale];ring))
  have hNb : |N b|≤U := (abs_real_inner_le_norm _ _).trans (by
    simpa only [norm_perp,norm_kernelCircle_eq_abs,abs_one,one_mul] using hW y)
  have hNd : |N a-N b|≤U*d+3*C*φ := by
    have he : N a-N b=inner ℝ (perp (kernelCircle 1 a)) (W x-W y)+
        inner ℝ (perp (kernelCircle 1 a-kernelCircle 1 b)) (W y) := by
      have hp : perp (kernelCircle 1 a-kernelCircle 1 b)=perp (kernelCircle 1 a)-perp (kernelCircle 1 b) := by
        simp only [perp,mul_sub]
      simp only [N,x,y,inner_sub_right]
      rw [hp,inner_sub_left]
      ring
    rw [he]
    apply (abs_add_le _ _).trans
    have h1 : |inner ℝ (perp (kernelCircle 1 a)) (W x-W y)|≤3*C*φ :=
      (abs_real_inner_le_norm _ _).trans (by simpa only [norm_perp,norm_kernelCircle_eq_abs,abs_one,one_mul] using hwm)
    have h2 : |inner ℝ (perp (kernelCircle 1 a-kernelCircle 1 b)) (W y)|≤U*d := by
      apply (abs_real_inner_le_norm _ _).trans
      rw [norm_perp]
      exact (mul_le_mul (circle_lipschitz a b) (hW y) (norm_nonneg _) hd).trans_eq (mul_comm _ _)
    linarith
  have he : velocity R W a-velocity R W b=(N a-N b)/R a+N b*(R b-R a)/(R a*R b) := by
    dsimp only [velocity,N]
    field_simp
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  have h1 : |(N a-N b)/R a|≤2*(U*d+3*C*φ) := by
    rw [abs_div,abs_of_pos hRa]
    apply (div_le_iff₀ hRa).mpr
    nlinarith [hRlo a,mul_nonneg hU hd,mul_nonneg hC hφ0]
  have h2 : |N b*(R b-R a)/(R a*R b)|≤4*U*d := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos hRa,abs_of_pos hRb]
    apply (div_le_iff₀ (mul_pos hRa hRb)).mpr
    have hn : |N b| * |R b-R a|≤U*d := by
      simpa only [abs_sub_comm,d] using mul_le_mul hNb (hLip a b) (abs_nonneg _) hU
    have hden : (1:ℝ)/4≤R a*R b := by nlinarith [hRlo a,hRlo b]
    nlinarith [mul_nonneg hU hd]
  have hUf : U*d≤U*φ := mul_le_mul_of_nonneg_left hφ hU
  change _ ≤ 6*(U+C)*φ
  nlinarith


theorem continuousOn_velocity {T : ℝ} {R : ℝ→ℝ→ℝ} {W : ℝ→Plane→Plane}
    (hR : ContinuousOn (Function.uncurry R) (Icc 0 T ×ˢ univ))
    (hW : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ univ))
    (hne : ∀t∈Icc (0:ℝ) T,∀θ,R t θ≠0) :
    ContinuousOn (fun p:ℝ×ℝ=>velocity (R p.1) (W p.1) p.2) (Icc 0 T ×ˢ univ) := by
  have he : Continuous (fun p:ℝ×ℝ=>kernelCircle 1 p.2) :=
    (continuous_kernelCircle 1).comp continuous_snd
  have hγ := hR.smul he.continuousOn
  have hc := hW.comp (continuous_fst.continuousOn.prodMk hγ) (fun p hp=>⟨hp.1,mem_univ _⟩)
  have hp : Continuous (fun p:ℝ×ℝ=>perp (kernelCircle 1 p.2)) := by
    exact continuous_const.mul he
  exact (hp.continuousOn.inner hc).div hR (fun p hp=>hne p.1 hp.1 p.2)

end EulerLean.Patch.RadialAngularVelocity
