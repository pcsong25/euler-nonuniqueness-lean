/-
The exact positive forcing correction z=g+L^-1 f, source PDF87.
Actual coefficient HasDerivAt certificates give z'=Lz+q+L^-1 f'.
The source frequency and its proved inverse are used literally; the
zero/first modes are handled by the genuine high-force condition.
The SAME corrected coefficients have true order1/order2 summability
before the two norm comparisons, with only an order1 force input.

This is the honest algebraic step used after actual contour/forcing jets
are discharged. It does not assume or prove a time-dependent contour
ODE, uniform deformation/lifespan, Duhamel estimate or exterior-change
bound. The preceding forcing modules derive the actual disk-force jets;
the dynamical application and uniform nonlinear absorption remain separate.
-/
import EulerLean.Patch.DiskExteriorForcingTime
import EulerLean.Patch.WienerDiskForcingIdentity

noncomputable section
namespace EulerLean.Patch.CircularForcingCorrection
open Set Filter CircularMultiplier WienerLogDifference WienerNormalRemainder WienerReciprocalDifference

def state (ε:ℝ) (g f:ℤ→ℂ):ℤ→ℂ:=g+inverse ε f

theorem hasDerivAt_inverse (ε:ℝ) {f:ℝ→ℤ→ℂ} {d:ℤ→ℂ} {t:ℝ}
    (hf:∀m,HasDerivAt (fun s=>f s m) (d m) t) (m:ℤ):
    HasDerivAt (fun s=>inverse ε (f s) m) (inverse ε d m) t := by
  by_cases hm:2≤|(m:ℝ)|
  · simpa only [inverse,if_pos hm] using (hf m).div_const (frequency ε m)
  · simpa only [inverse,if_neg hm] using hasDerivAt_const t (0:ℂ)

theorem hasDerivAt_state {ε:ℝ} (hε:ε^2=1) {g f:ℝ→ℤ→ℂ} {q d:ℤ→ℂ} {t:ℝ}
    (hg:∀m,HasDerivAt (fun s=>g s m) (diagonal ε (g t) m+q m+f t m) t)
    (hf:∀m,HasDerivAt (fun s=>f s m) (d m) t)
    (hlow:∀m:ℤ,|(m:ℝ)|<2→f t m=0) (m:ℤ):
    HasDerivAt (fun s=>state ε (g s) (f s) m)
      (diagonal ε (state ε (g t) (f t)) m+q m+inverse ε d m) t := by
  have hi:=congrFun (diagonal_inverse hε hlow) m
  have hh:=(hg m).add (hasDerivAt_inverse ε hf m)
  convert! hh using 1
  simp only [CircularMultiplier.diagonal,state,Pi.add_apply] at hi ⊢
  rw [mul_add,hi]
  ring

theorem weighted_bounds {ε ρ:ℝ} (hε:ε^2=1) (g f:ℤ→ℂ)
    (hg:Summable (fun m=>weight ρ 2 m*‖g m‖))
    (hf:Summable (fun m=>weight ρ 1 m*‖f m‖)):
    Summable (fun m=>weight ρ 1 m*‖state ε g f m‖) ∧
    Summable (fun m=>weight ρ 2 m*‖state ε g f m‖) ∧
    wienerNorm ρ 1 (state ε g f)+wienerNorm ρ 2 (state ε g f)≤
      wienerNorm ρ 1 g+wienerNorm ρ 2 g+4*wienerNorm ρ 1 f ∧
    wienerNorm ρ 1 g≤wienerNorm ρ 1 (state ε g f)+4*wienerNorm ρ 1 f ∧
    wienerNorm ρ 2 g≤wienerNorm ρ 2 (state ε g f)+4*wienerNorm ρ 1 f := by
  have hg1:=(summable_lower (k:=1) hg).1
  have hInv:=inverse_gain hε f hf
  have hZ1:=weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le) g (inverse ε f) hg1 hInv.1
  have hZ2:=weighted_add (weight ρ 2) (fun m=>(weight_pos ρ 2 m).le) g (inverse ε f) hg hInv.2.1
  have hNeg1:Summable (fun m=>weight ρ 1 m*‖(-inverse ε f) m‖):=by
    simpa only [Pi.neg_apply,norm_neg] using hInv.1
  have hNeg2:Summable (fun m=>weight ρ 2 m*‖(-inverse ε f) m‖):=by
    simpa only [Pi.neg_apply,norm_neg] using hInv.2.1
  have hR1:=weighted_add (weight ρ 1) (fun m=>(weight_pos ρ 1 m).le)
    (state ε g f) (-inverse ε f) hZ1.1 hNeg1
  have hR2:=weighted_add (weight ρ 2) (fun m=>(weight_pos ρ 2 m).le)
    (state ε g f) (-inverse ε f) hZ2.1 hNeg2
  have he:state ε g f+ -inverse ε f=g:=by funext m; simp only [state,Pi.add_apply,Pi.neg_apply,add_neg_cancel_right]
  rw [he] at hR1 hR2
  have hB1:wienerNorm ρ 1 (state ε g f)≤wienerNorm ρ 1 g+wienerNorm ρ 1 (inverse ε f):=hZ1.2
  have hB2:wienerNorm ρ 2 (state ε g f)≤wienerNorm ρ 2 g+wienerNorm ρ 2 (inverse ε f):=hZ2.2
  have hBR1:wienerNorm ρ 1 g≤wienerNorm ρ 1 (state ε g f)+wienerNorm ρ 1 (inverse ε f):=by
    simpa only [WienerLogSeries.coefficientNorm,wienerNorm,Pi.neg_apply,norm_neg] using hR1.2
  have hBR2:wienerNorm ρ 2 g≤wienerNorm ρ 2 (state ε g f)+wienerNorm ρ 2 (inverse ε f):=by
    simpa only [WienerLogSeries.coefficientNorm,wienerNorm,Pi.neg_apply,norm_neg] using hR2.2
  have hI1:0≤wienerNorm ρ 1 (inverse ε f):=tsum_nonneg (fun m=>mul_nonneg (weight_pos ρ 1 m).le (norm_nonneg _))
  have hI2:0≤wienerNorm ρ 2 (inverse ε f):=tsum_nonneg (fun m=>mul_nonneg (weight_pos ρ 2 m).le (norm_nonneg _))
  exact ⟨hZ1.1,hZ2.1,by linarith only [hB1,hB2,hInv.2.2],
    by linarith only [hBR1,hInv.2.2,hI2],by linarith only [hBR2,hInv.2.2,hI1]⟩

end EulerLean.Patch.CircularForcingCorrection
