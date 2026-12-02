import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Uniform arithmetic coarsening of the actual outgoing pair rows

Source PDF42, (5.6). This scalar lemma chooses its explicit constant
from fixed ap>0,c>0,V>=0 BEFORE every time, gap, error, forcing and cap
query. Positive separation D>=c*(K+t) and K+t>=1 give the genuine
inverse-power bounds; v<=V*E and0<=E<=1 give v<=V.

The literal doubled comparison rows retain all coefficients before
monotonicity and finite-sum coefficient domination. The output has the
source cubic/quartic vector powers and quadratic/cubic midpoint powers.
This is arithmetic only: actual variance and remote cap production,
geometry, PDE norm inequalities and integrated growth are separate.
-/

set_option autoImplicit false
noncomputable section
namespace EulerLean.Vortex.SourceOutgoingPairScalarBounds
open scoped BigOperators

/-- A uniform constant depending only on the fixed annulus, gap factor
and variance coefficient, before every forcing/time/error query. -/
def comparisonConstant (ap c V:ℝ):ℝ:=1+∑i:Fin 9,
  ![384/c^3,1536/c^4,135168*V/c^4,4+2*V,2/ap^2+40/c^2,
    128/c^3,2048*V/ap^3,V+8,2] i

private theorem inverse_bound {c X D:ℝ} (hc:0<c) (hX:0<X) (hD:c*X≤D) (n:ℕ):
    (D^n)⁻¹≤(c^n)⁻¹*(X^n)⁻¹:=by
  have hp:=pow_le_pow_left₀ (mul_nonneg hc.le hX.le) hD n
  have hi:=inv_anti₀ (pow_pos (mul_pos hc hX) n) hp
  simpa only [mul_pow,mul_inv_rev,mul_comm] using hi

private theorem double_fraction (k D x:ℝ):2*((k/D)*x)=(2*k/D)*x:=by
  rw [←mul_assoc,←mul_div_assoc]

private theorem regroup_midpoint (P Q R X x y v A H:ℝ):
    2*(P*x+Q*y+(R+H/2)*v+A*(4*X+y))=
      2*(P*x)+2*(Q*y)+2*(R*v)+(H*v+8*A*X)+2*A*y:=by
  have hHalf:2*(H/2)=H:=by rw [mul_comm,div_mul_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
  have hHv:2*((H/2)*v)=H*v:=by rw [←mul_assoc,hHalf]
  have hAX:2*(A*(4*X))=8*A*X:=by
    calc
      _=((2:ℝ)*4)*(A*X):=by ac_rfl
      _=8*A*X:=by norm_num;exact (mul_assoc _ _ _).symm
  simp only [mul_add,add_mul,hHv,hAX]
  ac_rfl

private theorem regroup_five (a b c d e:ℝ):a+b+c+d+e=(a+c+d)+(b+e):=by ac_rfl

/-- ONE fixed constant before ALL time/forcing/error parameters. -/
theorem exists_constant (ap c V:ℝ) (hap:0<ap) (hc:0<c) (hV:0≤V):
    ∃C:ℝ,1≤C ∧ C=comparisonConstant ap c V ∧
    ∀{K t D E M x y v A H:ℝ},1≤K→0≤t→c*(K+t)≤D→
      0≤E→E≤1→0≤M→0≤x→0≤y→0≤v→0≤A→0≤H→v≤V*E→A≤M→H≤M→
      2*((192/D^3)*x+(768/D^4)*y+(67584/D^4)*v+2*A+H*v)≤
        C*(((K+t)^3)⁻¹*x+((K+t)^4)⁻¹*y+E*((K+t)^4)⁻¹+M*(1+x)) ∧
      2*((1/ap^2+20/D^2)*x+(64/D^3)*y+(1024/ap^3+H/2)*v+A*(4*(K+t)+y))≤
        C*(x+E+M*(K+t))+C*(((K+t)^3)⁻¹+M)*y:=by
  let b:Fin 9→ℝ:=![384/c^3,1536/c^4,135168*V/c^4,4+2*V,
    2/ap^2+40/c^2,128/c^3,2048*V/ap^3,V+8,2]
  let C:=comparisonConstant ap c V
  have hbn (i:Fin 9):0≤b i:=by fin_cases i <;> norm_num [b] <;> positivity
  have hSum:0≤∑i,b i:=Finset.sum_nonneg (fun i _=>hbn i)
  have hC:1≤C:=le_add_of_nonneg_right hSum
  have hCoeff (i:Fin 9):b i≤C:=
    (Finset.single_le_sum (fun j _=>hbn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (by norm_num:0≤(1:ℝ)))
  refine ⟨C,hC,rfl,?_⟩
  intro K t D E M x y v A H hK ht hD hE hEmax hM hx hy hv hA hH hvE hAM hHM
  let X:=K+t
  have hX1:1≤X:=hK.trans (le_add_of_nonneg_right ht)
  have hXp:0<X:=zero_lt_one.trans_le hX1
  have hDp:0<D:=(mul_pos hc hXp).trans_le hD
  have hCN:0≤C:=zero_le_one.trans hC
  have hInv (n:ℕ): (D^n)⁻¹≤(c^n)⁻¹*(X^n)⁻¹:=inverse_bound hc hXp hD n
  have hScaled (k:ℝ) (hk:0≤k) (n:ℕ):k/D^n≤(k/c^n)*(X^n)⁻¹:=by
    simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left (hInv n) hk
  have hInvX2:(X^2)⁻¹≤1:=by
    apply (inv_le_one₀ (pow_pos hXp 2)).mpr
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)) hX1 2
  have hInvD2:1/D^2≤1/c^2:=by
    calc
      _≤(1/c^2)*(X^2)⁻¹:=hScaled 1 (by norm_num) 2
      _≤(1/c^2)*1:=mul_le_mul_of_nonneg_left hInvX2 (by positivity)
      _=_:=mul_one _
  have hvV:v≤V:=hvE.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hEmax hV)
  have hVX:2*((192/D^3)*x)≤C*((X^3)⁻¹*x):=by
    rw [double_fraction]
    norm_num only [show (2:ℝ)*192=384 by norm_num]
    calc
      _≤((384/c^3)*(X^3)⁻¹)*x:=mul_le_mul_of_nonneg_right (hScaled 384 (by norm_num) 3) hx
      _≤(C*(X^3)⁻¹)*x:=by gcongr;exact hCoeff 0
      _=_:=mul_assoc _ _ _
  have hVY:2*((768/D^4)*y)≤C*((X^4)⁻¹*y):=by
    rw [double_fraction]
    norm_num only [show (2:ℝ)*768=1536 by norm_num]
    calc
      _≤((1536/c^4)*(X^4)⁻¹)*y:=mul_le_mul_of_nonneg_right (hScaled 1536 (by norm_num) 4) hy
      _≤(C*(X^4)⁻¹)*y:=by gcongr;exact hCoeff 1
      _=_:=mul_assoc _ _ _
  have hVV:2*((67584/D^4)*v)≤C*(E*(X^4)⁻¹):=by
    rw [double_fraction]
    norm_num only [show (2:ℝ)*67584=135168 by norm_num]
    calc
      _≤((135168/c^4)*(X^4)⁻¹)*(V*E):=by gcongr;exact hScaled 135168 (by norm_num) 4
      _=(135168*V/c^4)*(E*(X^4)⁻¹):=by simp only [div_eq_mul_inv];ac_rfl
      _≤C*(E*(X^4)⁻¹):=mul_le_mul_of_nonneg_right (hCoeff 2) (by positivity)
  have hRemote:2*(2*A+H*v)≤C*(M*(1+x)):=by
    calc
      _≤2*(2*M+M*V):=by gcongr
      _=(4+2*V)*M:=by simp only [mul_add,add_mul,←mul_assoc];norm_num;ac_rfl
      _≤C*M:=mul_le_mul_of_nonneg_right (hCoeff 3) hM
      _≤C*(M*(1+x)):=by
        apply mul_le_mul_of_nonneg_left _ hCN
        rw [mul_add,mul_one]
        exact le_add_of_nonneg_right (mul_nonneg hM hx)
  have hMX:2*((1/ap^2+20/D^2)*x)≤C*x:=by
    have hcoef:2*(1/ap^2+20/D^2)≤2/ap^2+40/c^2:=by
      calc
        _≤2*(1/ap^2+20*(1/c^2)):=by
          apply mul_le_mul_of_nonneg_left _ (by norm_num:0≤(2:ℝ))
          apply add_le_add le_rfl
          simpa only [one_div,div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hInvD2 (by norm_num:0≤(20:ℝ))
        _=_:=by simp only [mul_add,←mul_div_assoc];norm_num
    calc
      _=(2*(1/ap^2+20/D^2))*x:=(mul_assoc _ _ _).symm
      _≤(2/ap^2+40/c^2)*x:=mul_le_mul_of_nonneg_right hcoef hx
      _≤C*x:=mul_le_mul_of_nonneg_right (hCoeff 4) hx
  have hMY:2*((64/D^3)*y)≤C*((X^3)⁻¹*y):=by
    rw [double_fraction]
    norm_num only [show (2:ℝ)*64=128 by norm_num]
    calc
      _≤((128/c^3)*(X^3)⁻¹)*y:=mul_le_mul_of_nonneg_right (hScaled 128 (by norm_num) 3) hy
      _≤(C*(X^3)⁻¹)*y:=by gcongr;exact hCoeff 5
      _=_:=mul_assoc _ _ _
  have hME:2*((1024/ap^3)*v)≤C*E:=by
    rw [double_fraction]
    norm_num only [show (2:ℝ)*1024=2048 by norm_num]
    calc
      _≤(2048/ap^3)*(V*E):=mul_le_mul_of_nonneg_left hvE (by positivity)
      _=(2048*V/ap^3)*E:=by simp only [div_eq_mul_inv];ac_rfl
      _≤C*E:=mul_le_mul_of_nonneg_right (hCoeff 6) hE
  have hMF:H*v+8*A*X≤C*(M*X):=by
    calc
      _≤M*V+8*M*X:=by gcongr
      _≤(M*V)*X+8*M*X:=by
        exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hX1 (mul_nonneg hM hV)) le_rfl
      _=(V+8)*(M*X):=by rw [add_mul];ac_rfl
      _≤C*(M*X):=mul_le_mul_of_nonneg_right (hCoeff 7) (mul_nonneg hM hXp.le)
  have hMYF:2*A*y≤C*(M*y):=by
    calc
      _≤2*M*y:=by gcongr
      _=(2:ℝ)*(M*y):=mul_assoc _ _ _
      _≤C*(M*y):=mul_le_mul_of_nonneg_right (hCoeff 8) (mul_nonneg hM hy)
  constructor
  · change 2*((192/D^3)*x+(768/D^4)*y+(67584/D^4)*v+2*A+H*v)≤
      C*((X^3)⁻¹*x+(X^4)⁻¹*y+E*(X^4)⁻¹+M*(1+x))
    calc
      _=2*((192/D^3)*x)+2*((768/D^4)*y)+2*((67584/D^4)*v)+2*(2*A+H*v):=by
        simp only [mul_add];ac_rfl
      _≤C*((X^3)⁻¹*x)+C*((X^4)⁻¹*y)+C*(E*(X^4)⁻¹)+C*(M*(1+x)):=
        add_le_add (add_le_add (add_le_add hVX hVY) hVV) hRemote
      _=_:=by simp only [mul_add]
  · change 2*((1/ap^2+20/D^2)*x+(64/D^3)*y+(1024/ap^3+H/2)*v+A*(4*X+y))≤
      C*(x+E+M*X)+C*((X^3)⁻¹+M)*y
    calc
      _=2*((1/ap^2+20/D^2)*x)+2*((64/D^3)*y)+2*((1024/ap^3)*v)+(H*v+8*A*X)+2*A*y:=
        regroup_midpoint _ _ _ _ _ _ _ _ _

      _≤C*x+C*((X^3)⁻¹*y)+C*E+C*(M*X)+C*(M*y):=
        add_le_add (add_le_add (add_le_add (add_le_add hMX hMY) hME) hMF) hMYF
      _=(C*x+C*E+C*(M*X))+(C*((X^3)⁻¹*y)+C*(M*y)):=regroup_five _ _ _ _ _
      _=C*(x+E+M*X)+C*((X^3)⁻¹+M)*y:=by simp only [mul_add,add_mul,mul_assoc]

end EulerLean.Vortex.SourceOutgoingPairScalarBounds
