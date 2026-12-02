import EulerLean.Scales.ReceiverComparisonMargins
import EulerLean.Scales.DeepNeutralTail
import EulerLean.Scales.ExteriorClockCosts

/-! The coefficient δₙ in (5.23), including the deep impulse before
multiplication by Bₙ. The schedule and every constant precede the level. -/
set_option autoImplicit false
noncomputable section
namespace EulerLean.Scales.ReceiverRemainderLedger
open Filter Set
open scoped Topology

def previous (q L:ℝ) : ℕ→ℝ
  | 0=>0
  | n+1=>timeRatio q L n

def terms (q L c Cevt:ℝ) (n:ℕ) : ℝ :=
  let p:=positionRatio q L n
  let A:=Cevt*(tau q L n*h L^beta q)
  let B:=Cevt*p^2
  let Q:=radialRatio L (n+1)^(2*nu q)
  let I:=radialRatio L n^(nu q-3)*Q
  (D q L n)^(-c)+timeRatio q L n+previous q L n+A+B+p^2+Q+I+
    (eta q L (n+1))^2+(eta q L n)^2/epsilon q L n

def deltaAt (q L c Cevt Cled:ℝ) (m:ℕ) (S:ℝ) (n:ℕ) : ℝ :=
  Cled*(1+S)^m*terms q L c Cevt n

theorem exterior_coefficients {q:ℝ} (hq:3≤q) (L Cevt:ℝ) (n:ℕ) :
    Cevt*(tau q L n*h L^beta q)=Cevt*h L^2*R L n^alpha q ∧
    Cevt*(positionRatio q L n)^2=Cevt*h L^2*R L n^(4*alpha q) := by
  constructor
  · rw [ExteriorClockCosts.gradient_instantaneous_clock_eq,Real.rpow_two];ring
  · rw [positionRatio_eq_rpow hq,mul_pow,←Real.rpow_natCast (R L n^(2*alpha q)) 2,
      ←Real.rpow_mul (R_pos L n).le]
    push_cast
    rw [show 2*alpha q*2=4*alpha q by ring]
    ring

theorem terms_nonneg {q L c Cevt:ℝ} (hL:0<L) (hc:0≤Cevt) (n:ℕ) : 0≤terms q L c Cevt n := by
  have ho:0≤previous q L n:=by
    cases n with
    | zero=>exact le_rfl
    | succ j=>exact (timeRatio_pos q L j).le
  dsimp only [terms]
  positivity [D_pos hL q n,timeRatio_pos q L n,tau_pos q L n,h_pos L,radialRatio_pos L n,radialRatio_pos L (n+1),epsilon_pos hL q n]

/-- The schedule's polynomial is absorbed by every positive power of the
actual distance. The same L applies to the entire infinite hierarchy. -/
theorem distance {q c tol:ℝ} (hq:3≤q) (hc:0<c) (htol:0<tol) (m:ℕ) :
    ∀ᶠ L:ℝ in atTop,∀n:ℕ,(1+ell q L n)^m*(D q L n)^(-c)≤tol := by
  obtain ⟨A,hA,hH⟩:=ReceiverComparisonMargins.horizon hq
  have hlim:Tendsto (fun x:ℝ=>(2*A)^m*(x^m*Real.exp (-c*x))) atTop (𝓝 0):=by
    simpa only [Real.rpow_natCast,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m:ℝ) c hc).const_mul ((2*A)^m)
  obtain ⟨V,hV⟩:=eventually_atTop.1 (hlim.eventually (gt_mem_nhds htol))
  filter_upwards [hH,EarlyReceiverClock.eventually_log_distance hq (max 1 V),
    eventually_ge_atTop (Real.log 8)] with L hH hd hL
  intro n
  let X:=Real.log (D q L n)
  have hx:1≤X:=(le_max_left ..).trans (hd n)
  have hε:0< D q L n:=D_pos (L_pos_of_log_eight_le hL) q n
  have hP:1+ell q L n≤(2*A)*X:=(hH n).trans (by
    change A*(1+X)≤(2*A)*X
    nlinarith only [mul_le_mul_of_nonneg_left hx hA.le])
  have hw:=pow_le_pow_left₀ (add_nonneg zero_le_one (ell_nonneg hq hL n)) hP m
  have hExp:(D q L n)^(-c)=Real.exp (-c*X):=by rw [Real.rpow_def_of_pos hε];congr 1;ring
  rw [hExp]
  rw [mul_pow] at hw
  exact (mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans
    ((mul_assoc ..).le.trans (hV X ((le_max_right ..).trans (hd n))).le)

private theorem terms_le {q L c Cevt:ℝ} (hq:3≤q) (hL:Real.log 8≤L) (hc:0≤Cevt) (n:ℕ) :
    terms q L c Cevt n≤(D q L n)^(-c)+3*timeRatio q L n+previous q L n+
      (Cevt+1)*(ReferenceBox.width q L n+(positionRatio q L n)^2+(eta q L n)^2/epsilon q L n) := by
  have hL₀:=L_pos_of_log_eight_le hL
  have hn:=Nat.cast_nonneg (α:=ℝ) n
  let Q:=radialRatio L (n+1)^(2*nu q)
  let I:=radialRatio L n^(nu q-3)*Q
  have hh:alpha q*(2*(n:ℝ)+1)≤2*(n:ℝ)+1:=mul_le_of_le_one_left (by positivity)
    ((alpha_le_one_div_twenty_eight hq).trans (by norm_num))
  have hr:timeRatio q L n=Real.exp (-L*(alpha q*(2*(n:ℝ)+1))):=by
    rw [timeRatio_eq_radialRatio_rpow,radialRatio_eq_exp,←Real.exp_mul]
    congr 1
    ring
  have hdec:=DeepNeutralTail.decay hq hL₀.le n
  have hQ:Q≤timeRatio q L n:=hdec.2.2.1.trans (hr ▸ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith only [hh,hn]) (neg_nonpos.mpr hL₀.le)))
  have hI:I≤timeRatio q L n:=hdec.2.2.2.trans (hr ▸ Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith only [hh,hn]) (neg_nonpos.mpr hL₀.le)))
  have hη:(eta q L (n+1))^2≤(eta q L n)^2:=by
    apply pow_le_pow_left₀ (eta_pos q L _).le
    rw [eta_eq_exp,eta_eq_exp,Real.exp_le_exp]
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hL₀.le)
    push_cast
    nlinarith only [alpha_pos hq,mul_nonneg (alpha_pos hq).le hn]
  let A:=tau q L n*h L^beta q
  let B:=(positionRatio q L n)^2
  let V:=(eta q L n)^2/epsilon q L n
  have hA:0≤A:=mul_nonneg (tau_pos q L n).le (Real.rpow_nonneg (h_pos L).le _)
  have hV:0≤V:=div_nonneg (sq_nonneg _) (epsilon_pos hL₀ q n).le
  let W:=ReferenceBox.width q L n+B+V
  have hW:A+B≤W:=by dsimp only [W,ReferenceBox.width,A];linarith only [hV,sq_nonneg (eta q L n)]
  have hSmall:B+(eta q L (n+1))^2+V≤W:=by
    dsimp only [W,ReferenceBox.width]
    linarith only [hA,hη]
  change (D q L n)^(-c)+timeRatio q L n+previous q L n+Cevt*A+Cevt*B+B+Q+I+(eta q L (n+1))^2+V≤
    (D q L n)^(-c)+3*timeRatio q L n+previous q L n+(Cevt+1)*W
  linarith only [hQ,hI,hSmall,mul_le_mul_of_nonneg_left hW hc]

theorem eventually_uniform {q c Cevt Cled Cs tol:ℝ} (hq:3≤q) (hc:0<c) (hev:0≤Cevt)
    (hl:0<Cled) (hs:0≤Cs) (htol:0<tol) (m:ℕ) : ∀ᶠ L:ℝ in atTop,∀n:ℕ,
    ∀S∈Icc (0:ℝ) (Cs*(1+ell q L n)),0≤deltaAt q L c Cevt Cled m S n ∧ deltaAt q L c Cevt Cled m S n≤tol := by
  let F:=Cled*(1+Cs)^m
  let u:=tol/(F*(Cevt+6))
  have hF:0<F:=by dsimp only [F];positivity
  have hu:0<u:=div_pos htol (by positivity)
  filter_upwards [distance hq hc hu m,ReceiverComparisonMargins.adjacent hq hu m,
    ReceiverComparisonMargins.comparison hq hu m,eventually_ge_atTop (Real.log 8)] with L hd hr hw hL
  intro n S hS
  let P:=(1+ell q L n)^m
  have he:=ell_nonneg hq hL n
  have hP:0≤P:=pow_nonneg (by linarith only [he]) _
  have hOuter:P*previous q L n≤u:=by
    cases n with
    | zero=>simpa only [previous,mul_zero] using hu.le
    | succ j=>exact hr j (j+1) le_rfl
  have hr':=hr n n (Nat.le_succ _)
  have hsum:P*terms q L c Cevt n≤(Cevt+6)*u:=by
    apply (mul_le_mul_of_nonneg_left (terms_le hq hL hev n) hP).trans
    calc
      _=P*(D q L n)^(-c)+3*(P*timeRatio q L n)+P*previous q L n+
          (Cevt+1)*(P*(ReferenceBox.width q L n+(positionRatio q L n)^2+(eta q L n)^2/epsilon q L n)):=by ring
      _≤(Cevt+6)*u:=by
        linarith only [hd n,hr',hOuter,mul_le_mul_of_nonneg_left (hw n) (by linarith only [hev]:0≤Cevt+1)]
  have hAge:1+S≤(1+Cs)*(1+ell q L n):=by linarith only [hS.2,he]
  have hPow:=pow_le_pow_left₀ (add_nonneg zero_le_one hS.1) hAge m
  rw [mul_pow] at hPow
  have hz:=terms_nonneg (q:=q) (c:=c) (L_pos_of_log_eight_le hL) hev n
  refine ⟨mul_nonneg (mul_nonneg hl.le (pow_nonneg (add_nonneg zero_le_one hS.1) _)) hz,?_⟩
  calc
    _≤(Cled*((1+Cs)^m*P))*terms q L c Cevt n:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hl.le) hz
    _=F*(P*terms q L c Cevt n):=by dsimp only [F];ring
    _≤F*((Cevt+6)*u):=mul_le_mul_of_nonneg_left hsum hF.le
    _=tol:=by dsimp only [u];field_simp [hF.ne',show Cevt+6≠0 by positivity]

theorem supremum_limit {q c Cevt Cled Cs:ℝ} (hq:3≤q) (hc:0<c) (hev:0≤Cevt) (hl:0<Cled)
    (hs:0≤Cs) (m:ℕ) :
    Tendsto (fun L:ℝ=>⨆n:ℕ,deltaAt q L c Cevt Cled m (Cs*(1+ell q L n)) n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro tol htol
  filter_upwards [eventually_uniform hq hc hev hl hs (half_pos htol) m,
    eventually_ge_atTop (Real.log 8)] with L paid hL
  let f:=fun n=>deltaAt q L c Cevt Cled m (Cs*(1+ell q L n)) n
  have hf (n:ℕ):0≤f n ∧ f n≤tol/2:=paid n _ ⟨mul_nonneg hs (add_nonneg zero_le_one (ell_nonneg hq hL n)),le_rfl⟩
  have hb:BddAbove (Set.range f):=⟨tol/2,by rintro _ ⟨n,rfl⟩;exact (hf n).2⟩
  have hsup:0≤⨆n:ℕ,f n:=(hf 0).1.trans (le_ciSup hb 0)
  change dist (⨆n:ℕ,f n) 0<tol
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hsup]
  exact (ciSup_le (fun n=>(hf n).2)).trans_lt (half_lt_self htol)

end EulerLean.Scales.ReceiverRemainderLedger
