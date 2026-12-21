import TiltedSphere.Analysis.Averages

/-! Control the oscillation of cap averages by the Poisson source. Obtain a Hölder representative of the minimizer and a Hölder bound for its source. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory

variable {d : ℕ}

lemma cap_poly (hd : 0 < d) (n : ℕ) : capScale d n ≤ ((n:ℝ)+1)^d := by
  induction n with
  | zero => simp [capScale]
  | succ n ih =>
    rw [capScale]
    push_cast
    have p : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have t : 0 < (d:ℝ) := by linarith
    have b : ((n:ℝ)+d)/(n+d/2) ≤ (1+1/((n:ℝ)+1))^d := by
      apply le_trans _ (one_add_mul_le_pow (by linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity]) d)
      field_simp
      nlinarith
    rw [mul_div_assoc]
    apply (mul_le_mul ih b (by positivity) (by positivity)).trans
    rw [← mul_pow]
    exact le_of_eq (by congr 1; field_simp)

lemma log_split {s T : ℝ} (p : 0 ≤ s) (t : 1 ≤ T) :
    |s*Real.log s| ≤ 1 + Real.log T * s + s^2/T := by
  have tp : 0 < T := by linarith
  rcases p.eq_or_lt with rfl|p
  · simp
  have a := Real.log_le_self (div_nonneg p.le tp.le)
  rw [Real.log_div p.ne' tp.ne'] at a
  have b := Real.log_le_self (inv_nonneg.mpr p.le)
  rw [Real.log_inv] at b
  have c := mul_le_mul_of_nonneg_left a p.le
  rw [← mul_div_assoc,← sq] at c
  have e := mul_le_mul_of_nonneg_left b p.le
  rw [mul_inv_cancel₀ p.ne'] at e
  apply abs_le.mpr
  constructor
  · linarith [mul_nonneg (Real.log_nonneg t) p.le,div_nonneg (sq_nonneg s) tp.le]
  · linarith

lemma source_size {k : ℝ} (v : SobolevPair d) (x : unitSphere d) (u : unitSphere d → ℝ) (p : 0 ≤ u x)
    {T : ℝ} (t : 1 ≤ T) {P : ℝ} (b : ‖potential k (functional k v) x‖ ≤ P) :
    ‖source k v u x‖ ≤ d + ((d:ℝ)*Real.log T + P)*u x + d/T*(u x)^2 := by
  unfold source
  rw [norm_neg]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul (potential _ _ _),Real.norm_of_nonneg p,Real.norm_natCast, Real.norm_eq_abs (u x * _)]
  have l := mul_le_mul_of_nonneg_left (log_split p t) (Nat.cast_nonneg (α:=ℝ) d)
  have e : (d:ℝ)/T*(u x)^2 = d*((u x)^2/T) := by ring
  linarith [mul_le_mul_of_nonneg_right b p]

lemma avg_source {k : ℝ} (hd : 0 < d) (v : SobolevPair d)
    (u : unitSphere d → ℝ) (p : ∀ x, 0 ≤ u x) (hu : MemLp u 2 (sigma d))
    (mass : (∫ x, u x ^ 2 ∂sigma d) = 1)
    (P : ℝ) (b : ∀ x : unitSphere d, ‖potential k (functional k v) x‖ ≤ P) (n : ℕ) (a : unitSphere d) :
    ‖capAverage (source k v u) n a‖ ≤
      2*d + ((d:ℝ)*Real.log (((n:ℝ)+1)^d) + P)*capAverage u n a := by
  let T := ((n:ℝ)+1)^d
  let A := (d:ℝ)*Real.log T + P
  have t : 1 ≤ T := one_le_pow₀ (by simp)
  have j := hu.integrable (by norm_num)
  have i : Integrable (fun x => (d:ℝ) + A*u x) (sigma d) :=
    (integrable_const _).add (j.const_mul A)
  have s := cap_scale_pos hd n
  have q := moment_int a i n
  have z := hu.integrable_sq
  have e : ‖moment a (source k v u) n‖ ≤
      moment a (fun x => (d:ℝ) + A*u x) n + d/T := by
    have m := integral_add q (z.const_mul ((d:ℝ)/T))
    rw [integral_const_mul,mass,mul_one] at m
    unfold moment
    rw [← m]
    apply norm_integral_le_of_norm_le (q.add (z.const_mul _))
    filter_upwards with x
    simp only [Pi.add_apply,norm_mul,Real.norm_of_nonneg (pow_nonneg (cap_range a x).1 n)]
    have l := mul_le_mul_of_nonneg_right (source_size v x u (p x) t (b x))
      (pow_nonneg (cap_range a x).1 n)
    rw [add_mul] at l
    exact l.trans (add_le_add_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (cap_range a x).1 (cap_range a x).2)) _)
  have l := mul_le_mul_of_nonneg_left e s.le
  rw [mul_add,← capAverage,avg_affine hd j] at l
  have w : capScale d n * (d/T) ≤ d := by
    rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < T),mul_comm]
    exact mul_le_mul_of_nonneg_left (cap_poly hd n) (by positivity)
  rw [capAverage,norm_mul,Real.norm_of_nonneg s.le]
  unfold A T at *
  linarith

lemma HeightField.field_rate_bound {ρ : ℝ} (hr : 0 < ρ) (hd : 0 < d) {P U R : ℝ} (p : 0 ≤ P) (u : 0 ≤ U) (n : ℕ)
    (r : 0 ≤ R) (h : R ≤ 2*ρ + (ρ*Real.log ((((n:ℝ)+1)+1)^d) + P)*U) :
    R/(((n:ℝ)+1)*(n+d)) ≤
    (2*ρ+4*ρ*d+P)*(1/|(n:ℝ)+1|^((3:ℝ)/2))*(1+U) := by
  have t : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  let y := (n:ℝ)+1
  have a : 1 ≤ y := by unfold y; simp
  have b : 0 < y := by linarith
  have c : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt a
  have j := Real.log_le_rpow_div (show 0 ≤ y+1 by linarith) (show (0:ℝ)<1/2 by norm_num)
  rw [← Real.sqrt_eq_rpow] at j
  have l : Real.log (y+1) ≤ 4*Real.sqrt y := by
    nlinarith [Real.sq_sqrt b.le,Real.sq_sqrt (show 0 ≤ y+1 by linarith)]
  rw [Real.log_pow] at h
  have e : R ≤ (2*ρ+4*ρ*d+P)*Real.sqrt y*(1+U) := by
    change R ≤ 2*ρ + (ρ*(d*Real.log (y+1)) + P)*U at h
    linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ ρ*d*U by positivity),
      mul_le_mul_of_nonneg_left c (show 0 ≤ 2*ρ+P*U by positivity),
      show 0 ≤ (4*ρ*d+P+2*ρ*U)*Real.sqrt y by positivity]
  apply (div_le_div_of_nonneg_left r (by positivity : 0 < y*y)
    (mul_le_mul_of_nonneg_left (add_le_add_right t (n:ℝ)) b.le)).trans
  apply (div_le_div_of_nonneg_right e (by positivity)).trans
  rw [abs_of_pos b,show (3:ℝ)/2 = 2 - 1/2 by norm_num,
    Real.rpow_sub b, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact le_of_eq (by field_simp)

lemma rate_bound (hd : 0 < d) {P U R : ℝ} (p : 0 ≤ P) (u : 0 ≤ U) (n : ℕ)
    (r : 0 ≤ R) (h : R ≤ 2*d + ((d:ℝ)*Real.log ((((n:ℝ)+1)+1)^d) + P)*U) :
    R/(((n:ℝ)+1)*(n+d)) ≤
    (2*d+4*(d:ℝ)^2+P)*(1/|(n:ℝ)+1|^((3:ℝ)/2))*(1+U) :=
  by
  simpa only [sq, mul_assoc] using HeightField.field_rate_bound (Nat.cast_pos.mpr hd : (0:ℝ) < d) hd p u n r h

end

section
open Filter Topology
theorem implicit_summable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {u : ℕ → X → ℝ} {b : ℕ → ℝ} (hc : ∀ n, Continuous (u n))
    (hs : Summable b) (hb : ∀ n, 0 ≤ b n)
    (step : ∀ n x, ‖u (n+1) x - u n x‖ ≤ b n * (1 + u (n+1) x)) :
    ∃ g, Continuous g ∧ TendstoUniformly u g atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨C,c⟩ := isCompact_univ.exists_bound_of_continuousOn (hc N).continuousOn
  have bound (n : ℕ) (hn : N ≤ n) (x : X) :
      1 + u n x ≤ (1+|C|) * Real.exp (2 * ∑ i ∈ Finset.range n, b i) := by
    induction n, hn using Nat.le_induction with
    | base =>
      have e := Real.one_le_exp (show 0 ≤ 2 * ∑ i ∈ Finset.range N, b i by
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => hb i))
      exact (add_le_add_right ((le_abs_self _).trans ((c x (Set.mem_univ _)).trans
        (le_abs_self C))) _).trans (le_mul_of_one_le_right (by positivity) e)
    | succ n hn ih =>
      rw [Finset.sum_range_succ,mul_add,Real.exp_add,← mul_assoc]
      have h := (le_abs_self _).trans (step n x)
      have t := hN n hn
      have j : 1 + u (n+1) x ≤ (1 + 2*b n) * (1 + u n x) := by
        by_cases z : 0 ≤ 1 + u (n+1) x
        · nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*b n+1 by linarith [hb n]),
            mul_nonneg (mul_nonneg (hb n) (show 0 ≤ 1-2*b n by linarith)) z]
        have e := (norm_nonneg _).trans (step n x)
        have y := lt_of_not_ge z
        have q : b n = 0 := by
          by_contra q
          exact (mul_neg_of_pos_of_neg ((hb n).lt_of_ne (Ne.symm q)) y).not_ge e
        rw [q] at h ⊢
        linarith
      rw [mul_comm (1+2*b n)] at j
      exact j.trans (mul_le_mul ih (by linarith [Real.add_one_le_exp (2*b n)])
        (by linarith [hb n]) (by positivity))
  let M := (1+|C|)*Real.exp (2 * ∑' i, b i)
  have tail (n : ℕ) (hn : N ≤ n) (x : X) : 1 + u n x ≤ M :=
    (bound n hn x).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum _ (fun i _ => hb i)) (by norm_num))) (by positivity))
  choose D hD using fun n => isCompact_univ.exists_bound_of_continuousOn (hc n).continuousOn
  let L := 1 + ∑ i ∈ Finset.range N, |D i|
  apply uniform_of_steps hc (hs.mul_right (max M L))
  intro n x
  apply (step n x).trans
  apply mul_le_mul_of_nonneg_left _ (hb n)
  by_cases hn : N ≤ n+1
  · exact le_max_of_le_left (tail _ hn x)
  apply le_max_of_le_right
  have j := Finset.single_le_sum (f:=fun i => |D i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.mpr (lt_of_not_ge hn))
  unfold L
  exact add_le_add_right ((le_abs_self _).trans (((hD (n+1) x (Set.mem_univ _)).trans (le_abs_self _)).trans j)) _
end

section
open MeasureTheory Filter

variable {d : ℕ} {k : ℝ}

theorem continuous_solution (hd : 0 < d) (v : SobolevPair d)
    {G : unitSphere d → ambientSpace d} (m : isMinimizer k v)
    (h : weakPoisson (fun x => |v.1 x|) G (source k v (fun x => |v.1 x|))) :
    ∃ g, Continuous g ∧ (fun x => |v.1 x|) =ᵐ[sigma d] g := by
  let u := fun x => |v.1 x|
  have p : ∀ x, 0 ≤ u x := fun x => abs_nonneg _
  have j := h.1.1.integrable (by norm_num)
  have mass : (∫ x, u x ^ 2 ∂sigma d) = 1 := by simpa [u] using m.1.2
  have c : Continuous (potential (d:=d) k (functional k v)) := by unfold potential height; fun_prop
  obtain ⟨P,b⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have pp := abs_nonneg P
  have s := ((Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr (by norm_num)).mul_left
    (2*d+4*(d:ℝ)^2+|P|)
  suffices ∃ g, Continuous g ∧ TendstoUniformly (capAverage u) g atTop by
    obtain ⟨g,cg,t⟩ := this
    exact ⟨g,cg,avg_identify hd j cg t⟩
  apply implicit_summable (avg_cont j) s (fun n => by positivity)
  intro n a
  rw [avg_step hd h, norm_div,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*(n+d))]
  have pos : 0 ≤ capAverage u (n+1) a := mul_nonneg (cap_scale_pos hd _).le
    (integral_nonneg fun x => mul_nonneg (p x) (pow_nonneg (cap_range a x).1 _))
  apply rate_bound hd pp pos n (norm_nonneg _)
  simpa only [Nat.cast_add,Nat.cast_one] using avg_source hd v u p h.1.1 mass |P|
    (fun x => (b x (Set.mem_univ _)).trans (le_abs_self P)) (n+1) a
end

section
open Real

lemma log_root {x : ℝ} (p : 0 ≤ x) : -(2*√x) ≤ x * log x := by
  rcases p.eq_or_lt with rfl|p
  · simp
  have h := log_le_self (inv_nonneg.mpr (sqrt_nonneg x))
  rw [log_inv,log_sqrt p.le] at h
  have j := mul_le_mul_of_nonneg_left h p.le
  have e : x*(√x)⁻¹ = √x := by
    rw [← div_eq_mul_inv,div_eq_iff (sqrt_pos.mpr p).ne',mul_self_sqrt p.le]
  linarith

lemma log_osc_ordered {x y M : ℝ} (p : 0 ≤ y) (l : y ≤ x) (b : x ≤ M) :
    |x*log x - y*log y| ≤ (M+1)*(x-y) + 2*√(x-y) := by
  rcases l.eq_or_lt with rfl|l
  · simp
  have t := sub_pos.mpr l
  have j := mul_le_mul_of_nonneg_left (log_le_self (p.trans l.le)) t.le
  have e := mul_le_mul_of_nonneg_left (log_le_log t (sub_le_self x p)) t.le
  have a : 0 ≤ y*(log x-log y) := by
    rcases p.eq_or_lt with rfl|p
    · simp
    exact mul_nonneg p.le (sub_nonneg.mpr (log_le_log p l.le))
  have c : y*(log x-log y) ≤ x-y := by
    rcases p.eq_or_lt with rfl|p
    · simpa using l.le
    rw [← log_div (p.trans l).ne' p.ne']
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (p.trans l) p)) p.le).trans
    rw [mul_sub,mul_div_cancel₀ _ p.ne',mul_one]
  apply abs_le.mpr
  constructor <;> linarith [log_root t.le,sqrt_nonneg (x-y),
    mul_le_mul_of_nonneg_right b t.le, mul_nonneg (p.trans l.le) t.le]

theorem log_osc {x y M : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (b : x ≤ M) (c : y ≤ M) :
    |x*log x - y*log y| ≤ (M+1)*|x-y| + 2*√|x-y| := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_osc_ordered q h b
  rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h)]
  exact log_osc_ordered p h c
end

section
open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {f : unitSphere d → ℝ}

lemma cap_osc (x a b : unitSphere d) (n : ℕ) :
    |cap a x.val^(n+1) - cap b x.val^(n+1)| ≤
    Real.sqrt ((n:ℝ)+1) * Real.sqrt (dist a b) * (cap a x.val^n + cap b x.val^n) := by
  have p := cap_range a x
  have q := cap_range b x
  have i : |cap a x.val - cap b x.val| ≤ dist a b := by
    change _ ≤ dist a.val b.val
    rw [dist_eq_norm]
    have h := abs_real_inner_le_norm x.val (a.val-b.val)
    rw [mem_sphere_zero_iff_norm.mp x.property,one_mul,inner_sub_right] at h
    unfold cap
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,norm_nonneg (a.val-b.val)]
  have l := pow_nonneg p.1 n
  have r := pow_nonneg q.1 n
  rw [← Real.sqrt_mul (by positivity)]
  by_cases z : 1 ≤ ((n:ℝ)+1)*dist a b
  · apply le_trans _ (le_mul_of_one_le_left (add_nonneg l r) (Real.one_le_sqrt.mpr z))
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (pow_nonneg p.1 _),abs_of_nonneg (pow_nonneg q.1 _),pow_succ,pow_succ]
    exact add_le_add (mul_le_of_le_one_right l p.2) (mul_le_of_le_one_right r q.2)
  apply (abs_pow_sub_pow_le _ _ _).trans
  rw [Nat.succ_sub_one,abs_of_nonneg p.1,abs_of_nonneg q.1,Nat.cast_succ]
  apply mul_le_mul _ _ (pow_nonneg (le_max_of_le_left p.1) _) (by positivity)
  · apply (mul_le_mul_of_nonneg_right i (by positivity : 0 ≤ (n:ℝ)+1)).trans
    rw [mul_comm]
    exact Real.le_sqrt_of_sq_le (by nlinarith [show 0 ≤ ((n:ℝ)+1)*dist a b by positivity])
  rcases le_total (cap a x.val) (cap b x.val) with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left l
  rw [max_eq_left h]; exact le_add_of_nonneg_right r

lemma ratio_two (hd : 0 < d) (n : ℕ) : capScale d (n+1) ≤ 2*capScale d n := by
  rw [capScale,div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (cap_scale_pos hd n).le (Nat.cast_nonneg (α:=ℝ) n)]

lemma avg_osc (hd : 0 < d) (hf : Integrable f (sigma d))
    {M : ℝ} (p : 0 ≤ M) (b : ∀ x, ‖f x‖ ≤ M) (n : ℕ) (a c : unitSphere d) :
    |capAverage f (n+1) a - capAverage f (n+1) c| ≤
      4*M*Real.sqrt ((n:ℝ)+1)*Real.sqrt (dist a c) := by
  let L := Real.sqrt ((n:ℝ)+1)*Real.sqrt (dist a c)
  have lp : 0 ≤ L := by unfold L; positivity
  let K := fun (y x : unitSphere d) => cap y x.val^n
  have i (y : unitSphere d) : Integrable (K y) (sigma d) := by
    simpa [K] using moment_int y (integrable_const (1:ℝ) (μ:=sigma d)) n
  have e (y : unitSphere d) : capScale d n * (∫ x, K y x ∂sigma d) = 1 := by
    simpa [K,capAverage,moment] using avg_one hd y n
  have j : |moment a f (n+1) - moment c f (n+1)| ≤
      M*L*((∫ x, K a x ∂sigma d)+(∫ x, K c x ∂sigma d)) := by
    unfold moment
    rw [← integral_sub (moment_int a hf _) (moment_int c hf _),← Real.norm_eq_abs,
      ← integral_add (i a) (i c),← integral_const_mul]
    apply norm_integral_le_of_norm_le (((i a).add (i c)).const_mul _)
    filter_upwards with x
    rw [← mul_sub,norm_mul,Real.norm_eq_abs (_ - _),mul_assoc M]
    exact mul_le_mul (b x) (cap_osc x a c n) (abs_nonneg _) p
  unfold capAverage
  rw [← mul_sub,abs_mul,abs_of_pos (cap_scale_pos hd _)]
  apply (mul_le_mul (ratio_two hd n) j (abs_nonneg _) (mul_nonneg (by norm_num) (cap_scale_pos hd n).le)).trans
  change _ ≤ 4*M*Real.sqrt ((n:ℝ)+1)*Real.sqrt (dist a c)
  unfold L
  apply le_of_eq
  linear_combination 2*M*Real.sqrt ((n:ℝ)+1)*Real.sqrt (dist a c)*(e a) +
    2*M*Real.sqrt ((n:ℝ)+1)*Real.sqrt (dist a c)*(e c)

theorem half_poisson (hd : 0 < d) {r : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}
    (h : weakPoisson f G r) (cf : Continuous f) (cr : Continuous r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ C * Real.sqrt (dist x y) := by
  obtain ⟨M,b⟩ := isCompact_univ.exists_bound_of_continuousOn cr.continuousOn
  let w := fun n : ℕ => 4*|M| *(1/|(n:ℝ)+1|^((3:ℝ)/2))
  have s : Summable w := ((Real.summable_one_div_nat_add_rpow 1 (3/2)).mpr
    (by norm_num)).mul_left _
  have p (n : ℕ) : 0 ≤ w n := by unfold w; positivity
  refine ⟨∑' n, w n,tsum_nonneg p,?_⟩
  intro x y
  have t := cap_approx hd cf
  apply le_of_tendsto (((t.tendsto_at x).sub (t.tendsto_at y)).abs)
  apply Eventually.of_forall
  intro N
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (s.sum_le_tsum (Finset.range N) fun i _ => p i) (Real.sqrt_nonneg (dist x y)))
  induction N with
  | zero => simp [capAverage,moment]
  | succ n ih =>
    rw [Finset.sum_range_succ,add_mul]
    have l := avg_osc hd h.2.1 (abs_nonneg M)
      (fun x => (b x (Set.mem_univ _)).trans (le_abs_self _)) n x y
    have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have j : |(capAverage f (n+1) x - capAverage f n x) - (capAverage f (n+1) y - capAverage f n y)| ≤
        w n * Real.sqrt (dist x y) := by
      rw [avg_step hd h,avg_step hd h,← sub_div,neg_sub_neg,abs_div,abs_sub_comm,
        abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*(n+d))]
      apply (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity : 0 < ((n:ℝ)+1)*(n+1))
        (mul_le_mul_of_nonneg_left (add_le_add_right d1 (n:ℝ)) (by positivity))).trans
      apply (div_le_div_of_nonneg_right l (by positivity)).trans
      unfold w
      rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1), Real.sqrt_eq_rpow,
        show (3:ℝ)/2 = 2-1/2 by norm_num,Real.rpow_sub (by positivity),Real.rpow_two]
      exact le_of_eq (by field_simp)
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2,(abs_le.mp ih).1,(abs_le.mp ih).2]
end

section
open MeasureTheory Real

variable {d : ℕ} {k : ℝ} {u : unitSphere d → ℝ} {G : unitSphere d → ambientSpace d}

lemma weak_congr {f r g : unitSphere d → ℝ} (e : f =ᵐ[sigma d] g) (h : weakPoisson f G r) :
    weakPoisson g G r :=
  ⟨h.1.congr_ae e,h.2⟩

lemma transfer_weak (v : SobolevPair d) {f : unitSphere d → ℝ} (e : f =ᵐ[sigma d] u)
    (h : weakPoisson f G (source k v f)) : weakPoisson u G (source k v u) := by
  have r : source k v f =ᵐ[sigma d] source k v u := by
    filter_upwards [e] with x hx
    unfold source
    rw [hx]
  have j := weak_congr e h
  refine ⟨j.1,j.2.1.congr r,?_⟩
  intro φ c
  rw [h.2.2 φ c]
  congr 1
  apply integral_congr_ae
  filter_upwards [r] with x hx
  rw [hx]

lemma pot_osc (k c : ℝ) (x y : unitSphere d) :
    |potential k c x - potential k c y| ≤ k^2*dist x y := by
  have b (a : unitSphere d) : |height a| ≤ 1 := by
    simpa [height,mem_sphere_zero_iff_norm.mp a.property] using PiLp.norm_apply_le a.val 0
  have j : |height x-height y| ≤ dist x y := by
    change _ ≤ dist x.val y.val
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (x.val-y.val) 0
  have l := abs_pow_sub_pow_le (height x) (height y) 2
  norm_num at l
  have w := mul_le_mul (mul_le_mul_of_nonneg_right j (by norm_num : (0:ℝ) ≤ 2))
    (max_le (b x) (b y)) (by positivity) (by positivity)
  unfold potential
  rw [show c+k^2*height x^2/4-(c+k^2*height y^2/4) = k^2*(height x^2-height y^2)/4 by ring,
    abs_div,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<4)]
  nlinarith [mul_le_mul_of_nonneg_left (l.trans w) (sq_nonneg k),
    mul_nonneg (sq_nonneg k) (dist_nonneg (x:=x) (y:=y))]

lemma quarter_bound (x y : unitSphere d) :
    dist x y ≤ 4*√(√(dist x y)) ∧ √(dist x y) ≤ 2*√(√(dist x y)) := by
  have b : dist x y ≤ 2 := by
    have e := dist_le_norm_add_norm x.val y.val
    rw [mem_sphere_zero_iff_norm.mp x.property,mem_sphere_zero_iff_norm.mp y.property] at e
    simpa using e.trans (by norm_num : (1:ℝ)+1 ≤ 2)
  have aux (t : ℝ) (p : 0 ≤ t) (l : t ≤ 2) : t ≤ 2*√t := by
    nlinarith [sq_sqrt p,sqrt_nonneg t]
  have i := aux _ dist_nonneg b
  have j := aux _ (sqrt_nonneg _) (show √(dist x y) ≤ 2 from
    (sqrt_le_left (by norm_num)).mpr (by linarith))
  exact ⟨by linarith,j⟩

lemma source_quarter (v : SobolevPair d) (k : ℝ) (cu : Continuous u) (pu : ∀ x, 0 ≤ u x)
    {C : ℝ} (p : 0 ≤ C) (h : ∀ x y, |u x-u y| ≤ C*√(dist x y)) :
    ∃ B : ℝ, ∀ x y, |source k v u x-source k v u y| ≤ B * dist x y ^ ((1:ℝ)/4) := by
  obtain ⟨M,m⟩ := isCompact_univ.exists_bound_of_continuousOn cu.continuousOn
  have b (x) : u x ≤ M := by simpa [Real.norm_of_nonneg (pu x)] using m x (Set.mem_univ _)
  have mp := (pu (pole d)).trans (b _)
  have cp : Continuous (potential (d:=d) k (functional k v)) := by unfold potential height; fun_prop
  obtain ⟨P,l⟩ := isCompact_univ.exists_bound_of_continuousOn cp.continuousOn
  have pp := (norm_nonneg _).trans (l (pole d) (Set.mem_univ _))
  refine ⟨d*((M+1)*(2*C)+2*√C)+P*(2*C)+4*k^2*M,?_⟩
  intro x y
  let D := √(√(dist x y))
  have i : |u x-u y| ≤ 2*C*D := by
    exact (h x y).trans (by unfold D; nlinarith [mul_le_mul_of_nonneg_left (quarter_bound x y).2 p])
  have j := sqrt_le_sqrt (h x y)
  rw [Real.sqrt_mul p] at j
  have w := (log_osc (pu x) (pu y) (b x) (b y)).trans (add_le_add
    (mul_le_mul_of_nonneg_left i (by positivity)) (mul_le_mul_of_nonneg_left j (by norm_num)))
  let V := potential (d:=d) k (functional k v)
  have z : |V x*(u x-u y)| ≤ P*(2*C*D) := by
    rw [abs_mul]
    exact mul_le_mul (l x (Set.mem_univ _)) i (abs_nonneg _) pp
  have q : |(V x-V y)*u y| ≤ k^2*(4*D)*M := by
    rw [abs_mul,abs_of_nonneg (pu y)]
    exact mul_le_mul ((pot_osc k _ x y).trans (mul_le_mul_of_nonneg_left
      (quarter_bound x y).1 (sq_nonneg _))) (b y) (pu y) (by unfold D; positivity)
  have e := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) d)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),← abs_mul] at e
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)] at e
  rw [show (1:ℝ)/4 = (1/2)*(1/2) by norm_num,rpow_mul dist_nonneg,← sqrt_eq_rpow,← sqrt_eq_rpow]
  unfold source
  unfold V D at *
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp e).1,(abs_le.mp e).2,(abs_le.mp z).1,
    (abs_le.mp z).2,(abs_le.mp q).1,(abs_le.mp q).2]

theorem holder_step (hd : 0 < d) (k : ℝ) : holderStep d k := by
  intro v G m h
  obtain ⟨u,cu,e⟩ := continuous_solution hd v m h
  have a : (fun x => |v.1 x|) =ᵐ[sigma d] (fun x => |u x|) := by
    filter_upwards [e] with x hx
    rw [← hx,abs_abs]
  have w := transfer_weak v a h
  have c : Continuous (source k v (fun x => |u x|)) := by
    have cp : Continuous (potential (d:=d) k (functional k v)) := by unfold potential height; fun_prop
    exact (continuous_const.mul (Real.continuous_mul_log.comp cu.abs) |>.add (cp.mul cu.abs)).neg
  obtain ⟨C,p,t⟩ := half_poisson hd w cu.abs c
  obtain ⟨B,hB⟩ := source_quarter v k cu.abs (fun _ => abs_nonneg _) p t
  exact ⟨_,B,1/4,cu.abs,a,w,by norm_num,by norm_num,hB⟩
end

end TiltedSphere
