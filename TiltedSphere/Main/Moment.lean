import TiltedSphere.Main.Signs
import TiltedSphere.Main.SharpTilt
import TiltedSphere.Analysis.Minimizers

/-! Sharpness tests for the quadratic moment cost. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ} {v : SobolevPair d}

def momentScale (d : ℕ) := ((d:ℝ)+1)*(d+3)/2
abbrev momentIndex (d : ℕ) := Fin (d+1)
def momentBasis (v : SobolevPair d) (l : momentIndex d → ℝ) :=
  Antitone l ∧ ∃ e : OrthonormalBasis (momentIndex d) ℝ (ambientSpace d), ∀ i j,
    (∫ x, ⟪e i,x.val⟫ * ⟪e j,x.val⟫ * v.1 x ^ 2 ∂sigma d) =
      if i = j then l i else 0
def quadraticCost (l : momentIndex d → ℝ) := momentScale d * ∑ i, (l i - 1/((d:ℝ)+1))^2

def axial (d : ℕ) (r : ℝ) := ⟪(pole d).val,avgR (fieldR (pole d).val) r⟫
lemma meanComparison (hd : 0 < d) {t : ℝ} (p : 0 < t) (C : ℝ) :
    ∃ r ∈ Ioo 0 t, ∃ w : ℝ, 0 < w ∧
    axial d t - (t/((d:ℝ)+1)-C*t^3/((d:ℝ)+3)) =
      w*(C*r^2-axial d r^2) := by
  let a := (pole d).val
  let v := fun r => ⟪a,velR (fieldR a) r⟫
  let n := (d:ℝ)+1
  let b := (d:ℝ)+3
  let F := fun r : ℝ => r^d*(axial d r-(r/n-C*r^3/b))
  have D (r : ℝ) : HasDerivAt F
      (d*r^(d-1)*(axial d r-(r/n-C*r^3/b))+
        r^d*(v r-(1/n-C*(3*r^2)/b))) r := by
    have e : HasDerivAt (axial d) (v r) r := by
      simpa [axial,v,a] using ((hasDerivAt_const r a).inner ℝ
        (avg_d (show ContDiff ℝ ∞ (fieldR a) from (innerSL ℝ a).contDiff) r))
    have R := hasDerivAt_id' r
    simpa using (R.pow d).mul (e.sub ((R.div_const n).sub
      (((R.pow 3).const_mul C).div_const b)))
  obtain ⟨r,h,m⟩ := exists_hasDerivAt_eq_slope F _ p
    (fun x _ => (D x).continuousAt.continuousWithinAt) (fun x _ => D x)
  have o := field_force a a r
  rw [real_inner_self_eq_norm_sq,show ‖a‖ = 1 by simp [a],one_pow] at o
  have u : r*v r+d*axial d r = r*(1-axial d r^2) := by
    unfold axial v a; simpa [a,pow_two] using o
  have hr := h.1
  refine ⟨r,h,t*r^d/t^d,by positivity,?_⟩
  simp only [F,zero_pow hd.ne',zero_mul,sub_zero] at m
  rw [show r^d = r^(d-1)*r by rw [← pow_succ,Nat.sub_add_cancel hd]] at m ⊢
  have hn : 0 < n := by unfold n; positivity
  have hb : 0 < b := by unfold b; positivity
  field_simp at m ⊢
  unfold n b at m
  linear_combination -m + t*r^(d-1)*((d:ℝ)+1)*((d:ℝ)+3)*u

lemma logComparison (hd : 0 < d) {t : ℝ} (p : 0 < t) (C : ℝ) :
    ∃ r ∈ Ioo 0 t, ∃ w : ℝ, 0 < w ∧
    Real.log (partitionFunction d t) - (t^2/(2*((d:ℝ)+1))-C*t^4/(4*((d:ℝ)+3))) =
      w*(C*r^2-axial d r^2) := by
  let n := (d:ℝ)+1
  let b := (d:ℝ)+3
  let F := fun r : ℝ => Real.log (partitionFunction d r) - (r^2/(2*n)-C*r^4/(4*b))
  have D (r : ℝ) : HasDerivAt F (axial d r - (r/n-C*r^3/b)) r := by
    have e : HasDerivAt (fun x => Real.log (partitionFunction d x)) (axial d r) r := by
      simpa [logMass,partitionFunction,height,pole,axial,mean,avgR,posR,massR,momentR,wt,fieldR,
        real_inner_smul_left,real_inner_smul_right,EuclideanSpace.inner_single_left] using
        log_mean 0 (pole d).val (g:=0) continuous_const r
    have R := hasDerivAt_id' r
    convert e.sub (((R.pow 2).div_const (2*n)).sub
      (((R.pow 4).const_mul C).div_const (4*b))) using 1
    norm_num
    unfold n b
    field_simp
  obtain ⟨s,h,m⟩ := exists_hasDerivAt_eq_slope F _ p
    (fun x _ => (D x).continuousAt.continuousWithinAt) (fun x _ => D x)
  obtain ⟨r,j,w,q,u⟩ := meanComparison hd h.1 C
  have z : F 0 = 0 := by simp [F,partitionFunction]
  rw [z,sub_zero,sub_zero,eq_div_iff p.ne'] at m
  refine ⟨r,⟨j.1,j.2.trans h.2⟩,w*t,by positivity,?_⟩
  change F t = _
  rw [← m,u]
  ring

lemma meanStrict (hd : 0 < d) {t : ℝ} (p : 0 < t) :
    0 < axial d t ∧ axial d t < t/((d:ℝ)+1) := by
  have a {r : ℝ} (h : 0 < r) : 0 < axial d r :=
    lt_of_lt_of_le (by positivity : 0 < r/((d:ℝ)+1+r)) (mean_lower hd (pole d) h)
  obtain ⟨r,h,w,q,m⟩ := meanComparison hd p 0
  simp only [zero_mul,zero_div,sub_zero] at m
  exact ⟨a p,by linarith [mul_pos q (sq_pos_of_pos (a h.1))]⟩

lemma quarticZ (hd : 0 < d) {t : ℝ} (p : 0 < t) :
    t^2/(2*((d:ℝ)+1))-(1/((d:ℝ)+1))^2*t^4/(4*((d:ℝ)+3)) < Real.log (partitionFunction d t) ∧
    Real.log (partitionFunction d t) < t^2/(2*((d:ℝ)+1))-(1/((d:ℝ)+1+t))^2*t^4/(4*((d:ℝ)+3)) := by
  constructor
  · obtain ⟨r,h,w,q,m⟩ := logComparison hd p ((1/((d:ℝ)+1))^2)
    apply sub_pos.mp
    rw [m,← mul_pow,one_div,inv_mul_eq_div]
    exact mul_pos q (sub_pos.mpr (pow_lt_pow_left₀ (meanStrict hd h.1).2
      (meanStrict hd h.1).1.le (by decide)))
  · obtain ⟨r,h,w,q,m⟩ := logComparison hd p ((1/((d:ℝ)+1+t))^2)
    apply sub_neg.mp
    rw [m,← mul_pow,one_div,inv_mul_eq_div]
    have hr := h.1
    have j : r/((d:ℝ)+1+t) < axial d r :=
      (div_lt_div_of_pos_left hr (by positivity) (by linarith [h.2])).trans_le
        (mean_lower hd (pole d) hr)
    exact mul_neg_of_pos_of_neg q (sub_neg.mpr (pow_lt_pow_left₀ j (by positivity) (by decide)))

def moments (v : SobolevPair d) : Matrix (momentIndex d) (momentIndex d) ℝ :=
  Matrix.of fun i j => ∫ x, x.val i * x.val j * v.1 x ^ 2 ∂sigma d
lemma entryInt (hv : v ∈ admissible d) (i j : momentIndex d) :
    Integrable (fun x : unitSphere d => x.val i * x.val j * v.1 x ^ 2) (sigma d) := by
  refine hv.1.1.integrable_sq.bdd_mul (show Continuous
    (fun x : unitSphere d => x.val i*x.val j) by fun_prop).aestronglyMeasurable (c:=1) ?_
  refine ae_of_all _ fun x => ?_
  rw [norm_mul]
  have h (k : momentIndex d) : ‖x.val k‖ ≤ 1 := (PiLp.norm_apply_le x.val k).trans (by simp)
  exact mul_le_one₀ (h i) (norm_nonneg _) (h j)

lemma momentEval (hv : v ∈ admissible d) (a b : ambientSpace d) :
    (∫ x, ⟪a,x.val⟫ * ⟪b,x.val⟫ * v.1 x ^ 2 ∂sigma d) =
      ⟪a,(moments v).toEuclideanLin b⟫ := by
  let F (i j : momentIndex d) (x : unitSphere d) := a i*((x.val i*x.val j*v.1 x^2)*b j)
  have I (i j) : Integrable (F i j) (sigma d) :=
    ((entryInt hv i j).mul_const _).const_mul _
  calc
    _ = ∫ x, ∑ i, ∑ j, F i j x ∂sigma d := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [signDot a x.val,signDot b x.val,Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by unfold F; ring
    _ = _ := by
      rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => I i j)),
        signDot,Matrix.toEuclideanLin_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finset_sum _ (fun j _ => I i j)]
      change _ = a i * ∑ j, moments v i j * b j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold F
      rw [integral_const_mul,integral_mul_const]
      rfl

theorem momentFrame (hv : v ∈ admissible d) : ∃ l, momentBasis v l := by
  have h : (moments v).IsHermitian := by
    ext i j
    simp [moments]
    exact integral_congr_ae (ae_of_all _ fun x => congrArg (· * v.1 x ^ 2) (mul_comm (x.val j) (x.val i)))
  let c := Fin.castOrderIso (Fintype.card_fin (d+1))
  let p : Fin (Fintype.card (momentIndex d)) ≃ momentIndex d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (momentIndex d)) : Fintype.card (Fin (Fintype.card (momentIndex d))) = Fintype.card (momentIndex d)))
  let r := p.symm.trans c.toEquiv
  let e := h.eigenvectorBasis.reindex r
  refine ⟨fun i => h.eigenvalues₀ (c.symm i),
    fun _ _ ij => h.eigenvalues₀_antitone (c.symm.monotone ij),e,?_⟩
  intro i j
  have w : (moments v).toEuclideanLin (e j) =
      h.eigenvalues₀ (c.symm j) • e j := by
    unfold e
    rw [OrthonormalBasis.reindex_apply,Matrix.toEuclideanLin_apply,h.mulVec_eigenvectorBasis]
    have a : h.eigenvalues (r.symm j) = h.eigenvalues₀ (c.symm j) := by
      change h.eigenvalues₀ (p.symm (p (c.symm j))) = _
      rw [Equiv.symm_apply_apply]
    rw [a]
    rfl
  rw [momentEval hv,w,real_inner_smul_right,e.inner_eq_ite]
  by_cases hij : i = j <;> simp [hij]

def tail {d : ℕ} (l : momentIndex d → ℝ) :=
  ∑ i : Fin d, (l i.succ - (1-l 0)/d)^2
def coef (d : ℕ) := ((d:ℝ)+1)^2*(d+3)/(2*d)
lemma momentSplit (hd : 0 < d) {l : momentIndex d → ℝ} (h : ∑ i, l i = 1) :
    quadraticCost l = coef d * (l 0 - 1/((d:ℝ)+1))^2 + momentScale d * tail l := by
  let a := 1/((d:ℝ)+1)
  let b := (1-l 0)/d
  have H := Nat.cast_pos (α:=ℝ) |>.mpr hd
  rw [Fin.sum_univ_succ] at h
  have q : ∑ i : Fin d, (l i.succ-b) = 0 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold b
    rw [mul_div_cancel₀ _ H.ne']
    linarith
  have w (x : ℝ) : (x-a)^2 = (x-b)^2+2*(b-a)*(x-b)+(b-a)^2 := by ring
  unfold quadraticCost
  rw [Fin.sum_univ_succ]
  change momentScale d * ((l 0-a)^2+∑ i : Fin d, (l i.succ-a)^2) = _
  simp_rw [fun i : Fin d => w (l i.succ)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,q,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change momentScale d * ((l 0-a)^2 + (tail l + 2*(b-a)*0 + d*(b-a)^2)) = _
  unfold a b momentScale coef
  field_simp
  ring

lemma momentYoung (hd : 0 < d) {c : ℝ} (hc : 1 < c) (k x : ℝ) :
    k^2*(x-1/((d:ℝ)+1)) - d*k^4/(2*c*((d:ℝ)+1)^2*(d+3)) ≤
      c * (coef d * (x-1/((d:ℝ)+1))^2) := by
  have h : 0 < c := by linarith
  have j : 0 < coef d := by unfold coef; positivity
  rw [show (d:ℝ)*k^4/(2*c*((d:ℝ)+1)^2*(d+3)) = k^4/(4*c*coef d) by
    unfold coef; field_simp; ring]
  apply le_of_mul_le_mul_left _ (show 0 < 4*c*coef d by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
  linarith only [sq_nonneg (k^2 - 2*c*coef d*(x-1/((d:ℝ)+1)))]

lemma momentTest (hd : 0 < d) {c : ℝ} (hc : 1 < c) :
    ∃ k : ℝ, 0 < k ∧ ∀ x : ℝ,
      2*d*Real.log (partitionFunction d k)-k^2*(1-x) < c*(coef d*(x-1/((d:ℝ)+1))^2) := by
  have h : 0 < c := by linarith
  have a : 1 < Real.sqrt c := by
    nlinarith [Real.sq_sqrt h.le,Real.sqrt_nonneg c]
  let k := (Real.sqrt c-1)*((d:ℝ)+1)
  have p : 0 < k := mul_pos (sub_pos.mpr a) (by positivity)
  have u : ((d:ℝ)+1+k)^2 = c*((d:ℝ)+1)^2 := by
    rw [show (d:ℝ)+1+k = Real.sqrt c*(d+1) by unfold k; ring,mul_pow,Real.sq_sqrt h.le]
  have z := (quarticZ hd p).2
  rw [div_pow,u,one_pow] at z
  refine ⟨k,p,fun x => lt_of_lt_of_le ?_ (momentYoung hd hc k x)⟩
  refine lt_of_lt_of_eq (sub_lt_sub_right (mul_lt_mul_of_pos_left z
    (show (0:ℝ) < 2*d by positivity)) (k^2*(1-x))) ?_
  field_simp
  ring

lemma momentTrace (hv : v ∈ admissible d) {l} (f : momentBasis v l) :
    ∑ i, l i = 1 := by
  obtain ⟨_,e,h⟩ := f
  have I (i) : Integrable (fun x : unitSphere d => ⟪e i,x.val⟫ * ⟪e i,x.val⟫ * v.1 x ^ 2)
      (sigma d) := by
    refine hv.1.1.integrable_sq.bdd_mul (show Continuous
      (fun x : unitSphere d => ⟪e i,x.val⟫ * ⟪e i,x.val⟫) by fun_prop).aestronglyMeasurable (c:=1) ?_
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    have b : ‖⟪e i,x.val⟫‖ ≤ 1 := by simpa using abs_real_inner_le_norm (e i) x.val
    exact mul_le_one₀ b (norm_nonneg _) b
  have u (i) : l i = ∫ x, ⟪e i,x.val⟫ * ⟪e i,x.val⟫ * v.1 x ^ 2 ∂sigma d :=
    by simpa using (h i i).symm
  simp_rw [u]
  rw [← integral_finset_sum _ (fun i _ => I i)]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) hv.2
  dsimp only
  rw [← Finset.sum_mul]
  have z := e.sum_inner_mul_inner x.val x.val
  simp_rw [real_inner_comm _ x.val] at z
  rw [z,real_inner_self_eq_norm_sq]
  simp

lemma momentMax (hv : v ∈ admissible d) {l} (f : momentBasis v l) (a : unitSphere d) :
    axisMoment v.1 a ≤ l 0 := by
  obtain ⟨hl,e,h⟩ := f
  let M := (moments v).toEuclideanLin
  have b (i j) : ⟪e i,M (e j)⟫ = if i = j then l i else 0 :=
    (momentEval hv _ _).symm.trans (h i j)
  have w (i) : ⟪e i,M a.val⟫ = ⟪e i,a.val⟫*l i := by
    conv_lhs => rw [← e.sum_repr' a.val]
    simp [map_sum,inner_sum,real_inner_smul_right,b]
  have z : axisMoment v.1 a = ⟪a.val,M a.val⟫ := by
    simpa [axisMoment,axisHeight,sq] using momentEval hv a.val a.val
  rw [z,← e.sum_inner_mul_inner]
  calc
    _ ≤ ∑ i, ⟪a.val,e i⟫*⟪e i,a.val⟫*l 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [w,← mul_assoc,real_inner_comm a.val]
      exact mul_le_mul_of_nonneg_left (hl (Fin.zero_le _)) (mul_self_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,e.sum_inner_mul_inner,real_inner_self_eq_norm_sq]; simp

lemma momentWitness (hd : 0 < d) {k : ℝ} (hk : 0 ≤ k) :
    ∃ v ∈ admissible d, deficit v =
      2*d*Real.log (partitionFunction d k) - k^2*(1-axisMoment v.1 (pole d)) := by
  obtain ⟨u,a⟩ := exists_minimizer (smooth_weak_gradient d) (rellich_compactness hd)
    (perturbation_estimates hd k)
  have e := evaluate_modes d k u a.1 (classify_minimizer hd hk a)
  refine ⟨u,a.1,?_⟩
  simp only [deficit,axisMoment,pole_height]
  unfold functional perturbation minimumValue at e
  linarith

theorem sharp_moment (hd : 0 < d) (c : ℝ) (hc : 1 < c) :
    ∃ v ∈ admissible d, ∃ l, momentBasis v l ∧ deficit v < c * quadraticCost l := by
  obtain ⟨k,p,b⟩ := momentTest hd hc
  obtain ⟨v,hv,w⟩ := momentWitness hd p.le
  obtain ⟨l,f⟩ := momentFrame hv
  refine ⟨v,hv,l,f,?_⟩
  rw [w,momentSplit hd (momentTrace hv f)]
  refine lt_of_le_of_lt ?_ ((b (l 0)).trans_le ?_)
  · exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (momentMax hv f (pole d)) _) (sq_nonneg _)) _
  · have u : 0 < c := by linarith
    apply mul_le_mul_of_nonneg_left _ u.le
    apply le_add_of_nonneg_right
    unfold momentScale tail
    positivity

end TiltedSphere.Spin
