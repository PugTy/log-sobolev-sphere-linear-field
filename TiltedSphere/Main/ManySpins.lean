import TiltedSphere.Analysis.Magnetization
import TiltedSphere.Main.SharpTilt
import TiltedSphere.Analysis.Conditional
import TiltedSphere.Analysis.Influence
import TiltedSphere.Main.TheoremOne

/-! Use fourth moments to bound the error in the finite-size estimate. Let the size grow to obtain the sharp uniform constant. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma mag_fourth {t r : ℝ} (p : 0 < r) (s : spinLSI (ferro (d:=d) (N:=N) t) r) :
    r*(fourthMagnetization t d N-(secondMagnetization t d N)^2) ≤ N*(4*secondMagnetization t d N) := by
  let M := gibbs (ferro (d:=d) (N:=N) t)
  have u := field_continuous (mag_fields (d:=d) (N:=N) t)
  letI : IsProbabilityMeasure M := gibbs_prob u
  have I {f : configuration d N → ℝ} (h : Continuous f) : Integrable f M :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c : ContDiff ℝ ∞ (totalSq (d:=d) (N:=N)) := (mag_regular d N).1.norm_sq (𝕜:=ℝ)
  have m := (mag_regular d N).2
  let V := secondMagnetization t d N
  have h : varX M (totalSq ∘ embedX) = fourthMagnetization t d N-V^2 := by
    change (∫ x, (magSq x-V)^2 ∂M) = _
    simp_rw [sub_sq]
    erw [integral_add (((I (m.pow 2)).sub (((I m).const_mul 2).mul_const V)))
      (integrable_const _),integral_sub (I (m.pow 2)) (((I m).const_mul 2).mul_const V),
      integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul]
    change fourthMagnetization t d N-2*V*V+V^2 = _
    ring
  rw [← h]
  apply (spin_poincare u p s c).trans
  have j := integral_mono (I (continuous_finset_sum _ fun i _ => energy_c c i))
    (((I m).const_mul 4).const_mul (N:ℝ)) (fun x => by
      simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => fourth_energy x i)
  rw [integral_const_mul,integral_const_mul] at j
  exact j

lemma quartic_mean (hd : 0 < d) (v : ambientSpace d) {t : ℝ} (p : 0 < t) :
    let k := t/((d:ℝ)+1)
    k*‖v‖^2-k^3*‖v‖^4 ≤ ⟪v,avgR (fieldR v) t⟫ := by
  let k := t/((d:ℝ)+1)
  have height : 0 < k := by unfold k; positivity
  let y := k*⟪v,avgR (fieldR v) t⟫
  let A := (k*‖v‖)^2
  have j := damping hd v p.le
  dsimp only at j
  rw [← div_mul_eq_mul_div,← div_mul_eq_mul_div] at j
  have e : 0 ≤ y := by unfold y k; linarith [j.1]
  have b : A ≤ y+y^2 := by unfold y A k; linarith [j.2]
  have m : A-A^2 ≤ y := by
    rcases le_total A y with h|h
    · exact (sub_le_self _ (sq_nonneg _)).trans h
    linarith [pow_le_pow_left₀ e h 2]
  apply le_of_mul_le_mul_left _ height
  change k*(k*‖v‖^2-k^3*‖v‖^4) ≤ y
  exact le_trans (le_of_eq (by unfold A; ring : _ = A-A^2)) m

def crossMag (i : Fin N) (x : configuration d N) := ⟪restMag i x,(x i).val⟫
lemma mag_response (hd : 0 < d) {t : ℝ} (p : 0 ≤ t) (i : Fin N) (x : configuration d N) :
    let k := t/((d:ℝ)+1)
    k*‖restMag i x‖^2-k^3*‖restMag i x‖^4 ≤
      conditional (ferro t) (crossMag i) i x := by
  let v := restMag i x
  let C := ferro t x-t*⟪v,(x i).val⟫
  have e (s : unitSphere d) : Real.exp (ferro t (update x i s)) =
      Real.exp C * wt (fieldR v) t s := by
    have j := mag_fields t i x s
    rw [localMag,real_inner_smul_left,inner_sub_right] at j
    rw [wt,fieldR,real_inner_smul_right,← Real.exp_add]
    unfold C v
    congr 1; linarith
  have l (s : unitSphere d) : crossMag i (update x i s) = ⟪v,s.val⟫ := by
    simp [crossMag,restMag,mag_update,v]
  have h := expect_affine (innerSL ℝ v).continuous t 0 1 v
  change expectR (fieldR v) t _ = _ at h
  simp only [one_mul,zero_add,expectR,massR,momentR,smul_eq_mul,mul_one] at h
  unfold conditional
  simp_rw [e,l,mul_assoc]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos C).ne',h]
  rcases p.eq_or_lt with r|r
  · subst t
    simpa [mean,avgR,posR,massR,momentR,wt,fieldR] using (mean_zero hd v).ge
  exact quartic_mean hd v r

lemma mag_sums (x : configuration d N) :
    (∑ i, crossMag i x) = magSq x-N ∧
    (∑ i, ‖restMag i x‖^2) = ((N:ℝ)-2)*magSq x+N := by
  have e : ∑ i, ⟪mag x,(x i).val⟫ = magSq x := by
    rw [← inner_sum]
    exact real_inner_self_eq_norm_sq (mag x)
  constructor
  · simp only [crossMag,restMag,inner_sub_left,real_inner_self_eq_norm_sq,norm_val_eq_one,
      Finset.sum_sub_distrib,e]
    simp
  simp only [restMag,norm_sub_sq_real,norm_val_eq_one,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum,e,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,magSq]
  ring

lemma mag_point (hd : 0 < d) {t : ℝ} (p : 0 ≤ t) (x : configuration d N) :
    let k := t/((d:ℝ)+1)
    k*(((N:ℝ)-2)*magSq x+N)-N*(k^3*(8*((magSq x)^2+1))) ≤
      ∑ i, conditional (ferro t) (crossMag i) i x := by
  let k := t/((d:ℝ)+1)
  have height : 0 ≤ k := by unfold k; positivity
  have h (i) : ‖restMag i x‖^4 ≤ 8*((magSq x)^2+1) := by
    have e : ‖restMag i x‖ ≤ ‖mag x‖+1 := by
      simpa [restMag,norm_val_eq_one] using norm_sub_le (mag x) (x i).val
    have l : ‖restMag i x‖^2 ≤ 2*(‖mag x‖^2+1) := by
      nlinarith [sq_nonneg (‖mag x‖-1),pow_le_pow_left₀ (norm_nonneg _) e 2]
    unfold magSq
    nlinarith [sq_nonneg (‖mag x‖^2-1),pow_le_pow_left₀ (sq_nonneg _) l 2]
  have w := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    (sub_le_sub (le_refl (k*‖restMag i x‖^2))
      (mul_le_mul_of_nonneg_left (h i) (pow_nonneg height 3))).trans (mag_response hd p i x)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,(mag_sums x).2,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  exact w

lemma mag_integrated (hd : 0 < d) {t : ℝ} (p : 0 ≤ t) (N : ℕ) :
    let k := t/((d:ℝ)+1)
    k*(((N:ℝ)-2)*secondMagnetization t d N+N)-N*(k^3*(8*(fourthMagnetization t d N+1))) ≤ secondMagnetization t d N-N := by
  let k := t/((d:ℝ)+1)
  let M := gibbs (ferro (d:=d) (N:=N) t)
  have u := field_continuous (mag_fields (d:=d) (N:=N) t)
  letI : IsProbabilityMeasure M := gibbs_prob u
  have I {f : configuration d N → ℝ} (h : Continuous f) : Integrable f M :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have c (i : Fin N) : Continuous (crossMag (d:=d) i) := by
    unfold crossMag restMag mag total embedX
    fun_prop
  have H (i) := I (cond_c u (c i) i)
  have m := (mag_regular d N).2
  have a := ((I m).const_mul ((N:ℝ)-2)).add (integrable_const (N:ℝ))
  have b := (I (m.pow 2)).add (integrable_const (1:ℝ))
  have j := integral_mono ((a.const_mul k).sub (((b.const_mul 8).const_mul
    (k^3)).const_mul (N:ℝ))) (I (continuous_finset_sum _ fun i _ => cond_c u (c i) i))
    (mag_point hd p)
  erw [integral_finset_sum _ (fun i _ => H i)] at j
  have e (i) : (∫ x, conditional (ferro t) (crossMag i) i x ∂M) =
      ∫ x, crossMag i x ∂M := cond_int u (c i) i
  simp_rw [e] at j
  rw [← integral_finset_sum _ (fun i _ => I (c i))] at j
  simp only [Pi.sub_apply,Pi.add_apply,fun x => (mag_sums x).1] at j
  erw [integral_sub (a.const_mul k) (((b.const_mul 8).const_mul (k^3)).const_mul _),
    integral_sub (I m) (integrable_const _)] at j
  simp only [Pi.add_apply,integral_const_mul] at j
  erw [integral_add ((I m).const_mul _) (integrable_const _),
    integral_add (I (m.pow 2)) (integrable_const _)] at j
  simpa only [integral_const_mul,integral_const,probReal_univ,one_smul] using j

def fourthCost (D r : ℝ) := 4*D^2+16*D/r+1
lemma fourth_cost_bound {V W D r m : ℝ} (p : 0 < r) (n : 1 ≤ m) (height : 0 ≤ V)
    (a : V ≤ (m+1)*D) (b : r*(W-V^2) ≤ (m+1)*(4*V)) :
    W+1 ≤ m^2*fourthCost D r := by
  have l : 0 < m := by linarith
  have h : 0 ≤ D := nonneg_of_mul_nonneg_right (height.trans a) (by linarith : 0 < m+1)
  have e := a.trans (mul_le_mul_of_nonneg_right (by linarith : m+1 ≤ 2*m) h)
  have j := b.trans (mul_le_mul (by linarith : m+1 ≤ 2*m)
    (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 4)) (by positivity) (by positivity))
  have w : W-V^2 ≤ m^2*(16*D/r) := by
    rw [← mul_div_assoc,le_div_iff₀ p]
    linarith
  unfold fourthCost
  nlinarith [pow_le_pow_left₀ height e 2]

lemma finite_rate {V W D q C m : ℝ} (n : 1 ≤ m) (height : 0 ≤ V) (p : 0 ≤ q)
    (a : V ≤ (m+1)*D) (b : W+1 ≤ m^2*C)
    (h : q/m*((m+1-2)*V+(m+1))-(m+1)*((q/m)^3*(8*(W+1))) ≤ V-(m+1)) :
    1 ≤ max (1-q) 0*D+(q*D+8*q^3*C)/m := by
  have l : 0 < m := by linarith
  have r : 0 < m+1 := by linarith
  let A := max (1-q) 0
  have j := mul_le_mul_of_nonneg_right (show 1-q ≤ A from le_max_left _ _) height
  have k := mul_le_mul_of_nonneg_left a (show 0 ≤ A+q/m from
    add_nonneg (le_max_right _ _) (by positivity))
  have w := mul_le_mul_of_nonneg_left b
    (by positivity : 0 ≤ (m+1)*((q/m)^3*8))
  have e : q/m*((m+1-2)*V+(m+1)) = q*V-q/m*V+q/m*(m+1) := by
    field_simp; ring
  rw [e] at h
  have y : m+1 ≤ (A+q/m)*((m+1)*D)+(m+1)*((q/m)^3*8)*(m^2*C) := by
    linarith only [h,j,k,w,mul_nonneg (div_nonneg p l.le) r.le]
  apply le_of_mul_le_mul_left _ r
  rw [mul_one]
  refine y.trans (le_of_eq ?_)
  unfold A
  field_simp
  ring

lemma mag_matrix {t : ℝ} (p : 0 ≤ t) (i j : Fin N) :
    fieldMatrix (localMag (d:=d) (N:=N) t) i j = if i=j then 0 else t := by
  by_cases e : i = j
  · simp [fieldMatrix,e]
  have k (x : configuration d N) (s : unitSphere d) :
      ‖localMag t i (update x j s)-localMag t i x‖ = t*dist (x j) s := by
    unfold localMag restMag
    rw [← smul_sub,update_of_ne e,mag_update,sub_sub_sub_cancel_right]
    unfold restMag
    rw [show mag x-(x j).val+s.val-mag x = s.val-(x j).val by abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg p,dist_comm,Subtype.dist_eq,dist_eq_norm]
  simp only [fieldMatrix,Matrix.of_apply,if_neg e,k]
  let R := Set.range fun height : configuration d N × unitSphere d => t*dist (height.1 j) height.2/dist (height.1 j) height.2
  have b : t ∈ R := by
    refine ⟨(fun _ => pole d,-pole d),?_⟩
    have l : pole d ≠ -pole d := by
      intro h
      have m := congrArg (fun x : unitSphere d => x.val 0) h
      norm_num [pole] at m
    exact mul_div_cancel_right₀ _ (dist_ne_zero.mpr l)
  have m : ∀ r ∈ R, r ≤ t := by
    rintro _ ⟨⟨x,s⟩,rfl⟩
    dsimp only
    by_cases h : x j = s
    · simpa [h] using p
    exact (mul_div_cancel_right₀ _ (dist_ne_zero.mpr h)).le
  exact le_antisymm (csSup_le ⟨t,b⟩ m) (le_csSup ⟨t,m⟩ b)

lemma row_norm {B : couplingMatrix N} {b : ℝ} (p : 0 ≤ b) (h : ∀ i j, 0 ≤ B i j)
    (a : ∀ i, ∑ j, B i j = b) (c : ∀ j, ∑ i, B i j = b) : op B ≤ b := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨v,rfl⟩
  dsimp only
  by_cases height : v = 0
  · simpa [height] using p
  rw [div_le_iff₀ (norm_pos_iff.mpr height)]
  let w := Matrix.toEuclideanLin B v
  have e (x : siteVector N) : ‖x‖^2 = ∑ i, (x i)^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]; simp [sq]
  have k (i) : (w i)^2 ≤ b * ∑ j, B i j * (v j)^2 := by
    have m := Finset.sum_nonneg (s:=Finset.univ) fun j _ =>
      mul_nonneg (h i j) (sq_nonneg (b*v j-w i))
    simp_rw [show ∀ j, B i j*(b*v j-w i)^2 =
        b^2*(B i j*(v j)^2)-2*b*w i*(B i j*v j)+(w i)^2*B i j by intro; ring,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,a] at m
    have l : ∑ j, B i j*v j = w i := rfl
    rw [l] at m
    rcases p.eq_or_lt with r|r
    · have y := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
        (fun j _ => h i j)).mp ((a i).trans r.symm)
      rw [← l,Finset.sum_eq_zero (fun j hj => by rw [y j hj,zero_mul]),← r]; simp
    apply le_of_mul_le_mul_left _ r
    nlinarith
  apply le_of_sq_le_sq _ (mul_nonneg p (norm_nonneg _))
  change ‖w‖^2 ≤ _
  rw [e,mul_pow,e]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => k i).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.sum_mul,c,← Finset.mul_sum,sq b]
  exact le_of_eq (mul_assoc _ _ _).symm

lemma row_eigen {B : couplingMatrix N} {b : ℝ} (n : 0 < N) (p : 0 ≤ b)
    (a : ∀ i, ∑ j, B i j = b) : b ≤ op B := by
  let v : siteVector N := WithLp.toLp 2 fun _ => 1
  have e : Matrix.toEuclideanLin B v = b • v := by
    ext i
    simp [v,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,a]
  have height : v ≠ 0 := by
    intro h
    have m := congrArg (fun w : siteVector N => w ⟨0,n⟩) h
    simp [v] at m
  have k := (op_bound B).2 v
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg p] at k
  exact le_of_mul_le_mul_right k (norm_pos_iff.mpr height)

lemma mag_system (n : 1 < (N:ℝ)) {b : ℝ} (p : 0 ≤ b) :
    system (ferro (d:=d) (N:=N) (b/(N-1:ℝ))) b := by
  let t := b/(N-1:ℝ)
  let B := fieldMatrix (localMag (d:=d) (N:=N) t)
  have l := sub_pos.mpr n
  have h : 0 ≤ t := div_nonneg p l.le
  have a (i) : ∑ j, B i j = b := by
    have w (j) : B i j = t - (if i=j then t else 0) := by
      rw [show B i j = _ from mag_matrix (d:=d) h i j]; split <;> simp
    simp_rw [w,Finset.sum_sub_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_ite_eq,Finset.mem_univ,if_true]
    rw [← sub_one_mul]
    exact mul_div_cancel₀ _ l.ne'
  have e (i j) : B i j = B j i := by simp [B,mag_matrix h,eq_comm]
  have height (i j) : 0 ≤ B i j := by unfold B; rw [mag_matrix h]; split <;> simp [h]
  have k : 0 < N := by exact_mod_cast (zero_lt_one.trans n)
  exact ⟨_,mag_fields t,le_antisymm (row_eigen k p a)
    (row_norm p height a (fun j => (Finset.sum_congr rfl fun i _ => e i j).trans (a j)))⟩

lemma approx_rate (hd : 0 < d) {b r : ℝ} (hb : 0 ≤ b) (p : 0 < r)
    (s : allSizes d b r) (m : ℕ) (n : 1 ≤ (m:ℝ)) :
    let D := (d:ℝ)/r
    let q := b/(d+1)
    1 ≤ max (1-q) 0*D+(q*D+8*q^3*fourthCost D r)/m := by
  let t := b/(m:ℝ)
  have l : 0 < (m:ℝ) := by linarith
  have h : spinLSI (ferro (d:=d) (N:=m+1) t) r := by
    have a := mag_system (d:=d) (N:=m+1) (by push_cast; linarith) hb
    apply s
    simpa [t] using a
  have j := mag_second p h
  have k := mag_fourth p h
  have v := mag_integrated hd (show 0 ≤ t from div_nonneg hb l.le) (m+1)
  dsimp only at v
  push_cast at j k v
  have height : 0 ≤ secondMagnetization t d (m+1) := integral_nonneg fun _ => sq_nonneg _
  have a : secondMagnetization t d (m+1) ≤ (m+1:ℝ)*(d/r) := by
    rw [← mul_div_assoc,le_div_iff₀ p,mul_comm]
    exact j
  rw [show t/((d:ℝ)+1) = b/(d+1)/m by unfold t; ring] at v
  exact finite_rate n height (by positivity) a (fourth_cost_bound p n height a k) v

theorem spins (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b) :
    IsGreatest {r | allSizes d b r} (bound d b) := by
  refine ⟨spins_lower hd b,?_⟩
  intro r s
  change allSizes d b r at s
  by_contra! h
  have p : 0 < r := lt_of_le_of_lt (by unfold bound; positivity) h
  let D := (d:ℝ)/r
  let q := b/(d+1)
  let A := max (1-q) 0*D
  let C := q*D+8*q^3*fourthCost D r
  have j : 0 < 1-A := by
    apply sub_pos.mpr
    unfold A D
    rw [← mul_div_assoc,div_lt_iff₀ p,one_mul,mul_comm]
    exact h
  obtain ⟨m,l⟩ := exists_nat_gt (max 1 (C/(1-A)))
  have a := (le_max_left _ _).trans_lt l
  have k := (div_lt_iff₀ j).mp ((le_max_right _ _).trans_lt l)
  have w : C/m < 1-A := (div_lt_iff₀ (zero_lt_one.trans a)).mpr (by rwa [mul_comm])
  have y : 1 ≤ A+C/m := approx_rate hd hb p s m a.le
  linarith
end Spin
end

end TiltedSphere
