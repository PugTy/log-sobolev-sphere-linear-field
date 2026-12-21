import TiltedSphere.Analysis.Conditional
import TiltedSphere.Main.Tilt
import TiltedSphere.Analysis.Iteration
import TiltedSphere.Main.TheoremOne

/-! Measure the variation of each conditional log mean. Bound the Euclidean norm of the coordinate Lipschitz constants. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

def fields (U : configuration d N → ℝ) (h : Fin N → configuration d N → ambientSpace d) :=
  ∀ i x (s : unitSphere d), U (update x i s)-U x = ⟪h i x,s.val-(x i).val⟫
lemma cond_log {h : Fin N → configuration d N → ambientSpace d} (a : fields U h) (p : good f)
    (i : Fin N) (x : configuration d N) :
    Real.log (conditional U f i x) =
    logTilt (h i x) (fun s => Real.log (f (update x i s))) := by
  let c := U x-⟪h i x,(x i).val⟫
  have e (s : unitSphere d) : Real.exp (U (update x i s)) = Real.exp c * Real.exp ⟪h i x,s.val⟫ := by
    have j := a i x s
    rw [inner_sub_right] at j
    rw [← Real.exp_add]
    unfold c
    congr 1
    linarith
  unfold conditional logTilt
  simp_rw [e,Real.exp_add,Real.exp_log (p.2 _),mul_assoc]
  rw [integral_const_mul,integral_const_mul,mul_div_mul_left _ _ (Real.exp_pos c).ne']

lemma tilt_change (a : ambientSpace d) {u v : unitSphere d → ℝ} (p : Continuous u) (q : Continuous v)
    {t : ℝ} (h : ∀ s, |u s-v s| ≤ t) : |logTilt a u-logTilt a v| ≤ t := by
  let I := fun w : unitSphere d → ℝ => ∫ s, Real.exp (⟪a,s.val⟫+w s) ∂sigma d
  have c {w : unitSphere d → ℝ} (e : Continuous w) :
      Continuous (fun s : unitSphere d => Real.exp (⟪a,s.val⟫+w s)) := by fun_prop
  have b {w : unitSphere d → ℝ} (e : Continuous w) : 0 < I w :=
    integral_pos_of_integrable_nonneg_nonzero (c e) (cont_int (c e))
      (fun _ => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
  have r {w height : unitSphere d → ℝ} (e : Continuous w) (j : Continuous height)
      (k : ∀ s, w s-height s ≤ t) : logTilt a w-logTilt a height ≤ t := by
    have l : I w ≤ Real.exp t * I height := by
      unfold I
      rw [← integral_const_mul]
      apply integral_mono (cont_int (c e)) ((cont_int (c j)).const_mul _)
      intro s
      dsimp only
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [k s]
    have m := Real.log_le_log (b e) l
    rw [Real.log_mul (Real.exp_pos _).ne' (b j).ne',Real.log_exp] at m
    have y {w : unitSphere d → ℝ} (o : Continuous w) :
        logTilt a w = Real.log (I w)-Real.log (I 0) := by
      simpa [logTilt,I] using Real.log_div (b o).ne' (b (w:=0) continuous_const).ne'
    rw [y e,y j]
    linarith
  exact abs_sub_le_iff.mpr ⟨r p q fun s => (abs_sub_le_iff.mp (h s)).1,
    r q p fun s => (abs_sub_le_iff.mp (h s)).2⟩

def influences (h : Fin N → configuration d N → ambientSpace d) (B : couplingMatrix N) :=
  (∀ i, B i i = 0) ∧ (∀ i j, 0 ≤ B i j) ∧
  ∀ i j, i ≠ j → ∀ x y, ‖h i (update x j y)-h i x‖ ≤ B i j*dist y (x j)
def log_control (h : Fin N → configuration d N → ambientSpace d) (D : ℝ) :=
  ∀ i x y (g : unitSphere d → ℝ) (L : ℝ), 0 ≤ L →
    (∀ s t, |g s - g t| ≤ L * dist s t) →
    |logTilt (h i x) g - logTilt (h i y) g| ≤ L/D*‖h i x-h i y‖

lemma uniform_control (hd : 0 < d) (h : Fin N → configuration d N → ambientSpace d) :
    log_control h (d+1) :=
  fun i x y g L p w => (tilt hd g L p w (h i x) (h i y)).2

lemma site_lip_at {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    {D : ℝ} (pos : 0 < D) (ctl : log_control h D)
    {B : couplingMatrix N} (b : influences h B) (p : good f) {v : siteVector N}
    (t : ∀ i, 0 ≤ v i) (l : coordLip (Real.log ∘ f) v)
    {i j : Fin N} (e : i ≠ j) (x : configuration d N) (y : unitSphere d) :
    |Real.log (conditional U f i (update x j y))-Real.log (conditional U f i x)| ≤
      (v j+v i*B i j/D)*dist y (x j) := by
  let F := fun (height : configuration d N) (s : unitSphere d) => Real.log (f (update height i s))
  have c (height) : Continuous (F height) :=
    (p.1.log fun w => (p.2 w).ne').comp
      ((continuous_update (A:=fun _ : Fin N => unitSphere d) i).comp
        ((continuous_const (y:=height)).prodMk continuous_id))
  have w (s r : unitSphere d) : |F x s-F x r| ≤ v i*dist s r := by
    simpa [F] using l i (update x i r) s
  have k (s : unitSphere d) : |F (update x j y) s-F x s| ≤ v j*dist y (x j) := by
    simpa [F,update_comm e.symm y s x,e.symm] using l j (update x i s) y
  rw [cond_log a p,cond_log a p]
  refine (abs_sub_le _ (logTilt (h i (update x j y)) (F x)) _).trans ?_
  have m := ctl i (update x j y) x _ _ (t i) w
  have n := m.trans (mul_le_mul_of_nonneg_left (b.2.2 i j e x y)
    (div_nonneg (t i) (by positivity)))
  exact (add_le_add (tilt_change _ (c _) (c _) k) n).trans (le_of_eq (by ring))

lemma site_lip (hd : 0 < d) {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    {B : couplingMatrix N} (b : influences h B) (p : good f) {v : siteVector N}
    (t : ∀ i, 0 ≤ v i) (l : coordLip (Real.log ∘ f) v)
    {i j : Fin N} (e : i ≠ j) (x : configuration d N) (y : unitSphere d) :
    |Real.log (conditional U f i (update x j y))-Real.log (conditional U f i x)| ≤
      (v j+v i*B i j/(d+1))*dist y (x j) :=
  site_lip_at a (by positivity : 0 < (d:ℝ)+1) (uniform_control hd h) b p t l e x y

def nextAt (D : ℝ) (α : ℝ) (B : couplingMatrix N) (v : siteVector N) : siteVector N :=
  WithLp.toLp 2 fun j => (((N:ℝ)-1)*v j+(∑ i, v i*B i j)/D)/α
lemma score_lip_at {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    {D : ℝ} (pos : 0 < D) (ctl : log_control h D)
    {B : couplingMatrix N} (b : influences h B) (p : good f) {v : siteVector N}
    (t : ∀ i, 0 ≤ v i) (l : coordLip (Real.log ∘ f) v)
    {α : ℝ} (height : 0 < α) (s : step U α f g) : coordLip (Real.log ∘ g) (nextAt D α B v) := by
  obtain ⟨_,_,C,k⟩ := s
  intro j x y
  let R := Finset.univ.erase j
  let F := fun i => Real.log (conditional U f i (update x j y))-Real.log (conditional U f i x)
  have e : α*(Real.log (g (update x j y))-Real.log (g x)) = ∑ i ∈ R, F i := by
    rw [show (∑ i ∈ R, F i) = ∑ i, F i by
      unfold R; rw [Finset.sum_erase_eq_sub (Finset.mem_univ j)]; simp [F,cond_fix]]
    simp only [F,Finset.sum_sub_distrib]
    change _ = score U f _ - score U f _
    rw [k,k]; ring
  change _ ≤ (_/α)*dist y (x j)
  rw [div_mul_eq_mul_div,le_div_iff₀ height,mul_comm,← abs_of_pos height,← abs_mul]
  simp only [comp_apply,e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi =>
    site_lip_at a pos ctl b p t l (Finset.mem_erase.mp hi).1 x y).trans ?_)
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_const,
    nsmul_eq_mul,show (∑ i ∈ R, v i*B i j) = ∑ i, v i*B i j by
      unfold R; rw [Finset.sum_erase_eq_sub (Finset.mem_univ j),b.1,mul_zero,sub_zero]]
  have hj : 0 < N := Fin.pos j
  rw [Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,
    Nat.cast_sub (show 1 ≤ N from hj),Nat.cast_one]

def nextV (d : ℕ) (α : ℝ) (B : couplingMatrix N) (v : siteVector N) : siteVector N :=
  nextAt (d+1) α B v
lemma score_lip (hd : 0 < d) {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    {B : couplingMatrix N} (b : influences h B) (p : good f) {v : siteVector N}
    (t : ∀ i, 0 ≤ v i) (l : coordLip (Real.log ∘ f) v)
    {α : ℝ} (height : 0 < α) (s : step U α f g) : coordLip (Real.log ∘ g) (nextV d α B v) :=
  score_lip_at a (by positivity : 0 < (d:ℝ)+1) (uniform_control hd h) b p t l height s

lemma op_bound (B : couplingMatrix N) :
    0 ≤ op B ∧ ∀ v : siteVector N, ‖Matrix.toEuclideanLin B v‖ ≤ op B * ‖v‖ := by
  let T := (Matrix.toEuclideanLin B).toContinuousLinearMap
  have j (v : siteVector N) : ‖Matrix.toEuclideanLin B v‖ / ‖v‖ ≤ op B := by
    unfold op
    simp_rw [← Matrix.toEuclideanLin_apply]
    apply le_csSup _ (mem_range_self v)
    refine ⟨‖T‖,?_⟩
    rintro _ ⟨w,rfl⟩
    by_cases h : w = 0
    · simp only [h,norm_zero,div_zero]; exact norm_nonneg _
    exact (div_le_iff₀ (norm_pos_iff.mpr h)).mpr (T.le_opNorm w)
  refine ⟨by simpa using j 0,fun v => ?_⟩
  by_cases e : v = 0
  · simp [e]
  exact (div_le_iff₀ (norm_pos_iff.mpr e)).mp (j v)

lemma dual_bound (B : couplingMatrix N) (v w : siteVector N) :
    (∑ j, (∑ i, v i*B i j)*w j) ≤ ‖v‖*(op B*‖w‖) := by
  have e : (∑ j, (∑ i, v i*B i j)*w j) = ⟪v,Matrix.toEuclideanLin B w⟫ := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm,PiLp.inner_apply,Matrix.toEuclideanLin_apply]
    simp [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]
  rw [e]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((op_bound B).2 w) (norm_nonneg _)))

def thresholdAt (D : ℝ) (B : couplingMatrix N) := (N:ℝ)-1+op B/D
lemma rate_at {D : ℝ} (pos : 0 < D) (B : couplingMatrix N) (v : siteVector N) {α : ℝ} (a : 0 < α)
    (n : 1 ≤ (N:ℝ)) : ‖nextAt D α B v‖ ≤ thresholdAt D B/α*‖v‖ := by
  let w := nextAt D α B v
  have t := sub_nonneg.mpr n
  have p := (op_bound B).1
  by_cases height : w = 0
  · change ‖w‖ ≤ _
    rw [height,norm_zero]
    unfold thresholdAt
    positivity
  have e (x y : siteVector N) : (∑ i, x i*y i) = ⟪x,y⟫ := by
    rw [PiLp.inner_apply]; simp [mul_comm]
  have k (j) : α*(w j*w j) = ((N:ℝ)-1)*(v j*w j)+
      ((∑ i, v i*B i j)*w j)/D := by
    rw [← mul_assoc,show α*w j = ((N:ℝ)-1)*v j+(∑ i, v i*B i j)/D
      from mul_div_cancel₀ _ a.ne']
    ring
  have m := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => k j)
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,
    e w w,e v w,real_inner_self_eq_norm_sq] at m
  rw [div_mul_eq_mul_div,le_div_iff₀ a]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr height)
  rw [show ‖w‖*α*‖w‖ = α*‖w‖^2 by ring,m]
  have j := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (abs_real_inner_le_norm v w)) t
  exact (add_le_add j (div_le_div_of_nonneg_right (dual_bound B v w)
    (by positivity : 0 ≤ D))).trans (le_of_eq (by unfold thresholdAt; ring))

def threshold (d : ℕ) (B : couplingMatrix N) := (N:ℝ)-1+op B/(d+1)
lemma rate_bound (d : ℕ) (B : couplingMatrix N) (v : siteVector N) {α : ℝ} (a : 0 < α)
    (n : 1 ≤ (N:ℝ)) : ‖nextV d α B v‖ ≤ threshold d B/α*‖v‖ :=
  rate_at (by positivity : 0 < (d:ℝ)+1) B v a n

def basisSite (k : Fin (d+1)) : unitSphere d :=
  ⟨EuclideanSpace.single k 1,by simp⟩
lemma field_entry {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    (i : Fin N) (x : configuration d N) (k : Fin (d+1)) :
    h i x k = (U (update x i (basisSite k))-U (update x i (-basisSite k)))/2 := by
  have j := a i x (basisSite k)
  have l := a i x (-basisSite k)
  simp [basisSite,inner_sub_right,EuclideanSpace.inner_single_right] at j l
  unfold basisSite
  linarith

lemma field_continuous {h : Fin N → configuration d N → ambientSpace d} (a : fields U h) : Continuous U := by
  suffices w : ∀ s : Finset (Fin N), ∀ g : configuration d N → configuration d N, Continuous g →
      (∀ j, j ∉ s → ∀ x y, g x j = g y j) → Continuous (U ∘ g) by
    exact w Finset.univ id continuous_id (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro g _ l
    have e : U ∘ g = fun _ => U (g (fun _ => pole d)) :=
      funext fun x => congrArg U (funext fun j => l j (by simp) _ _)
    rw [e]; exact continuous_const
  | @insert i s hi ih =>
    intro g c l
    let V := fun (y : unitSphere d) (x : configuration d N) => update (g x) i y
    have m (y) : Continuous (U ∘ V y) := by
      refine ih _ ((continuous_update i).comp (c.prodMk continuous_const)) ?_
      intro j hj x height
      by_cases e : j = i
      · subst j; simp [V]
      simpa [V,e] using l j (by simp [e,hj]) x height
    let height := V (pole d)
    have k (j) : Continuous (fun x => h i (height x) j) := by
      simp_rw [field_entry a]
      simp only [height,V,update_idem]
      exact ((m _).sub (m _)).div_const _
    have e : U ∘ g = fun x => U (height x) +
        ∑ j, h i (height x) j*((g x i).val j-(pole d).val j) := by
      funext x
      have r := a i (height x) (g x i)
      rw [← coord_pair] at r
      simp [height,V] at r ⊢
      linarith
    rw [e]
    apply (m (pole d)).add
    exact continuous_finset_sum _ fun j _ => (k j).mul
      ((by fun_prop : Continuous (fun x => (g x i).val j)).sub continuous_const)

lemma test_direction (x : ambientSpace d) : ∃ s : unitSphere d, ⟪x,s.val⟫ = ‖x‖ := by
  by_cases height : x = 0
  · exact ⟨pole d,by simp [height]⟩
  have p := norm_pos_iff.mpr height
  refine ⟨⟨‖x‖⁻¹ • x,Metric.mem_sphere.mpr ?_⟩,?_⟩
  · rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']
  change ⟪x,‖x‖⁻¹ • x⟫ = _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,inv_mul_cancel₀ p.ne',one_mul]

lemma opposite_field {h : Fin N → configuration d N → ambientSpace d} (a : fields U h)
    (i : Fin N) (x : configuration d N) (s : unitSphere d) :
    U (update x i s)-U (update x i (-s)) = 2*⟪h i x,s.val⟫ := by
  have j := a i x s
  have k := a i x (-s)
  simp [inner_sub_right] at j k
  linarith

lemma uniform_field {h : Fin N → configuration d N → ambientSpace d} (a : fields U h) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x y, |U (update x i y)-U x| ≤ M*dist y (x i) := by
  obtain ⟨M,k⟩ := isCompact_univ.exists_bound_of_continuousOn (field_continuous a).continuousOn
  have b (x) : |U x| ≤ M := by simpa using k x (mem_univ x)
  refine ⟨M,(abs_nonneg _).trans (b (fun _ => pole d)),?_⟩
  intro i x y
  obtain ⟨s,e⟩ := test_direction (h i x)
  have j := opposite_field a i x s
  rw [e] at j
  have w : ‖h i x‖ ≤ M := by
    linarith [(abs_le.mp (b (update x i s))).2,(abs_le.mp (b (update x i (-s)))).1]
  rw [a i x y,Subtype.dist_eq,dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right w (norm_nonneg _))

def fieldMatrix (h : Fin N → configuration d N → ambientSpace d) : couplingMatrix N :=
  Matrix.of fun i j => if i = j then 0 else
    sSup (Set.range fun p : configuration d N × unitSphere d =>
      ‖h i (update p.1 j p.2) - h i p.1‖ / dist (p.1 j) p.2)
lemma field_influence {h : Fin N → configuration d N → ambientSpace d} (a : fields U h) :
    influences h (fieldMatrix h) := by
  obtain ⟨M,p,k⟩ := uniform_field a
  have b (i j : Fin N) (e : i ≠ j) (x : configuration d N) (y : unitSphere d) :
      ‖h i (update x j y)-h i x‖ / dist (x j) y ≤ fieldMatrix h i j := by
    simp only [fieldMatrix,Matrix.of_apply,if_neg e]
    refine le_csSup ?_ ⟨(x,y),rfl⟩
    refine ⟨M,?_⟩
    rintro _ ⟨⟨height,s⟩,rfl⟩
    dsimp only
    by_cases u : height j = s
    · simpa [u] using p
    rw [div_le_iff₀ (dist_pos.mpr u),dist_comm]
    obtain ⟨r,l⟩ := test_direction (h i (update height j s)-h i height)
    rw [inner_sub_left] at l
    have m (t : unitSphere d) := k j (update height i t) s
    simp only [update_comm e,update_of_ne e.symm] at m
    linarith [(abs_le.mp (m r)).2,(abs_le.mp (m (-r))).1,
      opposite_field a i (update height j s) r,opposite_field a i height r]
  refine ⟨fun i => by simp [fieldMatrix],?_,?_⟩
  · intro i j
    by_cases e : i = j
    · simp [fieldMatrix,e]
    exact (div_nonneg (norm_nonneg _) dist_nonneg).trans
      (b i j e (fun _ => pole d) (pole d))
  intro i j e x y
  by_cases u : x j = y
  · subst y; simp
  rw [dist_comm]
  exact (div_le_iff₀ (dist_pos.mpr u)).mp (b i j e x y)
end Spin
end

end TiltedSphere
