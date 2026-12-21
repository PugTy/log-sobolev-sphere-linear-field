import TiltedSphere.Main.ManySpins
import TiltedSphere.Analysis.Influence
import TiltedSphere.Main.TheoremOne

/-! Control quaternion products by chordal differences. Count shared faces to bound the influence matrix. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
open scoped Quaternion
variable {m P : ℕ}

def linkQ (b : Bool) (x : unitSphere 3) : ℍ := if b then star (quat x) else quat x
def wordQ (p : Fin m → Fin N) (r : Fin m → Bool) (x : configuration 3 N) :=
  (List.ofFn fun j => linkQ (r j) (x (p j))).prod
lemma link_metric (b : Bool) (x y : unitSphere 3) :
    ‖linkQ b x‖ = 1 ∧ ‖linkQ b x-linkQ b y‖ = dist x y := by
  let L := Quaternion.linearIsometryEquivTuple.symm
  have a : ‖quat x‖ = 1 := (L.norm_map x.val).trans (norm_val_eq_one x)
  have e : ‖quat x-quat y‖ = dist x y := by
    rw [Subtype.dist_eq,dist_eq_norm]
    change ‖L x.val-L y.val‖ = _
    rw [← map_sub,L.norm_map]
  cases b <;> simp [linkQ,← star_sub,a,e]

lemma word_norm (p : Fin m → Fin N) (r : Fin m → Bool) (x : configuration 3 N) :
    ‖wordQ p r x‖ = 1 := by
  induction m with
  | zero => simp [wordQ]
  | succ m ih =>
    unfold wordQ
    rw [List.ofFn_succ,List.prod_cons,norm_mul,(link_metric _ _ (pole 3)).1,one_mul]
    exact ih (p ∘ Fin.succ) (r ∘ Fin.succ)

lemma word_away {p : Fin m → Fin N} {i : Fin N} (h : i ∉ range p)
    (r : Fin m → Bool) (x : configuration 3 N) (s : unitSphere 3) : wordQ p r (update x i s) = wordQ p r x := by
  have e (j) : update x i s (p j) = x (p j) :=
    update_of_ne (fun l => h ⟨j,l⟩) _ _
  simp only [wordQ,e]

lemma word_split {p : Fin m → Fin N} (h : Injective p) (r : Fin m → Bool)
    (x : configuration 3 N) (j : Fin m) :
    ∃ A B : ℍ, ‖A‖ = 1 ∧ ‖B‖ = 1 ∧
      ∀ s, wordQ p r (update x (p j) s) = A*linkQ (r j) s*B := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    let P := p ∘ Fin.succ
    let R := r ∘ Fin.succ
    have e (height : configuration 3 N) : wordQ p r height = linkQ (r 0) (height (p 0))*wordQ P R height := by
      simp [wordQ,List.ofFn_succ,P,R,comp_def]
    cases j using Fin.cases with
    | zero =>
      have l : p 0 ∉ range P := by
        rintro ⟨k,w⟩
        exact Fin.succ_ne_zero k (h w)
      refine ⟨1,wordQ P R x,norm_one,word_norm _ _ _,fun s => ?_⟩
      rw [e,update_self,word_away l,one_mul]
    | succ k =>
      obtain ⟨A,B,a,b,w⟩ := ih (h.comp (Fin.succ_injective m)) R k
      have l : p 0 ≠ p k.succ := fun height => Fin.succ_ne_zero k (h height.symm)
      refine ⟨linkQ (r 0) (x (p 0))*A,B,?_,b,fun s => ?_⟩
      · rw [norm_mul,(link_metric _ _ (pole 3)).1,a,one_mul]
      rw [e,update_of_ne l]
      change _ * wordQ P R (update x (P k) s) = _
      rw [w]
      simp only [R,comp_apply,mul_assoc]

lemma word_real (A B : ℍ) (b : Bool) :
    ∃ v : ambientSpace 3, ∀ s : unitSphere 3, (A*linkQ b s*B).re = ⟪v,s.val⟫ := by
  let L := Quaternion.linearIsometryEquivTuple
  refine ⟨L (if b then B*A else star (B*A)),fun s => ?_⟩
  have e : L (quat s) = s.val := L.apply_symm_apply s.val
  have k (q : ℍ) : ⟪L q,s.val⟫ = (q * star (quat s)).re := by
    conv_lhs => rhs; rw [← e]
    rw [L.inner_map_map,Quaternion.inner_def]
  rw [k]
  have w (x y : ℍ) : (x*y).re = (y*x).re := by simp only [Quaternion.re_mul]; ring
  rw [w _ B,← mul_assoc]
  cases b
  · simp only [linkQ,Bool.false_eq_true,if_false]
    rw [← star_mul,Quaternion.re_star,w]
  rfl

def face (p : Fin m → Fin N) (r : Fin m → Bool) (x : configuration 3 N) := (wordQ p r x).re
def represents (p : Fin m → Fin N) (r : Fin m → Bool) (v : Fin N → configuration 3 N → ambientSpace 3) :=
  ∀ i x, (i ∈ range p → ∀ s, face p r (update x i s) = ⟪v i x,s.val⟫) ∧
    (i ∉ range p → v i x = 0)
lemma face_field {p : Fin m → Fin N} (h : Injective p) (r : Fin m → Bool) :
    ∃ v, represents p r v := by
  classical
  have e (i : Fin N) (x : configuration 3 N) : ∃ v : ambientSpace 3,
      (i ∈ range p → ∀ s, face p r (update x i s) = ⟪v,s.val⟫) ∧
      (i ∉ range p → v = 0) := by
    by_cases height : i ∈ range p
    · obtain ⟨j,rfl⟩ := height
      obtain ⟨A,B,_,_,w⟩ := word_split h r x j
      obtain ⟨v,l⟩ := word_real A B (r j)
      exact ⟨v,fun _ s => by rw [face,w,l],fun n => (n ⟨j,rfl⟩).elim⟩
    exact ⟨0,fun j => (height j).elim,fun _ => rfl⟩
  choose v a using e
  exact ⟨v,a⟩

lemma face_chord {p : Fin m → Fin N} (h : Injective p) (r : Fin m → Bool)
    (x : configuration 3 N) (i : Fin N) (s : unitSphere 3) :
    |(wordQ p r (update x i s)).re-(wordQ p r x).re| ≤ dist s (x i) := by
  by_cases height : i ∈ range p
  · obtain ⟨j,rfl⟩ := height
    obtain ⟨A,B,a,b,w⟩ := word_split h r x j
    have e := w (x (p j))
    rw [update_eq_self] at e
    let L := Quaternion.linearIsometryEquivTuple
    have l (q : ℍ) : |q.re| ≤ ‖q‖ := by
      change |L q 0| ≤ _
      simpa using PiLp.norm_apply_le (L q) 0
    rw [w,e,← Quaternion.re_sub]
    apply (l _).trans
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,a,b,one_mul,mul_one,(link_metric _ _ _).2]
  rw [word_away height,sub_self,abs_zero]
  exact dist_nonneg
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
open scoped Quaternion
variable {m P : ℕ}

open scoped Classical
def shares (p : Fin m → Fin N) (i j : Fin N) : ℝ :=
  if i ∈ range p ∧ j ∈ range p ∧ i ≠ j then 1 else 0
lemma face_mixed {p : Fin m → Fin N} {r : Fin m → Bool} {v : Fin N → configuration 3 N → ambientSpace 3}
    (l : Injective p) (h : represents p r v) {i j : Fin N} (e : i ≠ j)
    (x : configuration 3 N) (s : unitSphere 3) :
    ‖v i (update x j s)-v i x‖ ≤ shares p i j*dist s (x j) := by
  by_cases height : i ∈ range p
  · obtain ⟨y,a⟩ := test_direction (v i (update x j s)-v i x)
    rw [← a,inner_sub_left,← (h i _).1 height,← (h i _).1 height,update_comm e.symm]
    by_cases w : j ∈ range p
    · have b := face_chord l r (update x i y) j s
      rw [update_of_ne e.symm] at b
      simp only [shares,height,w,e,ne_eq,not_false_eq_true,and_self,if_true,one_mul]
      exact (le_abs_self _).trans b
    simp [face,word_away w,shares,w]
  simp [shares,height,(h i _).2 height]

lemma shares_row {p : Fin m → Fin N} (h : Injective p) (i : Fin N) :
    ∑ j, shares p i j = if i ∈ range p then (m:ℝ)-1 else 0 := by
  by_cases height : i ∈ range p
  · let T := Finset.univ.image p
    have e (j) : j ∈ T ↔ j ∈ range p := by simp [T,Set.mem_range]
    have w (j) : shares p i j = if j ∈ T.erase i then (1:ℝ) else 0 := by
      simp [shares,height,e,ne_comm,and_comm]
    simp_rw [w,← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
      Finset.card_erase_of_mem ((e i).2 height),if_pos height]
    have c : T.card = m := (Finset.card_image_of_injective _ h).trans (by simp)
    have l : 1 ≤ T.card := Finset.card_pos.mpr ⟨i,(e i).2 height⟩
    rw [nsmul_eq_mul,mul_one,Nat.cast_sub l,c,Nat.cast_one]
  simp [shares,height]
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma row_bound {B : couplingMatrix N} {b : ℝ} (p : 0 ≤ b) (h : ∀ i j, 0 ≤ B i j)
    (a : ∀ i, ∑ j, B i j ≤ b) (c : ∀ j, ∑ i, B i j ≤ b) : op B ≤ b := by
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
      Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at m
    have l : ∑ j, B i j*v j = w i := rfl
    rw [l] at m
    rcases p.eq_or_lt with r|r
    · have y := (Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
        (fun j _ => h i j)).mp (le_antisymm ((a i).trans_eq r.symm) (Finset.sum_nonneg fun j _ => h i j))
      rw [← l,Finset.sum_eq_zero (fun j hj => by rw [y j hj,zero_mul]),← r]; simp
    apply le_of_mul_le_mul_left _ r
    linarith [mul_le_mul_of_nonneg_left (a i) (sq_nonneg (w i))]
  apply le_of_sq_le_sq _ (mul_nonneg p (norm_nonneg _))
  change ‖w‖^2 ≤ _
  rw [e,mul_pow,e]
  apply (Finset.sum_le_sum (s:=Finset.univ) fun i _ => k i).trans
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [sq b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ p
  conv_rhs => rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (c j) (sq_nonneg _)
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
open scoped Quaternion
variable {m P : ℕ}
variable {p : Fin P → Fin m → Fin N} {rev : Fin P → Fin m → Bool}
variable {v : Fin P → Fin N → configuration 3 N → ambientSpace 3} {β : ℝ}
open scoped Classical

def faceMat (p : Fin P → Fin m → Fin N) (β : ℝ) : couplingMatrix N :=
  Matrix.of fun i j => β*∑ a, shares (p a) i j
lemma face_op (h : ∀ a, Injective (p a)) (hm : 1 ≤ m)
    (deg : ∀ i, (Finset.univ.filter fun a => i ∈ range (p a)).card ≤ 6)
    (height : 0 ≤ β) : op (faceMat p β) ≤ 6*((m:ℝ)-1)*β := by
  have l : 0 ≤ (m:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have w (i) : ∑ j, faceMat p β i j ≤ 6*((m:ℝ)-1)*β := by
    simp only [faceMat,Matrix.of_apply]
    rw [← Finset.mul_sum,Finset.sum_comm]
    simp_rw [fun a => shares_row (h a) i]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm β]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast deg i) l) height
  have e (i j) : faceMat p β i j = faceMat p β j i := by
    simp only [faceMat,Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    simp [shares,ne_comm,and_left_comm]
  apply row_bound (by positivity) _ w
  · exact fun j => (Finset.sum_congr rfl fun i _ => e i j).trans_le (w j)
  intro i j
  exact mul_nonneg height (Finset.sum_nonneg fun a _ => by unfold shares; split <;> norm_num)
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
open scoped Quaternion
variable {m P : ℕ}

lemma face_affine {p : Fin m → Fin N} {r : Fin m → Bool} {v : Fin N → configuration 3 N → ambientSpace 3}
    (h : represents p r v) : fields (face p r) v := by
  intro i x s
  by_cases height : i ∈ range p
  · have j := (h i x).1 height
    have e := j (x i)
    rw [update_eq_self] at e
    rw [j,e,inner_sub_right]
  simp [face,word_away height,(h i x).2 height]
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
open scoped Quaternion
variable {m P : ℕ}
variable {p : Fin P → Fin m → Fin N} {rev : Fin P → Fin m → Bool}
variable {v : Fin P → Fin N → configuration 3 N → ambientSpace 3} {β : ℝ}
open scoped Classical

def gaugeH (u : Fin N → ambientSpace 3) (β : ℝ) (v : Fin P → Fin N → configuration 3 N → ambientSpace 3)
    (i : Fin N) (x : configuration 3 N) := u i+β • ∑ a, v a i x
lemma gauge_fields (u : Fin N → ambientSpace 3) (β : ℝ) (w : ∀ a, represents (p a) (rev a) (v a)) :
    fields (wilson p rev u β) (gaugeH u β v) := by
  intro i x s
  have j : (∑ k, ⟪u k,(update x i s k).val⟫)-(∑ k, ⟪u k,(x k).val⟫) =
      ⟪u i,s.val-(x i).val⟫ := by
    rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · rw [update_self,inner_sub_right]
    · intro k _ h; simp [h]
    simp
  have l := Finset.sum_congr (s₁:=Finset.univ) rfl fun a _ => face_affine (w a) i x s
  rw [Finset.sum_sub_distrib,← sum_inner] at l
  unfold wilson gaugeH
  rw [add_sub_add_comm,j,inner_add_left,real_inner_smul_left,← l,mul_sub]
  rfl

lemma gauge_influences (u : Fin N → ambientSpace 3) (height : 0 ≤ β) (h : ∀ a, Injective (p a))
    (w : ∀ a, represents (p a) (rev a) (v a)) :
    influences (gaugeH u β v) (faceMat p β) := by
  refine ⟨fun i => by simp [faceMat,shares],fun i j => ?_,?_⟩
  · exact mul_nonneg height (Finset.sum_nonneg fun a _ => by unfold shares; split <;> norm_num)
  intro i j e x s
  simp only [gaugeH,add_sub_add_left_eq_sub,← smul_sub,← Finset.sum_sub_distrib,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg height,faceMat,Matrix.of_apply]
  rw [mul_assoc,Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun a _ => face_mixed (h a) (w a) e x s)) height
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}

lemma lower_of_bounds (hd : 0 < d) {h : Fin N → configuration d N → ambientSpace d} {B : couplingMatrix N}
    (A : fields U h) (e : influences h B) : spinLSI U (bound d (op B)) := by
  intro F c
  let b := op B
  have u := field_continuous A
  letI := gibbs_prob u
  change bound d b * prodEnt (gibbs U) (sqX F) ≤
    2 * ∫ x, ∑ i, siteEnergy F i x ∂gibbs U
  unfold bound
  rcases le_total (1-b/(d+1)) 0 with j|j
  · rw [max_eq_right j,mul_zero,zero_mul]
    exact mul_nonneg (by norm_num) (integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg _)
  rw [max_eq_left j]
  exact spin_of_factor hd A (factor_of_bounds hd A e u) F c
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}
open Function
variable {N : ℕ} {U f g : configuration d N → ℝ} {μ : Measure (configuration d N)}
open scoped Quaternion
variable {m P : ℕ}

lemma entropy_zero [IsProbabilityMeasure μ] (c : Continuous f) (p : ∀ x, 0 ≤ f x) :
    0 ≤ prodEnt μ f := by
  have j := (ent_c (μ:=μ) c).continuousWithinAt (s:=Ioi 0) (x:=0)
  suffices h : 0 ≤ prodEnt μ (fun x => f x+0) by simpa using h
  apply ge_of_tendsto j
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact entropy_nn ⟨c.add continuous_const,fun x => add_pos_of_nonneg_of_pos (p x) ht⟩

theorem gauge (hm : m = 4 ∨ m = 3) (p : Fin P → Fin m → Fin N)
    (hp : ∀ a, Injective (p a))
    (deg : ∀ i, (Finset.univ.filter fun a => i ∈ Set.range (p a)).card ≤ 6)
    (rev : Fin P → Fin m → Bool) (u : Fin N → ambientSpace 3) (β : ℝ)
    (hβ : 0 ≤ β) (_ht : 6*((m:ℝ)-1)*β < 4) :
    spinLSI (wilson p rev u β) (3*(1-6*((m:ℝ)-1)*β/4)) := by
  choose v w using fun a => face_field (hp a) (rev a)
  have a := gauge_fields u β w
  have b := gauge_influences u hβ hp w
  have l := face_op hp (by omega) deg hβ
  have k := lower_of_bounds (by decide : 0 < 3) a b
  letI := gibbs_prob (field_continuous a)
  intro F c
  obtain ⟨_,j⟩ := sq_lip c
  have e : 3*(1-6*((m:ℝ)-1)*β/4) ≤ bound 3 (op (faceMat p β)) := by
    unfold bound
    norm_num
    left
    linarith
  exact (mul_le_mul_of_nonneg_right e (entropy_zero j.continuous
    (fun x => sq_nonneg _))).trans (k F c)
end Spin
end

end TiltedSphere
