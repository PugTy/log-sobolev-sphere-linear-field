import TiltedSphere.Basic.HeightField
import TiltedSphere.Main.TheoremOne

/-! Perturb discrete log-concave weights with a fixed mean. Show that extremal weights form a geometric progression. -/

noncomputable section
namespace TiltedSphere

section
open Set

namespace HeightField
variable {ι : Type} [Fintype ι]
def fieldScore (x : ι → ℝ) := ∑ i, (x i)^2
lemma field_score_strict {x h : ι → ℝ} (hn : h ≠ 0) :
    2*fieldScore x < fieldScore (x+h) + fieldScore (x-h) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  unfold fieldScore
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro j _
    simp only [Pi.add_apply,Pi.sub_apply]
    nlinarith [sq_nonneg (h j)]
  refine ⟨i,Finset.mem_univ _,?_⟩
  simp only [Pi.add_apply,Pi.sub_apply]
  change h i ≠ 0 at hi
  nlinarith [sq_pos_of_ne_zero hi]

def fieldSplit (K : Set (ι → ℝ)) (x : ι → ℝ) :=
  ∃ h : ι → ℝ, h ≠ 0 ∧ x+h ∈ K ∧ x-h ∈ K

end HeightField
end

section
open Set

namespace HeightField
lemma field_log_loss {p q D : ℝ} (hp : 1/2 ≤ p) (hq : 0 < q)
    (hd : 0 ≤ D) (h : q-p ≤ D/2) : Real.log q ≤ Real.log p + D := by
  have pos : 0 < p := by linarith
  have a := Real.log_le_sub_one_of_pos (div_pos hq pos)
  rw [Real.log_div hq.ne' pos.ne'] at a
  have b : q / p ≤ D + 1 := (div_le_iff₀ pos).mpr (by nlinarith)
  linarith

lemma field_perturb_chord {x y height p q r a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b=1)
    (hp : 1/2 ≤ p) (hq : 1/2 ≤ q) (hr : 1/2 ≤ r)
    (hv : a*x+b*y ≤ height) (hc : -1/2 ≤ c)
    (he : r = a*p+b*q+c*(height-(a*x+b*y))) :
    a*(x+Real.log p)+b*(y+Real.log q) ≤ height+Real.log r := by
  have l := strictConcaveOn_log_Ioi.concaveOn.2
    (show p ∈ Ioi (0:ℝ) from show 0 < p by linarith)
    (show q ∈ Ioi (0:ℝ) from show 0 < q by linarith) ha hb hs
  simp only [smul_eq_mul] at l
  have n : 0 < a*p+b*q := by nlinarith
  have d := sub_nonneg.mpr hv
  have w := field_log_loss hr n d (by nlinarith [mul_nonneg (sub_nonneg.mpr hc) d])
  linarith

end HeightField
end

section
open Set Filter Topology

namespace HeightField
variable {ι : Type} {X p : ι → ℝ}
def fieldChords (X p : ι → ℝ) :=
  ∀ i j k : ι, ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 → X k=a*X i+b*X j →
    p i ^ a * p j ^ b ≤ p k
def fieldLogs (X p : ι → ℝ) :=
  ∀ i j k : ι, ∀ a b : ℝ, 0 < a → 0 < b → a+b=1 → X k=a*X i+b*X j →
    0 < p i → 0 < p j → 0 < p k ∧
    a*Real.log (p i)+b*Real.log (p j) ≤ Real.log (p k)

lemma field_log_iff (hp : ∀ i, 0 ≤ p i) : fieldChords X p ↔ fieldLogs X p := by
  constructor
  · intro h i j k a b ha hb e t u v
    have r := h i j k a b ha hb e t
    have l := Real.rpow_pos_of_pos u a
    have m := Real.rpow_pos_of_pos v b
    refine ⟨lt_of_lt_of_le (mul_pos l m) r,?_⟩
    have height := Real.log_le_log (mul_pos l m) r
    rwa [Real.log_mul l.ne' m.ne',Real.log_rpow u,Real.log_rpow v] at height
  intro h i j k a b ha hb e t
  rcases (hp i).eq_or_lt with u|u
  · rw [← u,Real.zero_rpow ha.ne',zero_mul]; exact hp k
  rcases (hp j).eq_or_lt with v|v
  · rw [← v,Real.zero_rpow hb.ne',mul_zero]; exact hp k
  obtain ⟨w,r⟩ := h i j k a b ha hb e t u v
  have l := Real.rpow_pos_of_pos u a
  have m := Real.rpow_pos_of_pos v b
  rw [← Real.log_le_log_iff (mul_pos l m) w,Real.log_mul l.ne' m.ne',
    Real.log_rpow u,Real.log_rpow v]
  exact r

lemma field_closed_chords (X : ι → ℝ) : IsClosed {p | fieldChords X p} := by
  unfold fieldChords
  simp only [setOf_forall]
  repeat' (apply isClosed_iInter; intro)
  apply isClosed_le _ (continuous_apply _)
  exact ((continuous_apply _).rpow_const (by intros; right; positivity)).mul
    ((continuous_apply _).rpow_const (by intros; right; positivity))

lemma field_log_move (h : fieldLogs X p) (A B C : ℝ) (hc : -1/2 ≤ C)
    (lo : ∀ i, 1/2 ≤ A+B*X i+C*Real.log (p i)) :
    fieldLogs X (fun i => p i*(A+B*X i+C*Real.log (p i))) := by
  let f := fun i => A+B*X i+C*Real.log (p i)
  have fpos (i) : 0 < f i := by unfold f; linarith [lo i]
  intro i j k a b ha hb hs hx u v
  obtain ⟨w,r⟩ := h i j k a b ha hb hs hx
    (pos_of_mul_pos_left u (fpos i).le) (pos_of_mul_pos_left v (fpos j).le)
  refine ⟨mul_pos w (fpos k),?_⟩
  have l := pos_of_mul_pos_left u (fpos i).le
  have m := pos_of_mul_pos_left v (fpos j).le
  change a*Real.log (p i*f i)+b*Real.log (p j*f j) ≤ Real.log (p k*f k)
  rw [Real.log_mul l.ne' (fpos i).ne',Real.log_mul m.ne' (fpos j).ne',
    Real.log_mul w.ne' (fpos k).ne']
  apply field_perturb_chord ha.le hb.le hs (lo i) (lo j) (lo k) r hc
  rw [hx]
  linear_combination -A*hs
end HeightField
end

section
open Set Filter Topology

namespace HeightField
variable {ι : Type} [Fintype ι] {X p : ι → ℝ}
def fieldTotal : (ι → ℝ) →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i
lemma field_total_apply (p : ι → ℝ) : fieldTotal p = ∑ i, p i := by
  simp [fieldTotal,ContinuousLinearMap.sum_apply]
def fieldSlice (X : ι → ℝ) (L : (ι → ℝ) →L[ℝ] ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ fieldChords X p ∧ fieldTotal p = 1 ∧ L p = 0}
variable {L : (ι → ℝ) →L[ℝ] ℝ}
lemma field_compact_slice (X : ι → ℝ) (L : (ι → ℝ) →L[ℝ] ℝ) :
    IsCompact (fieldSlice X L) := by
  have hn : IsClosed {p : ι → ℝ | ∀ i, 0 ≤ p i} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hc : IsClosed (fieldSlice X L) :=
    hn.inter ((field_closed_chords X).inter ((isClosed_eq fieldTotal.continuous continuous_const).inter
      (isClosed_eq L.continuous continuous_const)))
  apply (isCompact_Icc (a:=(0 : ι → ℝ)) (b:=1)).of_isClosed_subset hc
  intro p h
  refine ⟨h.1,fun i => ?_⟩
  have m := h.2.2.1
  rw [field_total_apply] at m
  exact (Finset.single_le_sum (f:=p) (fun j _ => h.1 j) (Finset.mem_univ i)).trans_eq m

lemma field_move_slice (hp : p ∈ fieldSlice X L) {H : ι → ℝ}
    (m : fieldTotal H = 0) (l : L H = 0) {A B C : ℝ}
    (e : ∀ i, H i = p i*(A+B*X i+C*Real.log (p i))) :
    ∀ᶠ s : ℝ in 𝓝 0, p+s • H ∈ fieldSlice X L := by
  have v : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, 1/2 < (1+s*A)+(s*B)*X i+(s*C)*Real.log (p i) := by
    rw [eventually_all]
    intro i
    exact (show Continuous (fun s : ℝ => (1+s*A)+(s*B)*X i+(s*C)*Real.log (p i))
      by fun_prop).continuousAt.eventually (lt_mem_nhds (by norm_num))
  have w : ∀ᶠ s : ℝ in 𝓝 0, -1/2 < s*C :=
    (continuous_id.mul continuous_const).continuousAt.eventually (lt_mem_nhds (by norm_num))
  filter_upwards [v,w] with s h g
  have r : p+s • H = fun i => p i*((1+s*A)+(s*B)*X i+(s*C)*Real.log (p i)) := by
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
    ring
  have n : ∀ i, 0 ≤ (p+s • H) i := by
    rw [r]
    exact fun i => mul_nonneg (hp.1 i) (by linarith [h i])
  refine ⟨n,(field_log_iff n).mpr ?_,by simp [hp.2.2.1,m],by simp [hp.2.2.2,l]⟩
  rw [r]
  exact field_log_move ((field_log_iff hp.1).mp hp.2.1) _ _ _ g.le (fun i => (h i).le)
end HeightField
end

section
open Set Filter Topology

namespace HeightField
variable {ι : Type} [Fintype ι] {X p : ι → ℝ} {L : (ι → ℝ) →L[ℝ] ℝ}
def fieldBlock (X p : ι → ℝ) :=
  (∃ t, ∀ i, 0 < p i → X i = t) ∨
  ∃ a b : ℝ, ∀ i, 0 < p i → p i = Real.exp (a+b*X i)

lemma field_rigid (hp : p ∈ fieldSlice X L) (ns : ¬fieldSplit (fieldSlice X L) p)
    {H : ι → ℝ} (m : fieldTotal H = 0) (l : L H = 0) (A B C : ℝ)
    (e : ∀ i, H i = p i*(A+B*X i+C*Real.log (p i))) : H = 0 := by
  by_contra hn
  have v := field_move_slice hp m l e
  have w : ∀ᶠ s : ℝ in 𝓝 0, p+(-s) • H ∈ fieldSlice X L :=
    (show Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) by simpa using
      (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto).eventually v
  obtain ⟨s,⟨a,b⟩,hs⟩ := (((v.and w).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))).exists
  exact ns ⟨s • H,smul_ne_zero (ne_of_gt hs) hn,a,by simpa [sub_eq_add_neg] using b⟩

lemma field_classify (hp : p ∈ fieldSlice X L) (ns : ¬fieldSplit (fieldSlice X L) p) :
    fieldBlock X p := by
  let Y := fun i => p i*X i
  let partitionFunction := fun i => p i*Real.log (p i)
  have m := hp.2.2.1
  have l := hp.2.2.2
  by_cases h : L Y = 0
  · have height : Y - fieldTotal Y • p = 0 := by
      apply field_rigid hp ns (by simp [m]) (by simp [h,l]) (-fieldTotal Y) 1 0
      intro i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Y]
      ring
    refine Or.inl ⟨fieldTotal Y,?_⟩
    intro i hi
    have e := congrFun height i
    change p i * X i - fieldTotal Y * p i = 0 at e
    exact mul_left_cancel₀ hi.ne' ((sub_eq_zero.mp e).trans (mul_comm _ _))
  let b := L partitionFunction / L Y
  let a := fieldTotal partitionFunction - b * fieldTotal Y
  have r : L partitionFunction = b*L Y := (div_mul_cancel₀ (L partitionFunction) h).symm
  have height : partitionFunction - b • Y - a • p = 0 := by
    apply field_rigid hp ns _ _ (-a) (-b) 1
    · intro i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Y,partitionFunction]
      ring
    · simp [m,a]
    · simp [l,r]
  refine Or.inr ⟨a,b,?_⟩
  intro i hi
  have e := congrFun height i
  change p i * Real.log (p i) - b*(p i*X i) - a*p i = 0 at e
  have u : Real.log (p i) = a+b*X i := by
    apply mul_left_cancel₀ hi.ne'
    linarith
  rw [← u,Real.exp_log hi]

theorem field_discrete (hp : p ∈ fieldSlice X L) (F : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ q ∈ fieldSlice X L, fieldBlock X q ∧ F p ≤ F q := by
  by_contra! h
  obtain ⟨y,hy,my⟩ := (field_compact_slice X L).exists_isMaxOn ⟨p,hp⟩ F.continuous.continuousOn
  have hc := (field_compact_slice X L).inter_right (isClosed_eq F.continuous (continuous_const (y := F y)))
  have hs : Continuous (fieldScore (ι:=ι)) := by unfold fieldScore; fun_prop
  obtain ⟨height,⟨hz,ez⟩,mz⟩ := hc.exists_isMaxOn ⟨y,hy,rfl⟩ hs.continuousOn
  change F height = F y at ez
  have ns : ¬fieldSplit (fieldSlice X L) height := by
    rintro ⟨t,hn,u,v⟩
    have a : F (height+t) ≤ F y := my u
    have b : F (height-t) ≤ F y := my v
    rw [map_add] at a
    rw [map_sub] at b
    have c : fieldScore (height+t) ≤ fieldScore height :=
      mz (show height+t ∈ fieldSlice X L ∩ {w | F w = F y} from
        ⟨u,by rw [mem_setOf_eq,map_add]; linarith⟩)
    have d : fieldScore (height-t) ≤ fieldScore height :=
      mz (show height-t ∈ fieldSlice X L ∩ {w | F w = F y} from
        ⟨v,by rw [mem_setOf_eq,map_sub]; linarith⟩)
    linarith [field_score_strict (x:=height) hn]
  exact (h height hz (field_classify hz ns)).not_ge (ez.symm ▸ (show F p ≤ F y from my hp))
end HeightField
end

end TiltedSphere
