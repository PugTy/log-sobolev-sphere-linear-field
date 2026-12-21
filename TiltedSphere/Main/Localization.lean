import TiltedSphere.Analysis.Discrete
import TiltedSphere.Main.TheoremOne

/-! Replace geometric cell weights by exponential densities. Control the limiting moments on shrinking and nondegenerate intervals. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace HeightField
def fieldMassCell (l r k : ℝ) := ∫ x in l..r, Real.exp (k*x)
lemma field_cell_pos {l r : ℝ} (h : l < r) (k : ℝ) : 0 < fieldMassCell l r k :=
  intervalIntegral.integral_pos h (by fun_prop) (fun _ _ => (Real.exp_pos _).le)
    ⟨l,left_mem_Icc.mpr h.le,Real.exp_pos _⟩
lemma field_cell_shift (l h k : ℝ) :
    fieldMassCell l (l+h) k = Real.exp (k*l)*fieldMassCell 0 h k := by
  have e := intervalIntegral.integral_comp_add_left (a:=0) (b:=h)
    (fun x => Real.exp (k*x)) l
  simp only [add_zero,mul_add,Real.exp_add,intervalIntegral.integral_const_mul] at e
  exact e.symm

def fieldOsc (a b h ε : ℝ) (F : ℝ → ℝ) :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x-y| ≤ h → |F x-F y| ≤ ε
lemma field_cell_error {a b h ε l : ℝ} {F : ℝ → ℝ} (k : ℝ)
    (cf : ContinuousOn F (Icc a b)) (o : fieldOsc a b h ε F)
    (hl : a ≤ l) (hh : 0 ≤ h) (hr : l+h ≤ b) :
    |(∫ x in l..l+h, F x*Real.exp (k*x))-F l*fieldMassCell l (l+h) k| ≤
      ε * fieldMassCell l (l+h) k := by
  have u : l ≤ l+h := by linarith
  have s : Icc l (l+h) ⊆ Icc a b := Icc_subset_Icc hl hr
  have m := s (left_mem_Icc.mpr u)
  have w (x) (hx : x ∈ Icc l (l+h)) := abs_le.mp (o x (s hx) l m
    (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]))
  have t : IntervalIntegrable (fun x => F x*Real.exp (k*x)) volume l (l+h) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le u]
    exact (cf.mono s).mul (by fun_prop)
  have c (height : ℝ) : IntervalIntegrable (fun x => height*Real.exp (k*x)) volume l (l+h) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have low := intervalIntegral.integral_mono_on u (c (F l-ε)) t
    (fun x hx => mul_le_mul_of_nonneg_right (by linarith [(w x hx).1]) (Real.exp_pos _).le)
  have high := intervalIntegral.integral_mono_on u t (c (F l+ε))
    (fun x hx => mul_le_mul_of_nonneg_right (by linarith [(w x hx).2]) (Real.exp_pos _).le)
  rw [intervalIntegral.integral_const_mul] at low high
  unfold fieldMassCell
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
def fieldSite (a h : ℝ) (i : ℕ) := a+i*h
variable {a b h ε : ℝ} {m n : ℕ} {F : ℝ → ℝ}
lemma field_next (a h : ℝ) (i : ℕ) : fieldSite a h (i+1) = fieldSite a h i+h := by
  unfold fieldSite; push_cast; ring
lemma field_site_mono (a : ℝ) (hh : 0 < h) : StrictMono (fieldSite a h) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [field_next]
  linarith
lemma field_sum_cells (hm : m ≤ n) (hh : 0 < h) (r : fieldSite a h n ≤ b)
    (cf : ContinuousOn F (Icc a b)) :
    ∑ i ∈ Finset.Ico m n, (∫ x in fieldSite a h i..fieldSite a h i+h, F x) =
      ∫ x in fieldSite a h m..fieldSite a h n, F x := by
  simp_rw [← field_next]
  apply intervalIntegral.sum_integral_adjacent_intervals_Ico hm
  intro i hi
  have g := field_site_mono a hh
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (g.monotone (Nat.le_succ i))]
  apply cf.mono
  apply Icc_subset_Icc _ ((g.monotone (Nat.succ_le_of_lt hi.2)).trans r)
  unfold fieldSite
  exact le_add_of_nonneg_right (by positivity)

lemma field_sum_mass (hm : m ≤ n) (hh : 0 < h) (k : ℝ) :
    fieldMassCell (fieldSite a h m) (fieldSite a h n) k =
      (∑ i ∈ Finset.Ico m n, Real.exp (k*fieldSite a h i))*fieldMassCell 0 h k := by
  rw [Finset.sum_mul]
  simp_rw [← field_cell_shift]
  exact (field_sum_cells hm hh (le_refl (fieldSite a h n))
    (F:=fun x => Real.exp (k*x)) (by fun_prop)).symm

lemma field_block_error (hm : m ≤ n) (hh : 0 < h) (r : fieldSite a h n ≤ b)
    (cf : ContinuousOn F (Icc a b)) (o : fieldOsc a b h ε F) (k : ℝ) :
    |intervalMoment (fieldSite a h m) (fieldSite a h n) k F -
      (∑ i ∈ Finset.Ico m n, F (fieldSite a h i)*Real.exp (k*fieldSite a h i))*fieldMassCell 0 h k|
      ≤ ε * fieldMassCell (fieldSite a h m) (fieldSite a h n) k := by
  have g := field_site_mono a hh
  rw [intervalMoment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (g.monotone hm),
    ← field_sum_cells hm hh r (cf.mul (show ContinuousOn (fun x => Real.exp (k*x)) (Icc a b)
      by fun_prop)),field_sum_mass hm hh,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i hi
  have l : a ≤ fieldSite a h i := le_add_of_nonneg_right (by positivity)
  have u : fieldSite a h i+h ≤ b := by
    rw [← field_next]
    exact (g.monotone (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)).trans r
  simpa only [field_cell_shift,mul_assoc] using field_cell_error k cf o l hh.le u
end HeightField
end

section
open Set

namespace HeightField
variable {n : ℕ} {X p : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
lemma field_inside (h : fieldLogs X p) {i j k : Fin n} (u : X i < X k) (v : X k < X j)
    (pi : 0 < p i) (pj : 0 < p j) : 0 < p k := by
  have t := sub_pos.mpr (u.trans v)
  exact (h i j k ((X j-X k)/(X j-X i)) ((X k-X i)/(X j-X i))
    (div_pos (sub_pos.mpr v) t) (div_pos (sub_pos.mpr u) t)
    (by field_simp; ring) (by field_simp; ring) pi pj).1

lemma field_ends (g : StrictMono X) (hp : p ∈ fieldSlice X L) :
    ∃ i j : Fin n, i ≤ j ∧ ∀ k, 0 < p k ↔ i ≤ k ∧ k ≤ j := by
  let s := Finset.univ.filter fun k => 0 < p k
  have ne : s.Nonempty := by
    by_contra v
    have height : p = 0 := by
      ext k
      exact le_antisymm (le_of_not_gt fun h => v ⟨k,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h⟩⟩) (hp.1 k)
    have m := hp.2.2.1
    simp [height] at m
  have mem (k) : k ∈ s ↔ 0 < p k := by simp [s]
  let i := s.min' ne
  let j := s.max' ne
  have u := (mem i).mp (Finset.min'_mem s ne)
  have v := (mem j).mp (Finset.max'_mem s ne)
  refine ⟨i,j,Finset.min'_le s j (Finset.max'_mem s ne),fun k => ⟨fun w =>
    ⟨Finset.min'_le s k ((mem k).mpr w),Finset.le_max' s k ((mem k).mpr w)⟩,?_⟩⟩
  rintro ⟨l,r⟩
  rcases l.eq_or_lt with e|e
  · rwa [← e]
  rcases r.eq_or_lt with f|f
  · rwa [f]
  exact field_inside ((field_log_iff hp.1).mp hp.2.1) (g e) (g f) u v

lemma field_support (g : StrictMono X) (hp : p ∈ fieldSlice X L) (hb : fieldBlock X p) :
    ∃ i j : Fin n, i ≤ j ∧ (∀ k, 0 < p k ↔ i ≤ k ∧ k ≤ j) ∧
      ∃ c t : ℝ, ∀ k, 0 < p k → p k = c * Real.exp (t*X k) := by
  obtain ⟨i,j,u,e⟩ := field_ends g hp
  refine ⟨i,j,u,e,?_⟩
  rcases hb with ⟨x,l⟩|⟨a,b,l⟩
  · refine ⟨p i,0,fun k hk => ?_⟩
    have r := g.injective ((l k hk).trans (l i ((e i).mpr ⟨le_rfl,u⟩)).symm)
    simp [r]
  exact ⟨Real.exp a,b,fun k hk => (l k hk).trans (Real.exp_add _ _)⟩
end HeightField
end

section
open Set MeasureTheory

namespace HeightField
def fieldMean (l r k : ℝ) (F : ℝ → ℝ) := intervalMoment l r k F / fieldMassCell l r k
variable {n : ℕ} {a b h : ℝ} {p : Fin n → ℝ} {L : (Fin n → ℝ) →L[ℝ] ℝ}
def fieldSites (n : ℕ) (a h : ℝ) (i : Fin n) := fieldSite a h i
lemma field_sums {i j : Fin n} {c t : ℝ} (hn : ∀ k, 0 ≤ p k)
    (e : ∀ k, 0 < p k ↔ i ≤ k ∧ k ≤ j)
    (d : ∀ k, 0 < p k → p k = c * Real.exp (t*fieldSites n a h k)) (F : ℝ → ℝ) :
    (∑ k, F (fieldSites n a h k)*p k) =
    c * ∑ k ∈ Finset.Ico i.val (j.val+1), F (fieldSite a h k)*Real.exp (t*fieldSite a h k) := by
  let s := Finset.univ.filter fun k => 0 < p k
  have sub : s ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset sub (f:=fun k => F (fieldSites n a h k)*p k)
    (by intro k _ hk; have height : ¬0 < p k := fun l => hk (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,l⟩); simp only [le_antisymm (le_of_not_gt height) (hn k),mul_zero]),Finset.mul_sum]
  apply Finset.sum_bij (fun k _ => k.val)
  · intro k hk
    obtain ⟨u,v⟩ := (e k).mp (Finset.mem_filter.mp hk).2
    exact Finset.mem_Ico.mpr ⟨u,Nat.lt_succ_of_le v⟩
  · exact fun _ _ _ _ h => Fin.ext h
  · intro k hk
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp hk
    have r := Nat.le_of_lt_succ v
    exact ⟨⟨k,lt_of_le_of_lt r j.isLt⟩,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(e _).mpr ⟨u,r⟩⟩,rfl⟩
  intro k hk
  rw [d _ (Finset.mem_filter.mp hk).2]
  unfold fieldSites
  ring

lemma field_fill (hh : 0 < h) (r : fieldSite a h n ≤ b)
    (hp : p ∈ fieldSlice (fieldSites n a h) L) (hb : fieldBlock (fieldSites n a h) p) :
    ∃ l u t : ℝ, a ≤ l ∧ l < u ∧ u ≤ b ∧ ∀ (F : ℝ → ℝ) (ε : ℝ),
      ContinuousOn F (Icc a b) → fieldOsc a b h ε F →
      |fieldMean l u t F - ∑ k, F (fieldSites n a h k)*p k| ≤ ε := by
  have g := field_site_mono a hh
  obtain ⟨i,j,ij,e,c,t,d⟩ := field_support (fun _ _ h => g h) hp hb
  have v : i.val < j.val+1 := Nat.lt_succ_of_le ij
  have y := (g.monotone j.isLt).trans r
  refine ⟨_,_,t,?_,g v,y,?_⟩
  · unfold fieldSite; exact le_add_of_nonneg_right (by positivity)
  intro F ε cf o
  have m := field_sums hp.1 e d (fun _ => 1)
  simp only [one_mul,← field_total_apply,hp.2.2.1] at m
  have w := field_block_error v.le hh y cf o t
  have pos := field_cell_pos (g v) t
  rw [fieldMean,field_sums hp.1 e d,div_sub' pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos]
  rw [field_sum_mass v.le hh] at w ⊢
  convert w using 3
  linear_combination -(∑ k ∈ Finset.Ico i.val (j.val+1),
    F (fieldSite a h k)*Real.exp (t*fieldSite a h k))*fieldMassCell 0 h t*m
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
variable {a b l r k y ε : ℝ} {F : ℝ → ℝ}
lemma field_bias (l r k : ℝ) (hy : y ∈ Icc l r) :
    (∫ x in l..r, k*((y-x)*Real.exp (k*x))) ≤ fieldMassCell l r k := by
  have der (x : ℝ) (_ : x ∈ uIcc l r) :
      HasDerivAt (fun x => (x-y)*Real.exp (k*x))
        (Real.exp (k*x)-k*((y-x)*Real.exp (k*x))) x := by
    convert ((hasDerivAt_id' x).sub_const y).mul ((hasDerivAt_id' x).const_mul k).exp using 1
    ring
  have u : IntervalIntegrable (fun x => Real.exp (k*x)) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have v : IntervalIntegrable (fun x => k*((y-x)*Real.exp (k*x))) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt der (u.sub v)
  rw [intervalIntegral.integral_sub u v] at e
  unfold fieldMassCell
  linarith [mul_nonneg (sub_nonneg.mpr hy.2) (Real.exp_pos (k*r)).le,
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.1) (Real.exp_pos (k*l)).le]

lemma field_envelope (lr : l < r) (hy : y ∈ Icc l r)
    (cf : ContinuousOn F (Icc l r)) (he : 0 < ε) (k s : ℝ) (hs : s = k ∨ s = 0)
    (o : ∀ x ∈ Icc l r, |F x-F y| ≤ ε+ε*(s*(y-x))) :
    |fieldMean l r k F - F y| ≤ 2*ε := by
  let W := fun x => Real.exp (k*x)
  let A := fun x => s*((y-x)*W x)
  have w : IntervalIntegrable W volume l r := Continuous.intervalIntegrable (by unfold W; fun_prop) _ _
  have d : IntervalIntegrable A volume l r := Continuous.intervalIntegrable (by unfold A W; fun_prop) _ _
  have f : IntervalIntegrable (fun x => F x*W x) volume l r := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le lr.le]
    exact cf.mul (by unfold W; fun_prop)
  have B : (∫ x in l..r, A x) ≤ ∫ x in l..r, W x := by
    rcases hs with rfl|rfl
    · exact field_bias l r s hy
    simpa [A] using (show 0 ≤ ∫ x in l..r, W x from (field_cell_pos lr k).le)
  have lo := intervalIntegral.integral_mono_on lr.le
    ((w.const_mul (F y-ε)).sub (d.const_mul ε)) f (by
      intro x hx
      have p := mul_le_mul_of_nonneg_right (abs_le.mp (o x hx)).1 (show 0 ≤ W x from (Real.exp_pos _).le)
      dsimp [A]; linarith)
  have hi := intervalIntegral.integral_mono_on lr.le f
    ((w.const_mul (F y+ε)).add (d.const_mul ε)) (by
      intro x hx
      have p := mul_le_mul_of_nonneg_right (abs_le.mp (o x hx)).2 (show 0 ≤ W x from (Real.exp_pos _).le)
      dsimp [A]; linarith)
  rw [intervalIntegral.integral_sub (w.const_mul _) (d.const_mul _)] at lo
  rw [intervalIntegral.integral_add (w.const_mul _) (d.const_mul _)] at hi
  simp only [intervalIntegral.integral_const_mul] at lo hi
  have p := field_cell_pos lr k
  rw [fieldMean,intervalMoment,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le lr.le,
    div_sub' p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  change |(∫ x in l..r, F x*W x)-(∫ x in l..r, W x)*F y| ≤ 2*ε*(∫ x in l..r, W x)
  exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left B he.le],
    by linarith [mul_le_mul_of_nonneg_left B he.le]⟩
end HeightField
end

section
open Set

namespace HeightField
def fieldEnd (l r k : ℝ) := if 0 ≤ k then r else l
variable {a b l r k ε : ℝ} {F : ℝ → ℝ}
lemma field_end_mem (h : l ≤ r) (k : ℝ) : fieldEnd l r k ∈ Icc l r := by
  unfold fieldEnd
  split <;> simp [h]
lemma field_end_dist (k : ℝ) {x : ℝ} (hx : x ∈ Icc l r) :
    k*(fieldEnd l r k-x) = |k| * |x-fieldEnd l r k| := by
  unfold fieldEnd
  split
  · rename_i h
    rw [abs_of_nonneg h,abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  rename_i h
  rw [abs_of_neg (not_le.mp h),abs_of_nonneg (sub_nonneg.mpr hx.1)]
  ring

lemma field_collapse (cf : ContinuousOn F (Icc a b)) (he : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ l r k : ℝ, a ≤ l → l < r → r ≤ b →
      (r-l ≤ δ ∨ K ≤ |k|) → |fieldMean l r k F - F (fieldEnd l r k)| ≤ 2*ε := by
  obtain ⟨d,hd,o⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) ε he
  obtain ⟨C,c⟩ := isCompact_Icc.exists_bound_of_continuousOn cf
  let K := (2*|C|+1)/(ε*d)
  have kp : 0 < K := by unfold K; positivity
  refine ⟨d/2,K,by positivity,kp,?_⟩
  intro l r k al lr rb height
  have y := field_end_mem lr.le k
  have sub := Icc_subset_Icc al rb
  have near (x) (hx : x ∈ Icc l r) (p : |x-fieldEnd l r k| < d) :
      |F x-F (fieldEnd l r k)| ≤ ε := by
    rw [← Real.dist_eq] at p ⊢
    exact (o x (sub hx) _ (sub y) p).le
  rcases height with sm|st
  · apply field_envelope lr y (cf.mono sub) he k 0 (.inr rfl)
    intro x hx
    simp only [zero_mul,mul_zero,add_zero]
    exact near x hx (abs_lt.mpr ⟨by linarith [hx.1,y.2],by linarith [hx.2,y.1]⟩)
  apply field_envelope lr y (cf.mono sub) he k k (.inl rfl)
  intro x hx
  rw [field_end_dist k hx]
  rcases lt_or_ge |x-fieldEnd l r k| d with sm|far
  · exact (near x hx sm).trans (le_add_of_nonneg_right (by positivity))
  have g := mul_le_mul_of_nonneg_left (mul_le_mul st far hd.le (abs_nonneg _)) he.le
  have height : ε*(K*d) = 2*|C|+1 := by unfold K; field_simp
  have u := c x (sub hx)
  have v := c _ (sub y)
  rw [Real.norm_eq_abs] at u v
  exact (abs_sub _ _).trans (by linarith [le_abs_self C])
end HeightField
end

section
open Set MeasureTheory

namespace HeightField
lemma field_robust {α : Type} [TopologicalSpace α] {domain : Set α} {T F : α → ℝ}
    (c : IsCompact domain) (ct : ContinuousOn T domain) (cf : ContinuousOn F domain)
    (test : ∀ x ∈ domain, T x = 0 → F x ≤ 0) {D : ℝ} (hd : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ x ∈ domain, |T x| ≤ η → F x ≤ D := by
  by_cases ne : domain.Nonempty
  · obtain ⟨x,hx,m⟩ := c.exists_isMinOn ne (show ContinuousOn (fun x => max |T x| (D-F x)) domain by fun_prop)
    let height := max |T x| (D-F x)
    have p : 0 < height := by
      by_cases t : T x = 0
      · exact lt_max_of_lt_right (sub_pos.mpr ((test x hx t).trans_lt hd))
      exact lt_max_of_lt_left (abs_pos.mpr t)
    refine ⟨height/2,by positivity,?_⟩
    intro y hy r
    have u : height ≤ max |T y| (D-F y) := m hy
    rcases le_max_iff.mp u with h|h <;> linarith
  exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩

abbrev fieldParams := ℝ × ℝ × ℝ
def fieldBox (a b δ K : ℝ) : Set fieldParams :=
  (Icc a b ×ˢ Icc a b ×ˢ Icc (-K) K) ∩ {p | δ ≤ p.2.1-p.1}
lemma field_box_compact (a b δ K : ℝ) : IsCompact (fieldBox a b δ K) :=
  (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    (isClosed_le continuous_const (by fun_prop))

def fieldRaw (F : ℝ → ℝ) (p : fieldParams) :=
  ∫ x in p.1..p.2.1, F x*Real.exp (p.2.2*x)
lemma field_raw_cont {F : ℝ → ℝ} (c : Continuous F) : Continuous (fieldRaw F) := by
  let f := fun (p : fieldParams) (x : ℝ) => F x*Real.exp (p.2.2*x)
  have w : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have t (s : fieldParams → ℝ) (hs : Continuous s) :
      Continuous (fun p => ∫ x in (0:ℝ)..s p, f p x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous w hs
  have i (p : fieldParams) (b : ℝ) : IntervalIntegrable (f p) volume 0 b :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  apply ((t (fun p => p.2.1) (by fun_prop)).sub (t Prod.fst continuous_fst)).congr
  intro p
  exact intervalIntegral.integral_interval_sub_left (i p _) (i p _)

lemma field_mean_cont {a b δ K : ℝ} (ab : a < b) (d : 0 < δ)
    {F : ℝ → ℝ} (c : ContinuousOn F (Icc a b)) :
    ContinuousOn (fun p : fieldParams => fieldMean p.1 p.2.1 p.2.2 F) (fieldBox a b δ K) := by
  let f := fun x => F (projIcc a b ab.le x)
  have u : Continuous f := c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
    (fun x => (projIcc a b ab.le x).property)
  have v : Continuous (fun p : fieldParams => fieldMassCell p.1 p.2.1 p.2.2) := by
    have w := field_raw_cont (continuous_const (y:=(1:ℝ)))
    unfold fieldRaw at w
    simpa [fieldMassCell] using w
  have l (p) (hp : p ∈ fieldBox a b δ K) : p.1 < p.2.1 := sub_pos.mp (d.trans_le hp.2)
  apply ((field_raw_cont u).continuousOn.div v.continuousOn
    (fun p hp => (field_cell_pos (l p hp) p.2.2).ne')).congr
  intro p hp
  simp only [Pi.div_apply,fieldMean,intervalMoment,fieldRaw]
  rw [integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le (l p hp).le]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have m : x ∈ Icc a b := ⟨hp.1.1.1.trans hx.1.le,hx.2.trans hp.1.2.1.2⟩
  simp [f,projIcc_of_mem ab.le m]
end HeightField
end

section
open Set

namespace HeightField
variable {a b : ℝ} {T F : ℝ → ℝ}
def fieldSegments (a b : ℝ) (T F : ℝ → ℝ) :=
  ∀ l r k, a ≤ l → l < r → r ≤ b → intervalMoment l r k T = 0 → intervalMoment l r k F ≤ 0
lemma field_bounded (ab : a < b) (ct : ContinuousOn T (Icc a b))
    (cf : ContinuousOn F (Icc a b)) (s : fieldSegments a b T F)
    {D δ : ℝ} (hd : 0 < D) (d : 0 < δ) (K : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ fieldBox a b δ K, |fieldMean p.1 p.2.1 p.2.2 T| ≤ η →
      fieldMean p.1 p.2.1 p.2.2 F ≤ D := by
  apply field_robust (field_box_compact a b δ K) (field_mean_cont ab d ct) (field_mean_cont ab d cf) _ hd
  intro p hp height
  have lr := sub_pos.mp (d.trans_le hp.2)
  have m := field_cell_pos lr p.2.2
  have h := (div_eq_zero_iff.mp height).resolve_right m.ne'
  exact div_nonpos_of_nonpos_of_nonneg (s _ _ _ hp.1.1.1 lr hp.1.2.1.2 h) m.le

theorem field_uniform (ab : a < b) (ct : ContinuousOn T (Icc a b))
    (cf : ContinuousOn F (Icc a b)) (p : ∀ x ∈ Icc a b, T x = 0 → F x ≤ 0)
    (s : fieldSegments a b T F) {D : ℝ} (hd : 0 < D) :
    ∃ η : ℝ, 0 < η ∧ ∀ l r k, a ≤ l → l < r → r ≤ b →
      |fieldMean l r k T| ≤ η → fieldMean l r k F ≤ D := by
  obtain ⟨τ,t,atom⟩ := field_robust isCompact_Icc ct cf p (half_pos hd)
  let ε := min τ D / 8
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨dt,kt,pt,_,ut⟩ := field_collapse ct he
  obtain ⟨df,kf,pf,_,uf⟩ := field_collapse cf he
  obtain ⟨η,n,q⟩ := field_bounded ab ct cf s hd (lt_min pt pf) (max kt kf)
  refine ⟨min (τ/2) η,by positivity,?_⟩
  intro l r k al lr rb m
  by_cases height : r-l ≤ min dt df ∨ max kt kf ≤ |k|
  · have x := ut l r k al lr rb (height.imp (fun h => h.trans (min_le_left _ _))
      (fun h => (le_max_left _ _).trans h))
    have y := uf l r k al lr rb (height.imp (fun h => h.trans (min_le_right _ _))
      (fun h => (le_max_right _ _).trans h))
    have e : ε ≤ τ/8 := by unfold ε; gcongr; exact min_le_left _ _
    have f : ε ≤ D/8 := by unfold ε; gcongr; exact min_le_right _ _
    have u := abs_le.mp (m.trans (min_le_left _ _))
    have v := abs_le.mp x
    have w := atom _ (Icc_subset_Icc al rb (field_end_mem lr.le k))
      (abs_le.mpr ⟨by linarith, by linarith⟩)
    linarith [(abs_le.mp y).2]
  push Not at height
  apply q (l,r,k) _ (m.trans (min_le_right _ _))
  exact ⟨⟨⟨al,lr.le.trans rb⟩,⟨al.trans lr.le,rb⟩,abs_le.mp height.2.le⟩,height.1.le⟩
end HeightField
end

section
open Set MeasureTheory

namespace HeightField
variable {n : ℕ} {a b h : ℝ} {V : ℝ → ℝ}
def fieldWeight (X : Fin n → ℝ) (V : ℝ → ℝ) (i : Fin n) := Real.exp (V (X i))
def fieldSample (X : Fin n → ℝ) (V : ℝ → ℝ) (i : Fin n) :=
  fieldWeight X V i / fieldTotal (fieldWeight X V)
def fieldTest (X : Fin n → ℝ) (T : ℝ → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, T (X i) • ContinuousLinearMap.proj i
lemma field_test_apply (X : Fin n → ℝ) (T : ℝ → ℝ) (p : Fin n → ℝ) :
    fieldTest X T p = ∑ i, T (X i)*p i := by
  simp [fieldTest,ContinuousLinearMap.sum_apply]
lemma field_sample_props (hn : 0 < n) (X : Fin n → ℝ) (hx : ∀ i, X i ∈ Icc a b)
    (v : ConcaveOn ℝ (Icc a b) V) :
    (∀ i, 0 ≤ fieldSample X V i) ∧ fieldChords X (fieldSample X V) ∧ fieldTotal (fieldSample X V) = 1 := by
  let partitionFunction := fieldTotal (fieldWeight X V)
  have hz : 0 < partitionFunction := by
    unfold partitionFunction
    rw [field_total_apply]
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have pos (i) : 0 < fieldSample X V i := div_pos (Real.exp_pos _) hz
  have eq (i) : Real.log (fieldSample X V i) = V (X i)-Real.log partitionFunction := by
    change Real.log (Real.exp (V (X i))/partitionFunction) = _
    rw [Real.log_div (Real.exp_pos _).ne' hz.ne',Real.log_exp]
  refine ⟨fun i => (pos i).le,(field_log_iff (fun i => (pos i).le)).mpr ?_,?_⟩
  · intro i j k u w hu hw e t _ _
    refine ⟨pos k,?_⟩
    rw [eq,eq,eq,t]
    have l := v.2 (hx i) (hx j) hu.le hw.le e
    simp only [smul_eq_mul] at l
    nlinarith [congrArg (fun r => r*Real.log partitionFunction) e]
  rw [field_total_apply]
  unfold fieldSample
  rw [← Finset.sum_div,← field_total_apply,div_self hz.ne']

theorem field_sampled (hn : 0 < n) (hh : 0 < h) (r : fieldSite a h n ≤ b)
    (v : ConcaveOn ℝ (Icc a b) V) (T F : ℝ → ℝ) :
    let X := fieldSites n a h
    let p := fieldSample X V
    ∃ l u t : ℝ, a ≤ l ∧ l < u ∧ u ≤ b ∧ ∀ ε : ℝ,
      ContinuousOn T (Icc a b) → ContinuousOn F (Icc a b) →
      fieldOsc a b h ε T → fieldOsc a b h ε F →
      |fieldMean l u t T-fieldTest X T p| ≤ ε ∧ fieldTest X F p ≤ fieldMean l u t F+ε := by
  intro X p
  have x (i : Fin n) : X i ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (by positivity),((field_site_mono a hh) i.isLt).le.trans r⟩
  obtain ⟨pos,co,m⟩ := field_sample_props hn X x v
  let L := fieldTest X T - fieldTest X T p • fieldTotal
  have mem : p ∈ fieldSlice X L := ⟨pos,co,m,by simp [L,p,m]⟩
  obtain ⟨q,hq,bq,s⟩ := field_discrete mem (fieldTest X F)
  obtain ⟨l,u,t,al,lu,ub,height⟩ := field_fill hh r hq bq
  have e : fieldTest X T q = fieldTest X T p := by
    have d := hq.2.2.2
    simpa [L,hq.2.2.1,sub_eq_zero] using d
  refine ⟨l,u,t,al,lu,ub,fun ε ct cf ot of' => ⟨?_,?_⟩⟩
  · rw [← e,field_test_apply]
    exact height T ε ct ot
  apply s.trans
  rw [field_test_apply]
  have w := (abs_le.mp (height F ε cf of')).1
  unfold X
  linarith
end HeightField
end

section
open Set MeasureTheory Filter Topology

namespace HeightField
def fieldMesh (a b : ℝ) (n : ℕ) := (b-a)/((n:ℝ)+1)
def fieldSum (a b : ℝ) (F : ℝ → ℝ) (n : ℕ) :=
  (∑ i : Fin (n+1), F (fieldSites (n+1) a (fieldMesh a b n) i))*fieldMesh a b n
variable {a b : ℝ} {F V : ℝ → ℝ}
lemma field_mesh_pos (ab : a < b) (n : ℕ) : 0 < fieldMesh a b n :=
  div_pos (sub_pos.mpr ab) (by positivity)
lemma field_mesh_end (a b : ℝ) (n : ℕ) : fieldSite a (fieldMesh a b n) (n+1) = b := by
  unfold fieldSite fieldMesh
  push_cast
  field_simp
  ring
lemma field_small (cf : ContinuousOn F (Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, fieldOsc a b (fieldMesh a b n) ε F := by
  obtain ⟨δ,p,u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous cf) ε he
  have t : Tendsto (fieldMesh a b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by linarith) tendsto_natCast_atTop_atTop)
  filter_upwards [t.eventually (gt_mem_nhds p)] with n hn
  intro x hx y hy d
  rw [← Real.dist_eq] at d ⊢
  exact (u x hx y hy (d.trans_lt hn)).le

lemma field_mesh_limit (ab : a < b) (cf : ContinuousOn F (Icc a b)) :
    Tendsto (fieldSum a b F) atTop (𝓝 (∫ x in Icc a b, F x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have p := sub_pos.mpr ab
  filter_upwards [field_small cf (show 0 < ε/2/(b-a) by positivity)] with n o
  have h := field_block_error (Nat.zero_le (n+1)) (field_mesh_pos ab n)
    (field_mesh_end a b n).le cf o 0
  rw [field_mesh_end] at h
  have height : fieldSite a (fieldMesh a b n) 0 = a := by simp [fieldSite]
  rw [height] at h
  simp only [intervalMoment,fieldMassCell,zero_mul,Real.exp_zero,mul_one,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,Finset.range_eq_Ico.symm] at h
  rw [Real.dist_eq,abs_sub_comm,fieldSum]
  unfold fieldSites
  rw [Fin.sum_univ_eq_sum_range (fun i => F (fieldSite a (fieldMesh a b n) i))]
  apply h.trans_lt
  rw [div_mul_cancel₀ _ p.ne']
  linarith
end HeightField
end

section
open MeasureTheory Set Filter Topology

namespace HeightField
def fieldAvg (a b : ℝ) (V F : ℝ → ℝ) (n : ℕ) :=
  let X := fieldSites (n+1) a (fieldMesh a b n)
  fieldTest X F (fieldSample X V)
variable {a b : ℝ} {F V : ℝ → ℝ}
lemma field_avg_eq (ab : a < b) (V F : ℝ → ℝ) (n : ℕ) :
    fieldAvg a b V F n = fieldSum a b (fun x => F x*Real.exp (V x)) n /
      fieldSum a b (fun x => Real.exp (V x)) n := by
  unfold fieldAvg fieldSum
  rw [mul_div_mul_right _ _ (field_mesh_pos ab n).ne']
  simp only [field_test_apply,fieldSample,fieldWeight,field_total_apply,← mul_div_assoc,Finset.sum_div]

lemma field_mass_pos (ab : a < b) (c : ContinuousOn V (Icc a b)) :
    0 < ∫ x in Icc a b, Real.exp (V x) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ab.le]
  exact intervalIntegral.integral_pos ab (Real.continuous_exp.comp_continuousOn c)
    (fun _ _ => (Real.exp_pos _).le) ⟨a,left_mem_Icc.mpr ab.le,Real.exp_pos _⟩

lemma field_avg_limit (ab : a < b) (c : ContinuousOn V (Icc a b)) (cf : ContinuousOn F (Icc a b)) :
    Tendsto (fieldAvg a b V F) atTop (𝓝 ((∫ x in Icc a b, F x*Real.exp (V x)) /
      (∫ x in Icc a b, Real.exp (V x)))) := by
  have v := Real.continuous_exp.comp_continuousOn c
  apply ((field_mesh_limit ab (cf.mul v)).div (field_mesh_limit ab v) (field_mass_pos ab c).ne').congr'
  exact Eventually.of_forall fun n => (field_avg_eq ab V F n).symm

theorem localize : intervalLocalization := by
  intro a b V T F ab c v ct cf m p s
  by_contra! h
  let D := ((∫ x in Icc a b, F x*Real.exp (V x)) / (∫ x in Icc a b, Real.exp (V x))) / 4
  have d : 0 < D := div_pos (div_pos h (field_mass_pos ab c)) (by norm_num)
  obtain ⟨η,n,q⟩ := field_uniform ab ct cf p s d
  let ε := min D (η/2)
  have he : 0 < ε := by unfold ε; positivity
  have t := field_avg_limit ab c ct
  rw [m,zero_div] at t
  have u : ∀ᶠ i in atTop, |fieldAvg a b V T i| < η/2 := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp t (η/2) (half_pos n))
  have w : ∀ᶠ i in atTop, 2*D < fieldAvg a b V F i :=
    (field_avg_limit ab c cf).eventually (lt_mem_nhds (by unfold D at *; linarith))
  obtain ⟨i,⟨ti,fi⟩,ot,of'⟩ := ((u.and w).and ((field_small ct he).and (field_small cf he))).exists
  obtain ⟨l,r,k,al,lr,rb,g⟩ := field_sampled (Nat.succ_pos i) (field_mesh_pos ab i)
    (field_mesh_end a b i).le v T F
  obtain ⟨x,y⟩ := g ε ct cf ot of'
  change |fieldMean l r k T - fieldAvg a b V T i| ≤ ε at x
  change fieldAvg a b V F i ≤ fieldMean l r k F + ε at y
  have e : ε ≤ η/2 := min_le_right _ _
  have f : ε ≤ D := min_le_left _ _
  have height := abs_le.mp x
  have j := abs_lt.mp ti
  have bound := q l r k al lr rb (abs_le.mpr ⟨by linarith,by linarith⟩)
  linarith
end HeightField
end

end TiltedSphere
