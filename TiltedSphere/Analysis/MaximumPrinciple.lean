import TiltedSphere.Basic.Measure

/-! Use normalized lines to compute the spherical Laplacian and propagate positivity. Derive a comparison principle on a quarter sphere and a direct method for constrained minima. -/

noncomputable section
namespace TiltedSphere

section
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X}

theorem exists_contact_point (kc : IsCompact K) {f w : X → ℝ} (cf : Continuous f) (cw : Continuous w)
    (hw : ∀ x ∈ K, 0 ≤ w x) (cover : ∀ x ∈ K, 0 < f x ∨ 0 < w x)
    {p : X} (hp : p ∈ K) (neg : f p < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ x ∈ K, 0 ≤ f x + t*w x) ∧ ∃ x ∈ K, f x + t*w x = 0 := by
  let D := fun x => max (f x) 0 + w x
  have pos : ∀ x ∈ K, 0 < D x := by
    intro x h
    rcases cover x h with a|a
    · exact add_pos_of_pos_of_nonneg (lt_max_of_lt_left a) (hw x h)
    · exact add_pos_of_nonneg_of_pos (le_max_right _ _) a
  obtain ⟨q,hq,m⟩ := kc.exists_isMinOn ⟨p,hp⟩
    (cf.continuousOn.div (show Continuous D by unfold D; fun_prop).continuousOn
      fun x h => (pos x h).ne')
  change ∀ ⦃x⦄, x ∈ K → f q / D q ≤ f x / D x at m
  have nq := (m hp).trans_lt (div_neg_of_neg_of_pos neg (pos p hp))
  have fq : f q < 0 := by simpa using (div_lt_iff₀ (pos q hq)).mp nq
  refine ⟨-(f q / D q), neg_pos.mpr nq, ?_, q,hq, ?_⟩
  · intro x h
    by_cases a : f x < 0
    · have l := (le_div_iff₀ (pos x h)).mp (m h)
      rw [show D x = w x by simp [D,max_eq_right a.le]] at l
      linarith
    · exact add_nonneg (le_of_not_gt a) (mul_nonneg (neg_pos.mpr nq).le (hw x h))
  · have l := div_mul_cancel₀ (f q) (pos q hq).ne'
    rw [show D q = w q by simp [D,max_eq_right fq.le]] at *
    linarith

theorem second_at_minimum {f : ℝ → ℝ} (h : IsLocalMin f 0) (c : ContDiffAt ℝ 2 f 0) :
    0 ≤ deriv (deriv f) 0 := by
  by_contra! neg
  have d := (c.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have a := (d.hasDerivAt.tendsto_slope_zero.eventually (gt_mem_nhds neg))
  have b : ∀ᶠ t in 𝓝[>] (0:ℝ), deriv f t < 0 ∧ f 0 ≤ f t ∧ DifferentiableAt ℝ f t := by
    filter_upwards [a.filter_mono (nhdsGT_le_nhdsNE 0), self_mem_nhdsWithin,
      (show ∀ᶠ t in 𝓝 (0:ℝ), f 0 ≤ f t from h).filter_mono nhdsWithin_le_nhds,
      (c.eventually (by norm_num)).filter_mono nhdsWithin_le_nhds] with t ht ht0 l ct
    change 0 < t at ht0
    change t⁻¹ • (deriv f (0+t) - deriv f 0) < 0 at ht
    simp only [zero_add,h.deriv_eq_zero,sub_zero,smul_eq_mul] at ht
    exact ⟨neg_of_mul_neg_right ht (inv_pos.mpr ht0).le,l,ct.differentiableAt (by norm_num)⟩
  obtain ⟨u,hu,sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp b
  have dc : DifferentiableOn ℝ f (Icc 0 u) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl|e
    · exact (c.differentiableAt (by norm_num)).differentiableWithinAt
    · exact (sub (show x ∈ Ioc 0 u from ⟨e,hx.2⟩)).2.2.differentiableWithinAt
  obtain ⟨x,hx,eq⟩ := exists_deriv_eq_slope f hu dc.continuousOn (dc.mono Ioo_subset_Icc_self)
  have l := (sub (show u ∈ Ioc 0 u from ⟨hu,le_rfl⟩)).2.1
  exact (sub (Ioo_subset_Ioc_self hx)).1.not_ge
    (eq.symm ▸ div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr (le_of_lt hu)) : 0 ≤ deriv f x)
end

section
open Set Filter Topology

variable {X ι : Type*} [Fintype ι]
variable (γ : X → ι → ℝ → X)
def secondDerivativeSum (f : X → ℝ) (x : X) := ∑ i, deriv (deriv (f ∘ γ x i)) 0
def isTwiceDifferentiableAlong (f : X → ℝ) (x : X) := ∀ i, ContDiffAt ℝ 2 (f ∘ γ x i) 0
variable {γ} {x : X} {f g : X → ℝ}
theorem trace_affine (a : ℝ) (hf : isTwiceDifferentiableAlong γ f x) (hg : isTwiceDifferentiableAlong γ g x) :
    isTwiceDifferentiableAlong γ (fun y => f y+a*g y) x ∧
    secondDerivativeSum γ (fun y => f y+a*g y) x = secondDerivativeSum γ f x+a*secondDerivativeSum γ g x := by
  constructor
  · intro i
    exact (hf i).add (contDiffAt_const.mul (hg i))
  unfold secondDerivativeSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e : deriv ((fun y => f y+a*g y) ∘ γ x i) =ᶠ[𝓝 0]
      fun t => deriv (f ∘ γ x i) t + a*deriv (g ∘ γ x i) t := by
    filter_upwards [(hf i).eventually (by norm_num),(hg i).eventually (by norm_num)] with t u v
    exact ((u.differentiableAt (by norm_num)).hasDerivAt.add
      ((v.differentiableAt (by norm_num)).hasDerivAt.const_mul a)).deriv
  rw [e.deriv_eq]
  exact (((hf i).derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.add
    ((((hg i).derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt.const_mul a)
    |>.deriv

theorem at_min {K : Set X} (paths : ∀ i, γ x i 0 = x ∧ ∀ᶠ t in 𝓝 0, γ x i t ∈ K)
    (hf : isTwiceDifferentiableAlong γ f x) (m : IsMinOn f K x) : 0 ≤ secondDerivativeSum γ f x := by
  apply Finset.sum_nonneg
  intro i _
  apply second_at_minimum _ (hf i)
  change ∀ᶠ t in 𝓝 0, f (γ x i 0) ≤ f (γ x i t)
  rw [(paths i).1]
  filter_upwards [(paths i).2] with t ht using m ht

theorem square_zero (hf : isTwiceDifferentiableAlong γ f x) (h : f x = 0) (o : ∀ i, γ x i 0 = x) :
    secondDerivativeSum γ (fun y => f y ^ 2) x = ∑ i, 2 * deriv (f ∘ γ x i) 0 ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  let u := f ∘ γ x i
  have e : deriv ((fun y => f y ^ 2) ∘ γ x i) =ᶠ[𝓝 0]
      fun t => 2 * u t * deriv u t := by
    filter_upwards [(hf i).eventually (by norm_num)] with t c
    exact ((c.differentiableAt (by norm_num)).hasDerivAt.pow 2).congr_deriv
      (by simp [u]) |>.deriv
  have a : u 0 = 0 := by simp [u,o,h]
  have b : DifferentiableAt ℝ u 0 := (hf i).differentiableAt (by norm_num)
  have c : DifferentiableAt ℝ (deriv u) 0 :=
    ((hf i).derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [e.deriv_eq]
  refine ((b.hasDerivAt.const_mul 2).mul c.hasDerivAt).deriv.trans ?_
  rw [a]
  unfold u
  ring
end

section
open Set Filter Topology

variable {d : ℕ}
def restrictToSphere (f : ambientSpace d → ℝ) (x : unitSphere d) := f x.val
def coordinateLine (x : ambientSpace d) (i : Fin (d+1)) (t : ℝ) := x + t • EuclideanSpace.single i (1:ℝ)
def normalizeVector (y : ambientSpace d) := ‖y‖⁻¹ • y
lemma norm_val_eq_one (x : unitSphere d) : ‖x.val‖ = 1 := by simp
lemma val_ne_zero (x : unitSphere d) : x.val ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_val_eq_one]; norm_num)
def arc (x : unitSphere d) (i : Fin (d+1)) (t : ℝ) : unitSphere d := by
  classical
  exact if h : coordinateLine x.val i t ≠ 0 then ⟨normalizeVector (coordinateLine x.val i t), by
    simpa [Metric.mem_sphere,normalizeVector] using norm_smul_inv_norm (𝕜:=ℝ) h⟩ else x
@[simp] lemma arc_zero (x : unitSphere d) (i : Fin (d+1)) : arc x i 0 = x := by
  ext1
  simp [arc,coordinateLine,val_ne_zero x,normalizeVector]
lemma arc_eventually_eq_normalization (x : unitSphere d) (i : Fin (d+1)) :
    (fun t => (arc x i t).val) =ᶠ[𝓝 0] fun t => normalizeVector (coordinateLine x.val i t) := by
  have c : Continuous (coordinateLine x.val i) := by unfold coordinateLine; fun_prop
  filter_upwards [c.continuousAt.eventually_ne (show coordinateLine x.val i 0 ≠ 0 by simpa [coordinateLine] using val_ne_zero x)]
    with t ht
  simp [arc,ht]
lemma smooth_unit {x : ambientSpace d} (h : x ≠ 0) : ContDiffAt ℝ 2 normalizeVector x := by
  exact (((contDiffAt_id (𝕜:=ℝ)).norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul contDiffAt_id
lemma smooth_arc (x : unitSphere d) (i : Fin (d+1)) :
    ContDiffAt ℝ 2 (fun t => (arc x i t).val) 0 :=
  ((smooth_unit (show coordinateLine x.val i 0 ≠ 0 by simpa [coordinateLine] using val_ne_zero x)).comp 0
    (show ContDiffAt ℝ 2 (coordinateLine x.val i) 0 by unfold coordinateLine; fun_prop)).congr_of_eventuallyEq (arc_eventually_eq_normalization x i)
lemma reg_ext {f : ambientSpace d → ℝ} (h : ContDiff ℝ 2 f) (x : unitSphere d) : isTwiceDifferentiableAlong arc (restrictToSphere f) x :=
  fun i => h.contDiffAt.comp 0 (smooth_arc x i)
end

section
open Set Filter Topology
variable {d : ℕ}
noncomputable def along (v : ambientSpace d) (f : ambientSpace d → ℝ) (x : ambientSpace d) := fderiv ℝ f x v
lemma reg_along {n : WithTop ℕ∞} {f : ambientSpace d → ℝ} {x : ambientSpace d} (v : ambientSpace d)
    (h : ContDiffAt ℝ (n+1) f x) : ContDiffAt ℝ n (along v f) x := by
  have a : ContDiffAt ℝ n (fderiv ℝ f) x := h.fderiv_right le_rfl
  exact a.clm_apply contDiffAt_const
lemma along_eq {f : ambientSpace d → ℝ} {x : ambientSpace d} (i : Fin (d+1)) (t : ℝ)
    (h : DifferentiableAt ℝ f (coordinateLine x i t)) :
    deriv (f ∘ coordinateLine x i) t = along (EuclideanSpace.single i 1) f (coordinateLine x i t) := by
  have b : HasDerivAt (coordinateLine x i) (EuclideanSpace.single i 1) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add x)
  exact (h.hasFDerivAt.comp_hasDerivAt t b).deriv
lemma continuous_second_derivative_sum {f : ambientSpace d → ℝ} (h : ContDiff ℝ 2 f) : Continuous (secondDerivativeSum arc (restrictToSphere f)) := by
  unfold secondDerivativeSum
  apply continuous_finset_sum
  intro i _
  let v : ambientSpace d := EuclideanSpace.single i 1
  let g := f ∘ normalizeVector
  have cg : ∀ y : ambientSpace d, y ≠ 0 → ContDiffAt ℝ 2 g y :=
    fun y hy => h.contDiffAt.comp y (smooth_unit hy)
  have aux (y : ambientSpace d) (hy : y ≠ 0) := reg_along (n:=1) v (cg y hy)
  have c : Continuous (fun x : unitSphere d => along v (along v g) x.val) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (reg_along (n:=0) v (aux x.val (val_ne_zero x))).continuousAt.comp continuous_subtype_val.continuousAt
  refine c.congr ?_
  intro x
  have e : restrictToSphere f ∘ arc x i =ᶠ[𝓝 0] g ∘ coordinateLine x.val i :=
    (arc_eventually_eq_normalization x i).fun_comp f
  have e' : deriv (g ∘ coordinateLine x.val i) =ᶠ[𝓝 0] along v g ∘ coordinateLine x.val i := by
    have cl : Continuous (coordinateLine x.val i) := by unfold coordinateLine; fun_prop
    filter_upwards [cl.continuousAt.eventually_ne
      (show coordinateLine x.val i 0 ≠ 0 by simpa [coordinateLine] using val_ne_zero x)] with t ht
    exact along_eq i t ((cg _ ht).differentiableAt (by norm_num))
  rw [e.deriv.deriv_eq,e'.deriv_eq,along_eq i 0
    ((aux (coordinateLine x.val i 0) (by simpa [coordinateLine] using val_ne_zero x)).differentiableAt one_ne_zero)]
  simp [coordinateLine,v]
end

section
open Set Filter Topology

variable {X ι : Type*} [Fintype ι] {γ : X → ι → ℝ → X} {x : X} {h : X → ℝ}
def derivativeSquareSum (γ : X → ι → ℝ → X) (h : X → ℝ) (x : X) :=
  ∑ i, deriv (h ∘ γ x i) 0 ^ 2
def bump (L : ℝ) (h : X → ℝ) (y : X) := Real.exp (L * (h y - 2))
lemma second_derivative_sum_bump (L : ℝ) (r : isTwiceDifferentiableAlong γ h x) (o : ∀ i, γ x i 0 = x) :
    isTwiceDifferentiableAlong γ (bump L h) x ∧ secondDerivativeSum γ (bump L h) x =
      bump L h x * (L*secondDerivativeSum γ h x + L^2*derivativeSquareSum γ h x) := by
  constructor
  · intro i
    exact (contDiffAt_const.mul ((r i).sub contDiffAt_const)).exp
  unfold secondDerivativeSum derivativeSquareSum
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let u := h ∘ γ x i
  have du (t : ℝ) (c : ContDiffAt ℝ 2 u t) :
      HasDerivAt (bump L h ∘ γ x i) (bump L h (γ x i t) * (L * deriv u t)) t :=
    (((c.differentiableAt (by norm_num)).hasDerivAt.sub_const 2).const_mul L).exp
  have e : deriv (bump L h ∘ γ x i) =ᶠ[𝓝 0]
      fun t => bump L h (γ x i t) * (L * deriv u t) := by
    filter_upwards [(r i).eventually (by norm_num)] with t c using (du t c).deriv
  have a : DifferentiableAt ℝ (deriv u) 0 :=
    ((r i).derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero
  rw [e.deriv_eq]
  refine ((du 0 (r i)).mul (a.hasDerivAt.const_mul L)).deriv.trans ?_
  simp only [Function.comp_apply,o]
  unfold u
  ring

lemma log_bound {g b : ℝ} (p : 0 ≤ g) (l : g ≤ b) (pb : 0 < b) (ub : b ≤ 1) :
    -g * Real.log g ≤ b * (1 - Real.log b) := by
  have n := Real.log_nonpos pb.le ub
  rcases p.eq_or_lt with e|e
  · rw [← e]; simp; exact mul_nonneg pb.le (by linarith)
  have a := Real.log_le_sub_one_of_pos (div_pos pb e)
  rw [Real.log_div pb.ne' e.ne'] at a
  nlinarith [mul_le_mul_of_nonneg_left a e.le,div_mul_cancel₀ b e.ne',
    mul_le_mul_of_nonpos_right l n]

lemma exists_barrier_parameter {m C c : ℝ} (hm : 0 < m) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ L : ℝ, 1 < L ∧ Real.exp (-L) < c ∧ C*(1+3*L) < L*(-C) + L^2*m := by
  let L := 2+|1/c|+|6*C/m|
  have l : 1 < L := by unfold L; linarith [abs_nonneg (1/c),abs_nonneg (6*C/m)]
  refine ⟨L,l,?_,?_⟩
  · rw [Real.exp_neg,inv_lt_comm₀ (Real.exp_pos _) hc,← one_div]
    linarith [Real.add_one_le_exp L,show 1/c < L by unfold L; linarith [le_abs_self (1/c),abs_nonneg (6*C/m)]]
  · have a : 6*C < L*m := (div_lt_iff₀ hm).mp (by unfold L; linarith [abs_nonneg (1/c),le_abs_self (6*C/m)])
    nlinarith [mul_lt_mul_of_pos_left a (show 0 < L by linarith)]
end

section
open Set Filter Topology

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι] {γ : X → ι → ℝ → X}
theorem propagate_positivity {K : Set X} (kc : IsCompact K) {g h : X → ℝ}
    (cg : Continuous g) (ch : Continuous h) (nn : ∀ x ∈ K, 0 ≤ g x)
    (ub : ∀ x ∈ K, h x ≤ 1) {p : X} (pk : p ∈ K) (hp : 0 ≤ h p)
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (cont : Continuous (derivativeSquareSum γ h))
    (data : ∀ x ∈ K, h p ≤ h x → g x ≤ c →
      (∀ i, γ x i 0 = x ∧ ∀ᶠ t in 𝓝 0, γ x i t ∈ K) ∧
      isTwiceDifferentiableAlong γ g x ∧ isTwiceDifferentiableAlong γ h x ∧ 0 < derivativeSquareSum γ h x ∧ -C ≤ secondDerivativeSum γ h x ∧
      secondDerivativeSum γ g x ≤ C * (g x + -g x * Real.log (g x))) : 0 < g p := by
  by_contra! np
  have gp := le_antisymm np (nn p pk)
  let A := K ∩ {y | h p ≤ h y} ∩ {y | g y ≤ c}
  have ka : IsCompact A :=
    (kc.inter_right (isClosed_le continuous_const ch)).inter_right (isClosed_le cg continuous_const)
  obtain ⟨y,⟨⟨yk,hy⟩,gy⟩,m⟩ := ka.exists_isMinOn
    ⟨p,⟨⟨pk,show h p ≤ h p from le_rfl⟩,np.trans hc.le⟩⟩ cont.continuousOn
  obtain ⟨L,l,lc,large⟩ := exists_barrier_parameter (data y yk hy gy).2.2.2.1 hc hC
  have lp : 0 < L := by linarith
  let f := fun x => g x + (-1)*bump L h x
  have cf : Continuous f := by unfold f bump; fun_prop
  obtain ⟨x,xk,mn⟩ := kc.exists_isMinOn ⟨p,pk⟩ cf.continuousOn
  have a : g x + (-1)*bump L h x ≤ g p + (-1)*bump L h p := mn pk
  have bp : 0 < bump L h p := Real.exp_pos _
  have small : g x < bump L h x := by linarith
  have hpx : h p ≤ h x := by
    have e : bump L h p ≤ bump L h x := by linarith [nn x xk]
    linarith [le_of_mul_le_mul_left (Real.exp_le_exp.mp e) lp]
  have bu : bump L h x ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith [ub x xk])
  have gc := small.le.trans (bu.trans lc.le)
  obtain ⟨paths,rg,rh,_,dh,dg⟩ := data x xk hpx gc
  obtain ⟨rb,db⟩ := second_derivative_sum_bump L rh (fun i => (paths i).1)
  obtain ⟨rf,df⟩ := trace_affine (-1) rg rb
  have secondTest := at_min paths rf mn
  rw [df,db] at secondTest
  have pos : 0 < bump L h x := Real.exp_pos _
  have bl : bump L h x ≤ 1 := bu.trans (Real.exp_le_one_iff.mpr (by linarith))
  have b := log_bound (nn x xk) small.le pos bl
  have log : Real.log (bump L h x) = L*(h x-2) := Real.log_exp _
  have est : g x + -g x * Real.log (g x) ≤ bump L h x*(1+3*L) := by
    rw [log] at b
    have u : 2-L*(h x-2) ≤ 1+3*L := by nlinarith
    linarith [mul_le_mul_of_nonneg_left u pos.le]
  have low : C*(1+3*L) < L*secondDerivativeSum γ h x + L^2*derivativeSquareSum γ h x :=
    large.trans_le (add_le_add (mul_le_mul_of_nonneg_left dh lp.le)
      (mul_le_mul_of_nonneg_left (m (show x ∈ A from ⟨⟨xk,hpx⟩,gc⟩)) (sq_nonneg _)))
  linarith only [secondTest,dg,mul_le_mul_of_nonneg_left est hC,mul_lt_mul_of_pos_left low pos]
end

section
open Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}
lemma axis_height_self (a : unitSphere d) : axisHeight a a = 1 := by simp [axisHeight]
lemma axis_height_le_one (a x : unitSphere d) : axisHeight a x ≤ 1 := by
  simpa [axisHeight] using real_inner_le_norm a.val x.val
lemma axis_height_deriv (a x : unitSphere d) (i : Fin (d+1)) :
    deriv (axisHeight a ∘ arc x i) 0 = a.val i - axisHeight a x * x.val i := by
  let v := EuclideanSpace.single i (1:ℝ)
  let r := fun t => ‖coordinateLine x.val i t‖⁻¹
  have n : coordinateLine x.val i 0 ≠ 0 := by simpa [coordinateLine] using val_ne_zero x
  have c : ContDiffAt ℝ 2 (coordinateLine x.val i) 0 := by unfold coordinateLine; fun_prop
  have dr : DifferentiableAt ℝ r 0 :=
    ((c.norm ℝ n).inv (norm_ne_zero_iff.mpr n)).differentiableAt (by norm_num)
  have dl : HasDerivAt (coordinateLine x.val i) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x.val)
  have du : HasDerivAt (fun t => (arc x i t).val) (v + deriv r 0 • x.val) 0 := by
    have j := (dr.hasDerivAt.smul dl).congr_of_eventuallyEq (arc_eventually_eq_normalization x i)
    refine j.congr_deriv ?_
    have l : r 0 = 1 := by simp [r,coordinateLine]
    rw [l,one_smul]
    simp [coordinateLine]
  have k := (du.inner ℝ du).deriv
  have normeq : (fun t => ⟪(arc x i t).val,(arc x i t).val⟫) = fun _ => (1:ℝ) :=
    funext fun _ => axis_height_self _
  rw [normeq, deriv_const,arc_zero,real_inner_comm x.val] at k
  simp [inner_add_right,real_inner_smul_right,v,
    EuclideanSpace.inner_single_right] at k
  have l := ((hasDerivAt_const (0:ℝ) a.val).inner ℝ du).deriv
  refine l.trans ?_
  simp [inner_add_right,real_inner_smul_right,v,EuclideanSpace.inner_single_right,axisHeight]
  linear_combination -⟪a.val,x.val⟫ / 2 * k

lemma continuous_axis_height_derivative_square_sum (a : unitSphere d) : Continuous (derivativeSquareSum arc (axisHeight a)) := by
  unfold derivativeSquareSum
  simp_rw [axis_height_deriv]
  unfold axisHeight
  fun_prop
lemma axis_height_derivative_square_sum_pos (a x : unitSphere d) (p : 0 ≤ axisHeight a x) (ne : x ≠ a) : 0 < derivativeSquareSum arc (axisHeight a) x := by
  by_contra! h
  have eq : a.val = axisHeight a x • x.val := by
    ext i
    have l := Finset.single_le_sum (f:=fun i => deriv (axisHeight a ∘ arc x i) 0 ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    have j := l.trans h
    dsimp only at j
    rw [axis_height_deriv] at j
    change a.val i = axisHeight a x * x.val i
    nlinarith
  have norm := congrArg norm eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg p,norm_val_eq_one,norm_val_eq_one,mul_one] at norm
  rw [← norm,one_smul] at eq
  exact ne (Subtype.ext eq.symm)
end

section
open Set Filter Topology

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]
variable {K Q : Set X} {γ : X → ι → ℝ → X} {H w U b R B : X → ℝ}

theorem nonneg_of_barrier (kc : IsCompact K) (qo : IsOpen Q)
    (paths : ∀ x ∈ Q, ∀ i, γ x i 0 = x ∧ ∀ᶠ t in 𝓝 0, γ x i t ∈ K)
    (ch : Continuous H) (cw : Continuous w) (cb : Continuous b)
    (cr : Continuous R) (cB : Continuous B)
    (reg : ∀ x ∈ Q, isTwiceDifferentiableAlong γ H x ∧ isTwiceDifferentiableAlong γ w x ∧ isTwiceDifferentiableAlong γ b x)
    (eq : ∀ x ∈ Q, -secondDerivativeSum γ H x - U x*H x = R x ∧ -secondDerivativeSum γ w x = U x*w x ∧
      -secondDerivativeSum γ b x - U x*b x = B x)
    (hw : ∀ x ∈ K, 0 ≤ w x) (bd : ∀ x ∈ K, x ∉ Q → H x = 0)
    (hz : ∀ x ∈ K, w x = 0 → 0 < b x ∧ 0 < B x)
    (noZero : ∀ x ∈ Q, w x ≠ 0)
    (hr : ∀ x ∈ Q, 0 < R x) : ∀ x ∈ K, 0 ≤ H x := by
  intro p hp
  by_contra! neg
  obtain ⟨a,ha,na⟩ : ∃ a : ℝ, 0 < a ∧ H p + a*w p < 0 := by
    have co : Continuous (fun t : ℝ => H p + t*w p) := by fun_prop
    exact (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ H p + t*w p < 0 from
      (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
        ((co.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (gt_mem_nhds (by simpa using neg)))).exists
  let F := fun x => H x + a*w x
  have cf : Continuous F := by unfold F; fun_prop
  let N : Set (X × ℝ) := {y | 0 < F y.1 + y.2*b y.1} ∪
    ({y | y.1 ∈ Q} ∩ {y | 0 < R y.1 + y.2*B y.1}) ∪
    ({y | 0 < b y.1} ∩ {y | 0 < B y.1})
  have op : IsOpen N := by
    refine IsOpen.union (IsOpen.union (isOpen_lt continuous_const ?_)
      ((qo.preimage continuous_fst).inter (isOpen_lt continuous_const ?_)))
      ((isOpen_lt continuous_const (cb.comp continuous_fst)).inter
        (isOpen_lt continuous_const (cB.comp continuous_fst)))
    all_goals fun_prop
  have trialIncrement : K ×ˢ ({0} : Set ℝ) ⊆ N := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    by_cases q : x ∈ Q
    · exact Or.inl (Or.inr ⟨q,by simpa using hr x q⟩)
    rcases (hw x hx).eq_or_lt with e|e
    · exact Or.inr (hz x hx e.symm)
    · exact Or.inl (Or.inl (by simpa [F,bd x hx q] using mul_pos ha e))
  obtain ⟨_,v,_,vo,ku,zv,sub⟩ := generalized_tube_lemma kc isCompact_singleton op trialIncrement
  have co : Continuous (fun t : ℝ => F p + t*b p) := by fun_prop
  obtain ⟨e,he,ev,dirichletEnergy⟩ : ∃ e : ℝ, 0 < e ∧ e ∈ v ∧ F p + e*b p < 0 := by
    have h : ∀ᶠ t in 𝓝 (0:ℝ), F p + t*b p < 0 :=
      co.continuousAt.eventually (gt_mem_nhds (by simpa [F] using na))
    exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
      (((show ∀ᶠ t in 𝓝 (0:ℝ), t ∈ v from vo.mem_nhds (zv rfl)).and h).filter_mono
        nhdsWithin_le_nhds)).exists
  let f := fun x => F x + e*b x
  have good : ∀ x ∈ K, f x ≤ 0 → x ∈ Q ∧ 0 < R x + e*B x := by
    intro x hx l
    rcases sub (show (x,e) ∈ _ from ⟨ku hx,ev⟩) with (k|k)|k
    · exact absurd k (not_lt.mpr l)
    · exact k
    · have q : x ∈ Q := by
        by_contra nq
        have h : 0 ≤ F x := by unfold F; rw [bd x hx nq,zero_add]; exact mul_nonneg ha.le (hw x hx)
        exact l.not_gt (add_pos_of_nonneg_of_pos h (mul_pos he k.1))
      exact ⟨q,add_pos (hr x q) (mul_pos he k.2)⟩
  have cover : ∀ x ∈ K, 0 < f x ∨ 0 < w x := by
    intro x hx
    rcases (hw x hx).eq_or_lt with h|h
    · by_cases q : x ∈ Q
      ·
        exact False.elim (by exact noZero x q h.symm)
      left
      simpa [f,F,bd x hx q,← h] using mul_pos he (hz x hx h.symm).1
    exact Or.inr h
  obtain ⟨t,axisHeight,m,x,hx,z⟩ := exists_contact_point kc (show Continuous f by unfold f; fun_prop) cw hw cover hp dirichletEnergy
  obtain ⟨q,r⟩ := good x hx (by linarith [mul_nonneg axisHeight.le (hw x hx)])
  obtain ⟨u,vv,j⟩ := reg x q
  obtain ⟨u1,l1⟩ := trace_affine a u vv
  obtain ⟨u2,l2⟩ := trace_affine e u1 j
  obtain ⟨u3,l3⟩ := trace_affine t u2 vv
  have l := at_min (paths x q) u3 (fun y hy => le_trans (le_of_eq z) (m y hy))
  rw [l3,l2,l1] at l
  obtain ⟨eh,ew,eb⟩ := eq x q
  unfold f F at z
  exfalso
  have contra : (0:ℝ) < 0 := by
    linear_combination l + r - eh - (a+t)*ew - e*eb - U x*z
  exact lt_irrefl _ contra
end

section
open scoped RealInnerProductSpace
open Set Filter Topology

variable {d : ℕ}
def closedWedge (a : unitSphere d) (s : unitSphere d → ℝ) := {x | 0 ≤ axisHeight a x ∧ 0 ≤ s x}
def openWedge (a : unitSphere d) (s : unitSphere d → ℝ) := {x | 0 < axisHeight a x ∧ 0 < s x}

theorem axis_sign (a : unitSphere d) {s U : unitSphere d → ℝ} {H w : ambientSpace d → ℝ}
    (cs : Continuous s) (cu : Continuous U)
    (ch : ContDiff ℝ 2 H) (cw : ContDiff ℝ 2 w)
    (bd : ∀ x ∈ closedWedge a s, x ∉ openWedge a s → H x.val = 0)
    (hw : ∀ x ∈ closedWedge a s, 0 ≤ w x.val)
    (pw : ∀ x ∈ closedWedge a s, 0 < axisHeight a x → 0 < w x.val)
    (sol : ∀ x ∈ openWedge a s, -secondDerivativeSum arc (restrictToSphere w) x = U x*w x.val)
    (rhs : ∀ x ∈ openWedge a s, 0 < -secondDerivativeSum arc (restrictToSphere H) x - U x*H x.val) :
    ∀ x ∈ closedWedge a s, 0 ≤ H x.val := by
  have cz : Continuous (axisHeight a) := by unfold axisHeight; fun_prop
  have kc : IsCompact (closedWedge a s) :=
    ((isClosed_le continuous_const cz).inter (isClosed_le continuous_const cs)).isCompact
  have qo : IsOpen (openWedge a s) := (isOpen_lt continuous_const cz).inter (isOpen_lt continuous_const cs)
  have incl : openWedge a s ⊆ closedWedge a s := fun _ h => ⟨h.1.le,h.2.le⟩
  obtain ⟨M,hm⟩ := kc.bddAbove_image cu.continuousOn
  let C := |M|+1
  let b : ambientSpace d → ℝ := fun y => 1 + (-C)*⟪a.val,y⟫ ^ 2
  have sm : ContDiff ℝ 2 (fun y : ambientSpace d => ⟪a.val,y⟫) := (innerSL ℝ a.val).contDiff
  have cb : ContDiff ℝ 2 b := contDiff_const.add (contDiff_const.mul (sm.pow 2))
  have ce {f : ambientSpace d → ℝ} (h : ContDiff ℝ 2 f) : Continuous (restrictToSphere f) :=
    h.continuous.comp continuous_subtype_val
  refine nonneg_of_barrier (γ:=arc) (U:=U) (R:=fun x => -secondDerivativeSum arc (restrictToSphere H) x - U x*H x.val)
    (B:=fun x => -secondDerivativeSum arc (restrictToSphere b) x - U x*b x.val) kc qo ?_ (ce ch) (ce cw) (ce cb)
    ((continuous_second_derivative_sum ch).neg.sub (cu.mul (ce ch))) ((continuous_second_derivative_sum cb).neg.sub (cu.mul (ce cb)))
    (fun x _ => ⟨reg_ext ch x,reg_ext cw x,reg_ext cb x⟩) (fun x q => ⟨rfl,sol x q,rfl⟩)
    hw bd ?_ (fun x q => (pw x (incl q) q.1).ne') rhs
  · intro x q i
    have ca : ContinuousAt (arc x i) 0 :=
      IsInducing.subtypeVal.continuousAt_iff.mpr (smooth_arc x i).continuousAt
    refine ⟨arc_zero x i,?_⟩
    filter_upwards [ca.eventually (qo.mem_nhds (by simpa using q))] with t ht using incl ht
  · intro x hx e
    have h : axisHeight a x = 0 := le_antisymm (le_of_not_gt fun a => (pw x hx a).ne' e) hx.1
    have bv : b x.val = 1 := by unfold axisHeight at h; simp [b,h]
    have rz : isTwiceDifferentiableAlong arc (axisHeight a) x := reg_ext sm x
    have r2 : isTwiceDifferentiableAlong arc (fun y => axisHeight a y ^ 2) x := fun i => (rz i).pow 2
    have cc : isTwiceDifferentiableAlong arc (fun _ : unitSphere d => (1:ℝ)) x := fun _ => contDiffAt_const
    have db : secondDerivativeSum arc (restrictToSphere b) x = secondDerivativeSum arc (fun _ => 1) x + (-C)*secondDerivativeSum arc (fun y => axisHeight a y ^ 2) x :=
      (trace_affine (-C) cc r2).2
    have dc : secondDerivativeSum arc (fun _ => 1) x = 0 := by simp [secondDerivativeSum,Function.comp_def]
    have lo : 2 ≤ ∑ i, 2 * deriv (axisHeight a ∘ arc x i) 0 ^ 2 := by
      simp_rw [axis_height_deriv,h,zero_mul,sub_zero]
      have ss : ∑ i, a.val i ^ 2 = 1 := by
        simpa [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq a.val).symm
      rw [← Finset.mul_sum,ss,mul_one]
    change restrictToSphere w x = 0 at e
    simp only [restrictToSphere] at *
    rw [bv,db,dc,square_zero rz h (arc_zero x)]
    have l : U x ≤ M := hm (mem_image_of_mem U hx)
    have cp : 0 < C := by unfold C; positivity
    constructor
    · norm_num
    · nlinarith [mul_le_mul_of_nonneg_left lo cp.le,show M < C by unfold C; linarith [le_abs_self M]]
end

section
open Set Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (unitSphere d)} {f : ambientSpace d → ℝ}
theorem positive_on (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (cf : ContDiff ℝ 2 f) (nn : ∀ x ∈ Ω, 0 ≤ f x.val)
    {C : ℝ} (cp : 0 ≤ C)
    (ineq : ∀ x ∈ Ω, f x.val ≤ 1 →
      secondDerivativeSum arc (restrictToSphere f) x ≤ C*(f x.val + -f x.val * Real.log (f x.val)))
    {a : unitSphere d} (ha : a ∈ Ω) (pa : 0 < f a.val) : ∀ x ∈ Ω, 0 < f x.val := by
  let P := {x : unitSphere d | 0 < f x.val}
  have cg : Continuous (restrictToSphere f) := cf.continuous.comp continuous_subtype_val
  have po : IsOpen P := isOpen_lt continuous_const cg
  have localStep : ∀ p ∈ Ω, p ∈ closure P → p ∈ P := by
    intro p hp cl
    obtain ⟨r,rp,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds hp)
    let K := Metric.closedBall p r
    have kc : IsCompact K := isCompact_closedBall _ _
    have ct : Continuous (fun y => axisHeight y p) := by unfold axisHeight; fun_prop
    have openNear : {y | 1 - r^2/8 < axisHeight y p ∧ 0 < axisHeight y p} ∈ 𝓝 p :=
      inter_mem (ct.continuousAt.eventually (lt_mem_nhds (by dsimp; rw [axis_height_self]; nlinarith)))
        (ct.continuousAt.eventually (lt_mem_nhds (by dsimp; rw [axis_height_self]; norm_num)))
    obtain ⟨y,⟨near,yp⟩,py⟩ := mem_closure_iff_nhds.mp cl _ openNear
    have yh : 1 - r^2/8 < axisHeight y p := near
    have yp' : 0 < axisHeight y p := yp
    have fy : 0 < f y.val := py
    have smooth : ContDiff ℝ 2 (fun u : ambientSpace d => ⟪y.val,u⟫) := (innerSL ℝ y.val).contDiff
    have cd : Continuous (secondDerivativeSum arc (axisHeight y)) := continuous_second_derivative_sum smooth
    obtain ⟨M,hm⟩ := kc.bddAbove_image cd.neg.continuousOn
    let B := max M C
    have bc : C ≤ B := le_max_right _ _
    have bp := cp.trans bc
    have ct' : Continuous (axisHeight y) := by unfold axisHeight; fun_prop
    have inside (x : unitSphere d) (hx : axisHeight y p ≤ axisHeight y x) : dist x y < r/2 := by
      rw [Subtype.dist_eq, dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) (half_pos rp).le,norm_sub_sq_real,
        real_inner_comm y.val,norm_val_eq_one,norm_val_eq_one]
      unfold axisHeight at hx yh
      nlinarith
    refine propagate_positivity (γ:=arc) kc cg ct' (fun x k => nn x (sub k)) (fun x _ => axis_height_le_one y x)
      (Metric.mem_closedBall_self rp.le) yp'.le (lt_min (half_pos fy) one_pos) bp (continuous_axis_height_derivative_square_sum y) ?_
    intro x k h l
    obtain ⟨low,one⟩ := le_min_iff.mp l
    have ne : x ≠ y := by rintro rfl; unfold restrictToSphere at low; linarith
    refine ⟨?_,reg_ext cf x,reg_ext smooth x,axis_height_derivative_square_sum_pos y x (yp'.le.trans h) ne,?_,?_⟩
    · intro i
      have ca : ContinuousAt (arc x i) 0 :=
        IsInducing.subtypeVal.continuousAt_iff.mpr (smooth_arc x i).continuousAt
      have xp : dist x p < r := by linarith [dist_triangle x y p,inside x h,inside p le_rfl,dist_comm p y]
      refine ⟨arc_zero x i,?_⟩
      filter_upwards [ca.eventually (Metric.closedBall_mem_nhds_of_mem (by simpa using xp :
        arc x i 0 ∈ Metric.ball p r))] with t ht using ht
    · have j : -secondDerivativeSum arc (axisHeight y) x ≤ M := hm (mem_image_of_mem _ k)
      unfold B; linarith [le_max_left M C]
    · apply (ineq x (sub k) one).trans
      have g := nn x (sub k)
      exact mul_le_mul_of_nonneg_right bc (add_nonneg g
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr g) (Real.log_nonpos g one)))
  have cover : Ω ⊆ P ∪ (closure P)ᶜ := fun x hx =>
    or_iff_not_imp_left.mpr fun h j => h (localStep x hx j)
  exact fun x hx => conn.subset_left_of_subset_union po isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) cover ⟨a,ha,pa⟩ hx

theorem sphere_positive {d : ℕ} (hd : 0 < d) {f : ambientSpace d → ℝ}
    (cf : ContDiff ℝ 2 f) (nn : ∀ x : unitSphere d, 0 ≤ f x.val)
    {a : unitSphere d} (pa : 0 < f a.val) {V : unitSphere d → ℝ} (cv : Continuous V)
    (el : ∀ x : unitSphere d, -secondDerivativeSum arc (restrictToSphere f) x = d * (f x.val * Real.log (f x.val)) + V x*f x.val) :
    ∀ x : unitSphere d, 0 < f x.val := by
  obtain ⟨M,hm⟩ := isCompact_univ.bddAbove_image cv.neg.continuousOn
  have rank : 1 < Module.rank ℝ (ambientSpace d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [ambientSpace]; omega)
  letI : PreconnectedSpace (unitSphere d) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere rank 0 1)
  have l : (d:ℝ) ≤ max M d := le_max_right _ _
  refine fun x => positive_on isOpen_univ isPreconnected_univ cf (fun y _ => nn y)
    ((Nat.cast_nonneg d).trans l) ?_ (mem_univ a) pa x (mem_univ x)
  intro y _ h
  have u : -V y ≤ M := hm (mem_image_of_mem _ (mem_univ y))
  have b := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (nn y)) (Real.log_nonpos (nn y) h)
  linarith [el y,mul_le_mul_of_nonneg_right (u.trans (le_max_left M (d:ℝ))) (nn y),
    mul_le_mul_of_nonneg_right l b]
end

section
open Set Filter Topology

theorem exists_minimum_of_compact_sublevels {X : Type*} (A : Set X) (ne : A.Nonempty) (E P : X → ℝ)
    (nn : ∀ x ∈ A, 0 ≤ E x) {a b : ℝ} (pa : 0 < a)
    (co : ∀ x ∈ A, a*E x-b ≤ E x+P x)
    (compact : ∀ u : ℕ → X, ∀ C : ℝ, (∀ i, u i ∈ A ∧ E (u i) ≤ C) →
      ∃ v ∈ A, ∃ s : ℕ → ℕ, StrictMono s ∧
        Tendsto (fun i => P (u (s i))) atTop (𝓝 (P v)) ∧
        ∀ L, Tendsto (fun i => E (u (s i))) atTop (𝓝 L) → E v ≤ L) :
    ∃ v ∈ A, ∀ x ∈ A, E v + P v ≤ E x + P x := by
  let J := fun x => E x + P x
  have lb : BddBelow (J '' A) := by
    refine ⟨-b,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact le_trans (by linarith [mul_nonneg pa.le (nn x hx)]) (co x hx)
  obtain ⟨j,dec,lim,mem⟩ := exists_seq_tendsto_sInf (ne.image J) lb
  choose u hu eu using mem
  have bound (i : ℕ) : u i ∈ A ∧ E (u i) ≤ (j 0+b)/a := by
    refine ⟨hu i,(le_div_iff₀ pa).mpr ?_⟩
    have e : E (u i)+P (u i) = j i := eu i
    linarith [co _ (hu i),dec (Nat.zero_le i)]
  obtain ⟨v,hv,s,hs,lp,lsc⟩ := compact u _ bound
  have l := (lim.comp hs.tendsto_atTop).sub lp
  have le := lsc _ (l.congr (fun i => by
    change j (s i) - P (u (s i)) = E (u (s i))
    rw [← eu]; unfold J; ring))
  refine ⟨v,hv,fun x hx => le_trans ?_ (csInf_le lb (mem_image_of_mem J hx))⟩
  linarith
end

section
open Set MeasureTheory Filter Topology

variable {d : ℕ}

theorem arc_lap (f : ambientSpace d → ℝ) (x : unitSphere d) :
    TiltedSphere.secondDerivativeSum TiltedSphere.arc (TiltedSphere.restrictToSphere f) x = sphereLaplacian f x := by
  apply Finset.sum_congr rfl
  intro i _
  exact ((TiltedSphere.arc_eventually_eq_normalization x i).fun_comp f).deriv.deriv_eq

theorem strong_maximum_principle (d : ℕ) : strongMaximumPrinciple d := by
  intro Ω u C op conn cu h
  by_cases z : ∀ x ∈ Ω, u x.val = 0
  · exact Or.inl z
  push Not at z
  obtain ⟨a,ha,ne⟩ := z
  refine Or.inr (TiltedSphere.positive_on op conn cu (fun x hx => (h x hx).1)
    (abs_nonneg C) ?_ ha ((h a ha).1.lt_of_ne ne.symm))
  intro x hx l
  rw [arc_lap]
  obtain ⟨p,b⟩ := h x hx
  exact b.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) p).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p) (Real.log_nonpos p l))) (abs_nonneg C)))

theorem positive_el (hd : 0 < d) {u : ambientSpace d → ℝ} (cu : ContDiff ℝ 2 u)
    (hn : ∀ x : unitSphere d, 0 ≤ u x.val) (mass : (∫ x : unitSphere d, u x.val ^ 2 ∂sigma d) = 1)
    {V : unitSphere d → ℝ} (cv : Continuous V)
    (el : ∀ x : unitSphere d, -sphereLaplacian u x = d * (u x.val * Real.log (u x.val)) + V x*u x.val) :
    ∀ x : unitSphere d, 0 < u x.val := by
  have pos : ∃ x : unitSphere d, 0 < u x.val := by
    by_contra! h
    have e : (fun x : unitSphere d => u x.val ^ 2) = fun _ => 0 :=
      funext fun x => by rw [le_antisymm (h x) (hn x)]; norm_num
    rw [e] at mass
    simp at mass
  obtain ⟨x,p⟩ := pos
  exact sphere_positive hd cu hn p cv (fun y => by rw [arc_lap]; exact el y)

def rellich (d : ℕ) := ∀ q : ℝ, 2 < q → (d : ℝ)*(q-2) < 2*q →
  ∀ u : ℕ → SobolevPair d, ∀ C : ℝ, (∀ i, u i ∈ admissible d ∧ dirichletEnergy (u i).2 ≤ C) →
  ∃ v ∈ admissible d, ∃ s : ℕ → ℕ, StrictMono s ∧
    Tendsto (fun i => ∫ x, |(u (s i)).1 x - v.1 x| ^ q ∂sigma d) atTop (𝓝 0) ∧
    ∀ L, Tendsto (fun i => dirichletEnergy (u (s i)).2) atTop (𝓝 L) → dirichletEnergy v.2 ≤ L

theorem direct_of_rellich (ne : (admissible d).Nonempty) (rel : rellich d) : directMethod d := by
  intro q P a b q2 sub pa co pc
  have m := TiltedSphere.exists_minimum_of_compact_sublevels (admissible d) ne (fun u => dirichletEnergy u.2) (fun u => P u.1)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) pa (b:=b)
    (fun u h => co _ _ h.1 h.2)
  have ex := m (by
    intro u C h
    obtain ⟨v,hv,s,hs,l,e⟩ := rel q q2 sub u C h
    exact ⟨v,hv,s,hs,pc (fun i => (u (s i)).1) (fun i => (u (s i)).2) _ _ C
      (fun i => ⟨(h _).1.1,(h _).2,(h _).1.2⟩) hv.1 l,e⟩)
  obtain ⟨v,hv,le⟩ := ex
  exact ⟨v.1,v.2,hv.1,hv.2,fun f G h n => le (f,G) ⟨h,n⟩⟩
end

end TiltedSphere
