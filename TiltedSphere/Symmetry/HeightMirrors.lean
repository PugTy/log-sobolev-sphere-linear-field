import TiltedSphere.Basic.HeightField
import TiltedSphere.Main.TheoremOne

/-! Order the two reflected differences on a quarter sphere. Exclude transverse variation by stationarity under rotations. -/

noncomputable section
namespace TiltedSphere

section
open Set Filter Topology
namespace HeightField
variable {d : ℕ} {ρ : ℝ} {P Q : unitSphere d → ℝ} {a b m : ambientSpace d → ℝ} {Ω : Set (unitSphere d)}
def fieldSol (ρ : ℝ) (P : unitSphere d → ℝ) (a : ambientSpace d → ℝ) :=
  ContDiff ℝ 2 a ∧ (∀ x : unitSphere d, 0 < a x.val) ∧
  ∀ x : unitSphere d, -sphereLaplacian a x = ρ*(a x.val * Real.log (a x.val)) + P x*a x.val

lemma field_lap_local (op : IsOpen Ω) {x : unitSphere d} (hx : x ∈ Ω)
    (e : ∀ y ∈ Ω, a y.val = b y.val) : sphereLaplacian a x = sphereLaplacian b x := by
  rw [← arc_lap,← arc_lap]
  apply Finset.sum_congr rfl
  intro i _
  have c : ContinuousAt (arc x i) 0 :=
    IsInducing.subtypeVal.continuousAt_iff.mpr (smooth_arc x i).continuousAt
  have t : restrictToSphere a ∘ arc x i =ᶠ[𝓝 0] restrictToSphere b ∘ arc x i := by
    filter_upwards [c.eventually (op.mem_nhds (by rw [arc_zero]; exact hx))] with s h
    exact e _ h
  exact t.deriv.deriv_eq

lemma field_compare (hr : 0 < ρ) (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (cv : Continuous P) (ha : fieldSol ρ P a) (hb : fieldSol ρ Q b)
    (ord : ∀ x ∈ Ω, Q x ≤ P x) (le : ∀ x ∈ Ω, b x.val ≤ a x.val) :
    (∀ x ∈ Ω, a x.val = b x.val) ∨ ∀ x ∈ Ω, b x.val < a x.val := by
  have cl : Continuous (fun x : unitSphere d => -(ρ*Real.log (b x.val)+P x)) :=
    ((continuous_const.mul ((hb.1.continuous.comp continuous_subtype_val).log
      (fun x => (hb.2.1 x).ne'))).add cv).neg
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn cl.continuousOn
  suffices H : ∀ x ∈ Ω, 0 ≤ (a-b) x.val ∧ sphereLaplacian (a-b) x ≤ K*(a-b) x.val by
    simpa only [Pi.sub_apply,sub_eq_zero,sub_pos] using
      strong_maximum_principle d Ω (a-b) K op conn (ha.1.sub hb.1) H
  intro x hx
  have h := le x hx
  have p := hb.2.1 x
  have H := hK x (mem_univ _)
  rw [Real.norm_eq_abs] at H
  refine ⟨sub_nonneg.mpr h,?_⟩
  rw [lap_sub ha.1 hb.1,Pi.sub_apply]
  have F := mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) H) (sub_nonneg.mpr h)
  have G := mul_le_mul_of_nonneg_left (Real.log_le_log p h) (mul_pos hr (ha.2.1 x)).le
  linarith only [F,G,ha.2.2 x,hb.2.2 x,mul_le_mul_of_nonneg_right (ord x hx) p.le]

theorem field_forced (hr : 0 < ρ) (op : IsOpen Ω) (conn : IsPreconnected Ω)
    (cv : Continuous P) (hm : fieldSol ρ P m) (hb : fieldSol ρ Q b)
    (ord : ∀ x ∈ Ω, Q x ≤ P x) (strict : ∃ x ∈ Ω, Q x < P x)
    (sort : ∀ x ∈ Ω, m x.val = max (a x.val) (b x.val)) :
    ∀ x ∈ Ω, b x.val < a x.val := by
  rcases field_compare hr op conn cv hm hb ord
    (fun x hx => (le_max_right _ _).trans_eq (sort x hx).symm) with e|e
  · obtain ⟨x,hx,t⟩ := strict
    have r := hm.2.2 x
    rw [field_lap_local op hx e,e x hx] at r
    linarith [hb.2.2 x,mul_lt_mul_of_pos_right t (hb.2.1 x)]
  intro x hx
  have r := e x hx
  rw [sort x hx] at r
  exact (lt_max_iff.mp r).resolve_right (lt_irrefl _)
end HeightField
end

section
open Set
namespace HeightField
variable {d : ℕ}
theorem field_quarter {ρ : ℝ} (hr : 0 < ρ) (a : unitSphere d) {V W : unitSphere d → ℝ} (cv : Continuous V)
    (vw : ∀ x ∈ openWedge a height, W x ≤ V x)
    {A B C D : ambientSpace d → ℝ} (ea : fieldSol ρ V A) (eb : fieldSol ρ V B)
    (ec : fieldSol ρ W C) (ed : fieldSol ρ W D)
    (side : ∀ x ∈ closedWedge a height, axisHeight a x = 0 →
      A x.val = B x.val ∧ C x.val = D x.val)
    (equator : ∀ x ∈ closedWedge a height, height x = 0 → A x.val = C x.val ∧ B x.val = D x.val)
    (ab : ∀ x ∈ closedWedge a height, 0 < axisHeight a x → B x.val < A x.val)
    (order : ∀ x ∈ openWedge a height, D x.val < C x.val ∧ C x.val < A x.val ∧ D x.val < B x.val) :
    ∀ x ∈ openWedge a height, C x.val - D x.val ≤ A x.val - B x.val ∧
      0 < A x.val^2 - B x.val^2 - C x.val^2 + D x.val^2 := by
  let U := comparisonPotential ρ V (restrictToSphere A) (restrictToSphere B)
  have cu : Continuous U := cv.add (continuous_const.mul
    (continuous_log_secant_slope (ea.1.continuous.comp continuous_subtype_val)
      (eb.1.continuous.comp continuous_subtype_val) ea.2.1 eb.2.1))
  have sol (x : unitSphere d) : -sphereLaplacian (A-B) x = U x * ((A-B) x.val) := by
    rw [lap_sub ea.1 eb.1]
    simp only [U,comparisonPotential,restrictToSphere,Pi.sub_apply]
    linear_combination ea.2.2 x - eb.2.2 x + ρ*mul_log_secant_slope (ea.2.1 x) (eb.2.1 x)
  have cmp : ∀ x ∈ closedWedge a height, 0 ≤ ((A-B)-(C-D)) x.val := by
    refine axis_sign (H:=(A-B)-(C-D)) (w:=A-B) a (by unfold height; fun_prop) cu
      ((ea.1.sub eb.1).sub (ec.1.sub ed.1)) (ea.1.sub eb.1) ?_ ?_ ?_ ?_ ?_
    · intro x k nq
      simp only [Pi.sub_apply]
      rcases k.1.eq_or_lt with h|h
      · rw [(side x k h.symm).1,(side x k h.symm).2]; ring
      have e := equator x k (le_antisymm (le_of_not_gt fun l => nq ⟨h,l⟩) k.2)
      rw [e.1,e.2]; ring
    · intro x k
      rcases k.1.eq_or_lt with h|h
      · simp [(side x k h.symm).1]
      exact sub_nonneg.mpr (ab x k h).le
    · exact fun x k h => sub_pos.mpr (ab x k h)
    · intro x _
      rw [arc_lap,sol]
    · intro x q
      rw [arc_lap,lap_sub (a:=A-B) (b:=C-D) (ea.1.sub eb.1) (ec.1.sub ed.1),lap_sub ec.1 ed.1]
      obtain ⟨cd,ac,bd⟩ := order x q
      have r := rhs_four_pos hr (ed.2.1 x) ac bd cd
      have s := sol x
      simp only [U,comparisonPotential,restrictToSphere,Pi.sub_apply] at s ⊢
      have add := mul_nonneg (sub_nonneg.mpr (vw x q)) (sub_nonneg.mpr cd.le)
      linear_combination r + add - s + ec.2.2 x - ed.2.2 x + ρ*mul_log_secant_slope (ec.2.1 x) (ed.2.1 x)
  intro x q
  have k : x ∈ closedWedge a height := ⟨q.1.le,q.2.le⟩
  have h := cmp x k
  simp only [Pi.sub_apply] at h
  obtain ⟨cd,ac,bd⟩ := order x q
  exact ⟨sub_nonneg.mp h,square_gap (ec.2.1 x).le (ed.2.1 x).le bd (ab x k q.1) (by linarith)⟩
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B : ℝ → ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}
def fieldLogMass (f : unitSphere d → ℝ) := ∫ x, f x^2 * Real.log (f x^2) ∂sigma d
def fieldIntegral (B : ℝ → ℝ) (f : unitSphere d → ℝ) := ∫ x, B (height x)*f x^2 ∂sigma d
def fieldFunctional (ρ : ℝ) (B : ℝ → ℝ) (v : SobolevPair d) :=
  dirichletEnergy v.2 - ρ/2 * fieldLogMass v.1 + fieldIntegral B v.1/4
def fieldLeast (ρ : ℝ) (B : ℝ → ℝ) (v : SobolevPair d) :=
  v ∈ admissible d ∧ ∀ w ∈ admissible d, fieldFunctional ρ B v ≤ fieldFunctional ρ B w
def fieldCoeff (B : ℝ → ℝ) (c : ℝ) (x : unitSphere d) := c-B (height x)/4
def fieldRegular (d : ℕ) (ρ : ℝ) (B : ℝ → ℝ) :=
  ∀ v : SobolevPair d, fieldLeast ρ B v → ∃ g, fieldSol ρ (fieldCoeff B (fieldFunctional ρ B v)) g ∧
    ∀ᵐ x ∂sigma d, |v.1 x| = g x.val
def fieldFavors (B : ℝ → ℝ) (a : unitSphere d) :=
  ∀ x : unitSphere d, 0 ≤ axisHeight a x → B (height x) ≤ B (height (flipPt a x))

lemma field_sort_field_le {a : unitSphere d} (o : fieldFavors B a) (c : Continuous (fun x : unitSphere d => B (height x)))
    {f : unitSphere d → ℝ} (cf : Continuous f) (p : ∀ x, 0 < f x) :
    fieldIntegral B (sortPair a f) ≤ fieldIntegral B f := by
  apply paired_le a (cont_int (c.mul ((sort_cont a f cf).pow 2)))
    (cont_int (c.mul (cf.pow 2)))
  intro x
  rcases sort_exchange a f x with ⟨e,l⟩|⟨e,l⟩
  · rw [e,l]
  rw [e,l]
  by_cases h : 0 ≤ axisHeight a x
  · have r : f x ≤ f (flipPt a x) := by
      rw [sortPair,if_pos h] at e
      exact (le_max_left _ _).trans_eq e
    nlinarith [mul_nonneg (sub_nonneg.mpr (o x h))
      (sub_nonneg.mpr (pow_le_pow_left₀ (p x).le r 2))]
  have r : f (flipPt a x) ≤ f x := by
    rw [sortPair,if_neg h] at e
    exact e.symm.le.trans (min_le_left _ _)
  have w := o (flipPt a x) (by
    rw [show axisHeight a (flipPt a x) = _ from mirror_axis a x]
    exact neg_nonneg.mpr (not_le.mp h).le)
  rw [flip_twice] at w
  nlinarith [mul_nonneg (sub_nonneg.mpr w)
    (sub_nonneg.mpr (pow_le_pow_left₀ (p _).le r 2))]

lemma field_abs_least (hd : 0 < d) (m : fieldLeast ρ B v)
    (e : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val) :
    ∃ G, fieldLeast ρ B (restrictToSphere g,G) ∧ fieldFunctional ρ B (restrictToSphere g,G) = fieldFunctional ρ B v := by
  have h := (weak_gradient_modulus hd _ _ m.1.1).congr_ae (g:=restrictToSphere g) e
  have s : ∀ᵐ x ∂sigma d, (restrictToSphere g x)^2 = v.1 x^2 := by
    filter_upwards [e] with x hx
    rw [restrictToSphere,← hx,sq_abs]
  have adm : (restrictToSphere g,_) ∈ admissible d := ⟨h,(integral_congr_ae s).trans m.1.2⟩
  have q := m.2 _ adm
  have l : dirichletEnergy (fun x => polarity (v.1 x) • v.2 x) ≤ dirichletEnergy v.2 := by
    apply integral_mono h.2.1.norm.integrable_sq m.1.1.2.1.norm.integrable_sq
    intro x
    dsimp only
    unfold polarity
    split_ifs <;> simp
  have a : fieldLogMass (restrictToSphere g) = fieldLogMass v.1 := by
    apply integral_congr_ae
    filter_upwards [s] with x hx
    rw [hx]
  have b : fieldIntegral B (restrictToSphere g) = fieldIntegral B v.1 := by
    apply integral_congr_ae
    filter_upwards [s] with x hx
    rw [hx]
  refine ⟨_,⟨adm,?_⟩,?_⟩
  · intro w hw
    apply le_trans _ (m.2 w hw)
    simp only [fieldFunctional,a,b]; gcongr
  apply le_antisymm _ q
  simp only [fieldFunctional,a,b]; gcongr
lemma field_sorted_sol (hd : 0 < d) (reg : fieldRegular d ρ B) (m : fieldLeast ρ B v)
    (e : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val)
    (b : fieldSol ρ (fieldCoeff B (fieldFunctional ρ B v)) g) {a : unitSphere d} (o : fieldFavors B a)
    (c : Continuous (fun x : unitSphere d => B (height x))) :
    ∃ u, fieldSol ρ (fieldCoeff B (fieldFunctional ρ B v)) u ∧
      ∀ x : unitSphere d, 0 < axisHeight a x → u x.val = max (g x.val) (g (mirror a x.val)) := by
  obtain ⟨G,mg,jg⟩ := field_abs_least hd m e
  have h : isWeakGradient (restrictToSphere g) G := mg.1.1
  have hs := weak_sort a G (weak_gradient_modulus hd) b.1 h
  have cf : Continuous (restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  have cs := sort_cont a _ cf
  have ex := sort_exchange a (restrictToSphere g)
  have n := (ex.cost (k:=0) cf cs (.inl rfl)).1
  have t := ex.integral cf cs (continuous_const (y:=(1:ℝ))) (fun _ => rfl)
    (Real.continuous_mul_log.comp (show Continuous (fun s : ℝ => s^2) by fun_prop))
  simp only [one_mul,Function.comp_apply] at t
  have l := paired_le a hs.2.1.norm.integrable_sq h.2.1.norm.integrable_sq
    (sort_cost a (restrictToSphere g) G)
  have ad : (sortPair a (restrictToSphere g),_) ∈ admissible d := ⟨hs,n.trans mg.1.2⟩
  have q := mg.2 _ ad
  have eq := q.antisymm (by
    simp only [fieldFunctional,fieldLogMass,t]
    exact add_le_add (sub_le_sub l le_rfl) (div_le_div_of_nonneg_right
      (field_sort_field_le o c cf b.2.1) (by norm_num)))
  obtain ⟨u,bu,eu⟩ := reg _ ⟨ad,fun w hw => eq.ge.trans (mg.2 w hw)⟩
  rw [← eq,jg] at bu
  have cu : Continuous (restrictToSphere u) := bu.1.continuous.comp continuous_subtype_val
  have same := (cu.ae_eq_iff_eq cs (μ:=sigma d)).mp (by
    filter_upwards [eu] with x hx
    have r : 0 ≤ sortPair a (restrictToSphere g) x := by
      unfold sortPair
      split
      · exact le_max_of_le_left (b.2.1 x).le
      exact le_min (b.2.1 x).le (b.2.1 (flipPt a x)).le
    exact hx.symm.trans (abs_of_nonneg r))
  exact ⟨u,bu,fun x hx => (congrFun same x).trans (if_pos hx.le)⟩
end HeightField
end

section
open Set Filter
open scoped Topology
namespace HeightField
theorem field_north {B : ℝ → ℝ} (s : fieldSigns B)
    (c : ContinuousOn B (Icc (-1:ℝ) 1))
    (d : ∀ x ∈ Ioo (-1:ℝ) 1, DifferentiableAt ℝ B x) :
    (∀ x ∈ Icc (0:ℝ) 1, B x ≤ B (-x)) ∧ ∃ x ∈ Ioo (0:ℝ) 1, B x < B (-x) := by
  let D := fun x => B x - B (-x)
  have cd : ContinuousOn D (Icc (0:ℝ) 1) := by
    refine (c.mono ?_).sub (c.comp continuous_neg.continuousOn ?_)
    · rintro x ⟨l,u⟩
      exact ⟨by linarith,u⟩
    rintro x ⟨l,u⟩
    constructor <;> linarith
  have der (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
      HasDerivAt D (deriv B x + deriv B (-x)) x := by
    obtain ⟨l,u⟩ := hx
    have a := (d x ⟨by linarith,u⟩).hasDerivAt
    have b := (d (-x) ⟨by linarith,by linarith⟩).hasDerivAt
    simpa [D,Function.comp_def,sub_neg_eq_add] using
      a.sub (b.comp x (hasDerivAt_id' x).neg)
  have mono : AntitoneOn D (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) cd
    · rw [interior_Icc]
      exact fun x hx => (der x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(der x hx).deriv]
    exact (s.1 _ hx).2
  have h (x) (hx : x ∈ Icc (0:ℝ) 1) : B x ≤ B (-x) := by
    simpa [D] using mono (left_mem_Icc.mpr zero_le_one) hx hx.1
  refine ⟨h,?_⟩
  by_contra! no
  obtain ⟨t,ht,st⟩ := s.2
  have e : D =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact sub_eq_zero.mpr ((h x (Ioo_subset_Icc_self hx)).antisymm (no x hx))
  have g := (der t ht).deriv
  rw [e.deriv_eq,deriv_const'] at g
  linarith
end HeightField
end

section
open MeasureTheory Set Submodule
open scoped RealInnerProductSpace
namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B : ℝ → ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

lemma fieldSol.pull {P : unitSphere d → ℝ} (e : fieldSol ρ P g) (a : unitSphere d) :
    fieldSol ρ (P ∘ flipPt a) (g ∘ mirror a) := by
  refine ⟨e.1.comp (mirror a).contDiff,fun x => e.2.1 (flipPt a x),?_⟩
  intro x
  rw [lap_isometry e.1,e.2.2]
  rfl
lemma field_z_vertical {a : unitSphere d} (ha : height a = 0) (x : unitSphere d) : height (flipPt a x) = height x := by
  rw [← pole_height,← pole_height x]
  exact mirror_transverse ((pole_height a).trans ha) x
lemma field_open_side (a : unitSphere d) : IsOpen {x | 0 < axisHeight a x} :=
  isOpen_lt continuous_const (by unfold axisHeight; fun_prop)
lemma field_coeff_cont (c : Continuous (fun x : unitSphere d => B (height x))) (r : ℝ) :
    Continuous (fieldCoeff (d:=d) B r) := continuous_const.sub (c.div_const _)

variable (hd : 0 < d) (hr : 0 < ρ) (reg : fieldRegular d ρ B) (m : fieldLeast ρ B v)
    (e : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val)
    (b : fieldSol ρ (fieldCoeff B (fieldFunctional ρ B v)) g)
    (c : Continuous (fun x : unitSphere d => B (height x)))
include hd hr reg m e b c
lemma field_north_pref (s : ∀ t ∈ Icc (0:ℝ) 1, B t ≤ B (-t))
    (p : ∃ t ∈ Ioo (0:ℝ) 1, B t < B (-t)) : prefersSide g (pole d) := by
  have o : fieldFavors B (pole d) := by
    intro x h
    rw [flip_height]
    rw [pole_height] at h
    exact s _ ⟨h,(abs_le.mp (abs_height_le_one x)).2⟩
  obtain ⟨u,hu,r⟩ := field_sorted_sol hd reg m e b o c
  apply field_forced hr (field_open_side _) (hemi_connected _) (field_coeff_cont c _) hu (b.pull _) _ _ r
  · intro x hx
    simp only [Function.comp_apply,fieldCoeff]
    linarith [o x (le_of_lt hx)]
  obtain ⟨t,ht,w⟩ := p
  obtain ⟨x,hx⟩ := height_range hd (pole d) (show t ∈ Icc (-1:ℝ) 1 from
    ⟨by linarith [ht.1],ht.2.le⟩)
  refine ⟨x,show 0 < axisHeight (pole d) x by rw [hx]; exact ht.1,?_⟩
  rw [pole_height] at hx
  simp only [Function.comp_apply,fieldCoeff,flip_height,hx]
  linarith

lemma field_side_pref (a : unitSphere d) (ha : height a = 0) :
    (∀ x : unitSphere d, 0 < axisHeight a x → g x.val ≤ g (mirror a x.val)) ∨ prefersSide g a := by
  have o : fieldFavors B a := fun x _ => by rw [field_z_vertical ha]
  obtain ⟨u,hu,r⟩ := field_sorted_sol hd reg m e b o c
  rcases field_compare hr (field_open_side a) (hemi_connected a) (field_coeff_cont c _) hu (b.pull a)
    (by intro x _; simp [fieldCoeff,field_z_vertical ha])
    (fun x hx => (le_max_right _ _).trans_eq (r x hx).symm) with h|h
  · exact Or.inl fun x hx => (le_max_left _ _).trans_eq ((r x hx).symm.trans (h x hx))
  right
  intro x hx
  have w := h x hx
  rw [r x hx] at w
  exact (lt_max_iff.mp w).resolve_right (lt_irrefl _)

lemma field_transverse (n : ¬ latitude g 1) :
    ∃ a : unitSphere d, height a = 0 ∧ prefersSide g a := by
  by_contra no
  apply n
  apply latitude_iff_reflections.mpr
  refine ⟨pole d,fun x => by rw [pole_height],?_⟩
  intro u hu x
  by_cases q : u = 0
  · rw [reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr
      (show ⟪u,x.val⟫ = 0 by simp [q]))]
  let a : unitSphere d := ⟨‖u‖⁻¹ • u,by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) q⟩
  have ha : ⟪(pole d).val,a.val⟫ = 0 := by simp [a,real_inner_smul_right,hu]
  have za : height a = 0 := (pole_height a).symm.trans ha
  have inv (y : unitSphere d) : height (flipPt a y)^2 = height y^2 := by
    rw [← pole_height,← pole_height y]
    exact congrArg (· ^ 2) (mirror_transverse ha y)
  have eq : mirror a = (ℝ ∙ u)ᗮ.reflection := by
    unfold mirror
    change (ℝ ∙ (‖u‖⁻¹ • u))ᗮ.reflection = _
    simp only [span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr q)))]
  rw [← eq]
  have l := field_side_pref hd hr reg m e b c a za
  have zo : height (oppositePole a) = 0 := by rw [← pole_height]; simp [axisHeight,oppositePole,inner_neg_right,ha]
  have r := field_side_pref hd hr reg m e b c (oppositePole a) zo
  apply mirror_eq_of_half_sphere_eq a _ x
  intro y hy
  have w := l.resolve_right (fun h => no ⟨a,za,h⟩) y hy
  have t := r.resolve_right (fun h => no ⟨_,zo,h⟩) (flipPt a y) (by
    change 0 < ⟪-a.val,(act (mirror a) y).val⟫
    rw [inner_neg_left]
    change 0 < -axisHeight a (act (mirror a) y)
    rw [mirror_axis,neg_neg]
    exact hy)
  rw [same_wall] at t
  change g (mirror a y.val) ≤ g (flipPt a (flipPt a y)).val at t
  rw [flip_twice] at t
  exact w.antisymm t
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
lemma field_fold_sign {p q u v : ℝ} (h : q ≤ p) (n : 0 ≤ q)
    (a : u ≤ 0) (b : u+v ≤ 0) : u*p+v*q ≤ 0 := by
  nlinarith [mul_nonpos_of_nonpos_of_nonneg a (sub_nonneg.mpr h),
    mul_nonpos_of_nonpos_of_nonneg b n]

lemma field_fold_strict {p q u v : ℝ} (h : q ≤ p) (n : 0 < q)
    (a : u ≤ 0) (b : u+v < 0) : u*p+v*q < 0 := by
  nlinarith [mul_nonpos_of_nonpos_of_nonneg a (sub_nonneg.mpr h),
    mul_neg_of_neg_of_pos b n]

end HeightField
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace HeightField
variable {d : ℕ} {a : unitSphere d} {g : ambientSpace d → ℝ} {B : ℝ → ℝ} {ρ c : ℝ}
def fieldJump (a : unitSphere d) (g : ambientSpace d → ℝ) (x : unitSphere d) :=
  g x.val^2 - g (mirror a x.val)^2

lemma field_high_point (ha : height a = 0) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ x : unitSphere d, height x = t ∧ 0 < axisHeight a x := by
  let s := Real.sqrt (1-t^2)
  have w : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  have o : ⟪(pole d).val,a.val⟫ = 0 := (pole_height a).trans ha
  have n : ‖t • (pole d).val + s • a.val‖^2 = 1 := by
    simp [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,o,norm_smul,s,
      Real.sq_sqrt w.le]
  refine ⟨⟨_,mem_sphere_zero_iff_norm.mpr ((sq_eq_one_iff.mp n).resolve_right
    (by intro h; linarith [norm_nonneg (t • (pole d).val + s • a.val)]))⟩,?_,?_⟩
  · rw [← pole_height]
    simp [axisHeight,inner_add_right,real_inner_smul_right,o]
  have r : ⟪a.val,(pole d).val⟫ = 0 := by rw [real_inner_comm]; exact o
  simpa [axisHeight,inner_add_right,real_inner_smul_right,r,s] using Real.sqrt_pos.mpr w

lemma field_vert_sol (e : fieldSol ρ (fieldCoeff B c) g) (ha : height a = 0) :
    fieldSol ρ (fieldCoeff B c) (g ∘ mirror a) := by
  have h : (fieldCoeff B c ∘ flipPt a) = fieldCoeff B c := by
    ext x; simp [fieldCoeff,field_z_vertical ha]
  exact h ▸ e.pull a

lemma field_jump_pos (e : fieldSol ρ (fieldCoeff B c) g) (h : prefersSide g a)
    {x : unitSphere d} (hx : 0 < axisHeight a x) : 0 < fieldJump a g x :=
  sub_pos.mpr (pow_lt_pow_left₀ (h x hx) (e.2.1 (flipPt a x)).le (by norm_num))

lemma field_jump_order (hr : 0 < ρ) (e : fieldSol ρ (fieldCoeff B c) g) (ha : height a = 0)
    (cv : Continuous (fun x : unitSphere d => B (height x)))
    (ord : ∀ t ∈ Icc (0:ℝ) 1, B t ≤ B (-t))
    (side : prefersSide g a) (north : prefersSide g (pole d))
    {x : unitSphere d} (hx : 0 < axisHeight a x) (hz : 0 ≤ height x) :
    fieldJump a g (flipPt (pole d) x) ≤ fieldJump a g x := by
  rcases hz.eq_or_lt with h|h
  · rw [on_wall _ _ ((pole_height x).trans h.symm)]
  have ort : ⟪(pole d).val,a.val⟫ = 0 := (pole_height a).trans ha
  have ex := field_vert_sol e ha
  have p : ∀ y ∈ openWedge a height,
      (fieldCoeff B c ∘ flipPt (pole d)) y ≤ fieldCoeff B c y := by
    intro y hy
    simp only [Function.comp_apply,fieldCoeff,flip_height]
    linarith [ord _ ⟨hy.2.le,(abs_le.mp (abs_height_le_one y)).2⟩]
  suffices q : 0 < g x.val^2 - g (mirror a x.val)^2 - g (mirror (pole d) x.val)^2 +
      g (mirror a (mirror (pole d) x.val))^2 by
    unfold fieldJump flipPt act
    dsimp
    linarith
  refine (field_quarter hr a (field_coeff_cont cv c) p e ex (e.pull _) (ex.pull _) ?_ ?_ (fun y _ => side y) ?_ x ⟨hx,h⟩).2
  · intro y _ f
    simp only [Function.comp_apply,commute_mirror ort,fix_mirror a y f,and_self]
  · intro y _ f
    simp [fix_mirror (pole d) y ((pole_height y).trans f)]
  intro y hy
  refine ⟨side (act (mirror (pole d)) y) ?_,north y (by rw [pole_height]; exact hy.2),?_⟩
  · rw [mirror_transverse (show ⟪a.val,(pole d).val⟫ = 0 by rw [real_inner_comm]; exact ort)]
    exact hy.1
  simp only [Function.comp_apply,commute_mirror ort]
  exact north (flipPt a y) (by rw [pole_height,field_z_vertical ha]; exact hy.2)
end HeightField
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace HeightField
variable {d : ℕ} {a : unitSphere d} {g : ambientSpace d → ℝ} {B D : ℝ → ℝ} {ρ c : ℝ}
def fieldRotation (D : ℝ → ℝ) (a : unitSphere d) (g : ambientSpace d → ℝ) (x : unitSphere d) :=
  max (axisHeight a x) 0*(D (height x)*fieldJump a g x)
lemma field_height_cont (d : ℕ) (u : ContinuousOn D (Icc (-1:ℝ) 1)) :
    Continuous (fun x : unitSphere d => D (height x)) :=
  u.comp_continuous (show Continuous (height (d:=d)) by unfold height; fun_prop)
    (fun x => abs_le.mp (abs_height_le_one x))
lemma field_rotation_cont (a : unitSphere d) (cg : Continuous g) (cd : ContinuousOn D (Icc (-1:ℝ) 1)) :
    Continuous (fieldRotation D a g) := by
  have ch : Continuous (axisHeight a) := by unfold axisHeight; fun_prop
  have j : Continuous (fieldJump a g) := by
    have := (mirror a).continuous
    unfold fieldJump; fun_prop
  exact (ch.max continuous_const).mul ((field_height_cont d cd).mul j)
lemma field_pair_rot (ha : height a = 0) (cg : Continuous g) (cd : ContinuousOn D (Icc (-1:ℝ) 1)) :
    (∫ x, fieldRotation D a g x ∂sigma d) =
      ∫ x, axisHeight a x * (D (height x)*g x.val^2) ∂sigma d := by
  have ch : Continuous (axisHeight a) := by unfold axisHeight; fun_prop
  rw [integral_pair_positive (act_cont (mirror a)) (sigma_invariant _) ch
    (show Continuous (fun x : unitSphere d => D (height x)*g x.val^2) from (field_height_cont d cd).mul ((cg.comp continuous_subtype_val).pow 2)) (mirror_axis a)]
  apply integral_congr_ae
  filter_upwards with x
  have h : height (act (mirror a) x) = height x := field_z_vertical ha x
  rw [h,← mul_sub]
  rfl

lemma field_closed_signs (s : fieldSigns B) (cd : ContinuousOn D (Icc (-1:ℝ) 1))
    (eq : ∀ t ∈ Ioo (-1:ℝ) 1, D t = deriv B t) :
    (∀ t ∈ Icc (0:ℝ) 1, D t ≤ 0 ∧ D t + D (-t) ≤ 0) ∧
    ∃ t ∈ Ioo (0:ℝ) 1, D t + D (-t) < 0 := by
  have e (t) (ht : t ∈ Ioo (0:ℝ) 1) :
      D t = deriv B t ∧ D (-t) = deriv B (-t) :=
    ⟨eq _ ⟨by linarith [ht.1],ht.2⟩,eq _ ⟨by linarith [ht.2],by linarith [ht.1]⟩⟩
  have r (t) (ht : t ∈ Ioo (0:ℝ) 1) : D t ≤ 0 ∧ D t + D (-t) ≤ 0 := by
    rw [(e t ht).1,(e t ht).2]; exact s.1 t ht
  have h := closure_Ioo (zero_ne_one : (0:ℝ) ≠ 1)
  have f : ContinuousOn D (closure (Ioo (0:ℝ) 1)) := by
    rw [h]; exact cd.mono (Icc_subset_Icc (by norm_num) le_rfl)
  have j : ContinuousOn (fun t => D (-t)) (closure (Ioo (0:ℝ) 1)) := by
    rw [h]
    apply cd.comp continuous_neg.continuousOn
    rintro x ⟨l,u⟩; constructor <;> linarith
  constructor
  · intro t ht
    rw [← h] at ht
    exact ⟨le_on_closure (fun x hx => (r x hx).1) f continuousOn_const ht,
      le_on_closure (fun x hx => (r x hx).2) (f.add j) continuousOn_const ht⟩
  obtain ⟨t,ht,u⟩ := s.2
  exact ⟨t,ht,by rw [(e t ht).1,(e t ht).2]; exact u⟩

lemma field_pole_pair (ha : height a = 0) (D : ℝ → ℝ) (g : ambientSpace d → ℝ) (x : unitSphere d) :
    fieldRotation D a g x + fieldRotation D a g (flipPt (pole d) x) =
    max (axisHeight a x) 0*(D (height x)*fieldJump a g x+D (-height x)*fieldJump a g (flipPt (pole d) x)) := by
  have h : axisHeight a (flipPt (pole d) x) = axisHeight a x :=
    mirror_transverse (by rw [real_inner_comm]; exact (pole_height a).trans ha) x
  rw [fieldRotation,fieldRotation,flip_height,h,mul_add]

theorem field_two_orders (hr : 0 < ρ) (e : fieldSol ρ (fieldCoeff B c) g) (ha : height a = 0)
    (cv : Continuous (fun x : unitSphere d => B (height x)))
    (ord : ∀ t ∈ Icc (0:ℝ) 1, B t ≤ B (-t))
    (side : prefersSide g a) (north : prefersSide g (pole d))
    (s : fieldSigns B) (cd : ContinuousOn D (Icc (-1:ℝ) 1))
    (eq : ∀ t ∈ Ioo (-1:ℝ) 1, D t = deriv B t) :
    (∫ x, axisHeight a x * (D (height x)*g x.val^2) ∂sigma d) < 0 := by
  obtain ⟨le,t,ht,st⟩ := field_closed_signs s cd eq
  let R := fieldRotation D a g
  let partitionFunction := flipPt (pole d)
  have f (x) (hx : 0 < axisHeight a x) : 0 < fieldJump a g (partitionFunction x) := by
    apply field_jump_pos e side
    exact (show axisHeight a (partitionFunction x) = axisHeight a x from
      mirror_transverse (by rw [real_inner_comm]; exact (pole_height a).trans ha) x).symm ▸ hx
  have nn (x : unitSphere d) (h : 0 ≤ height x) : R x + R (partitionFunction x) ≤ 0 := by
    rw [show R x + R (partitionFunction x) = _ from field_pole_pair ha D g x]
    rcases le_or_gt (axisHeight a x) 0 with l|l
    · simp [max_eq_right l]
    obtain ⟨u,v⟩ := le _ ⟨h,(abs_le.mp (abs_height_le_one x)).2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
      (field_fold_sign (field_jump_order hr e ha cv ord side north l h) (f x l).le u v)
  have all (x) : 0 ≤ -(R x + R (partitionFunction x)) := by
    apply neg_nonneg.mpr
    rcases le_total 0 (height x) with l|l
    · exact nn x l
    have r := nn (partitionFunction x) (by rw [show height (partitionFunction x) = _ from flip_height x]; exact neg_nonneg.mpr l)
    rw [show partitionFunction (partitionFunction x) = x from flip_twice _ _,add_comm] at r
    exact r
  obtain ⟨x,hx,l⟩ := field_high_point ha ht
  subst t
  have pos : 0 < -(R x+R (partitionFunction x)) := by
    rw [show R x + R (partitionFunction x) = _ from field_pole_pair ha D g x]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (lt_max_of_lt_left l)
      (field_fold_strict (field_jump_order hr e ha cv ord side north l ht.1.le) (f x l)
        (le _ (Ioo_subset_Icc_self ht)).1 st))
  have u : Continuous R := field_rotation_cont a e.1.continuous cd
  have v : Continuous (fun x => R (partitionFunction x)) := u.comp (act_cont _)
  have w := (u.add v).neg
  have j := integral_pos_of_integrable_nonneg_nonzero w (cont_int w) all pos.ne'
  rw [integral_neg,integral_add (cont_int u) (cont_int v),
    show (∫ x, R (partitionFunction x) ∂sigma d) = _ from int_act (mirror (pole d)) R] at j
  rw [← field_pair_rot ha e.1.continuous cd]
  change (∫ x, R x ∂sigma d) < 0
  linarith
end HeightField
end

section
open MeasureTheory Submodule Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace HeightField
variable {d : ℕ} {a : unitSphere d} {g : ambientSpace d → ℝ} {B : ℝ → ℝ} {ρ : ℝ} {v : SobolevPair d}
abbrev fieldBand := Icc (-1:ℝ) 1
def fieldSlope (B : ℝ → ℝ) := derivWithin B fieldBand
lemma field_slope_cont (c : ContDiffOn ℝ ∞ B fieldBand) : ContinuousOn (fieldSlope B) fieldBand :=
  c.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)

lemma field_min_axis (m : fieldLeast ρ B v) (b : unitSphere d) :
    fieldIntegral B v.1 ≤ ∫ x, B (axisHeight b x)*v.1 x^2 ∂sigma d := by
  let R := (ℝ ∙ ((pole d).val-b.val))ᗮ.reflection
  have t : act R (pole d) = b := Subtype.ext (reflection_sub (by simp))
  have u := m.2 (rotated R v)
    ⟨m.1.1.pull R,(int_act R (fun x => v.1 x^2)).trans m.1.2⟩
  have h : fieldIntegral B (rotated R v).1 = ∫ x, B (axisHeight b x)*v.1 x^2 ∂sigma d := by
    rw [← t,← int_act R (fun x => B (axisHeight (act R (pole d)) x)*v.1 x^2)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← pole_height]
    simp only [axisHeight,act,R.inner_map_map,rotated,Function.comp_apply]
  have j := int_act R (fun x => v.1 x^2 * Real.log (v.1 x^2))
  unfold fieldFunctional at u
  rw [h] at u
  simp only [fieldLogMass,rotated,Function.comp_apply,energy_pull,j] at u
  linarith

def fieldRay (a : unitSphere d) (t : ℝ) (x : unitSphere d) := Real.cos t*height x+Real.sin t*axisHeight a x
def fieldSpeed (a : unitSphere d) (t : ℝ) (x : unitSphere d) := -Real.sin t*height x+Real.cos t*axisHeight a x
lemma field_ray_axis (ha : height a = 0) (t : ℝ) : ∃ b : unitSphere d, fieldRay a t = axisHeight b := by
  let u := Real.cos t • (pole d).val+Real.sin t • a.val
  have o : ⟪(pole d).val,a.val⟫ = 0 := (pole_height a).trans ha
  have w : ‖u‖^2 = 1 := by
    simp [u,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,o,norm_smul]
  refine ⟨⟨u,mem_sphere_zero_iff_norm.mpr ((sq_eq_one_iff.mp w).resolve_right
    (by linarith [norm_nonneg u]))⟩,?_⟩
  funext x
  rw [fieldRay,← pole_height]
  simp [u,axisHeight,inner_add_left,real_inner_smul_left]
lemma field_ray_mem (ha : height a = 0) (t : ℝ) (x : unitSphere d) : fieldRay a t x ∈ fieldBand := by
  obtain ⟨b,e⟩ := field_ray_axis ha t
  rw [e]
  exact abs_le.mp (by simpa [axisHeight] using abs_real_inner_le_norm b.val x.val)
lemma field_speed_bound (a : unitSphere d) (t : ℝ) (x : unitSphere d) : |fieldSpeed a t x| ≤ 2 := by
  have u : |axisHeight a x| ≤ 1 := by simpa [axisHeight] using abs_real_inner_le_norm a.val x.val
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_mul]
  have m := mul_le_mul (Real.abs_sin_le_one t) (abs_height_le_one x) (abs_nonneg _) zero_le_one
  have n := mul_le_mul (Real.abs_cos_le_one t) u (abs_nonneg _) zero_le_one
  linarith
lemma field_rot_zero (ha : height a = 0) (c : ContDiffOn ℝ ∞ B fieldBand) (cg : Continuous g)
    {G : unitSphere d → ambientSpace d} (m : fieldLeast ρ B (restrictToSphere g,G)) :
    (∫ x, axisHeight a x*(fieldSlope B (height x)*g x.val^2) ∂sigma d) = 0 := by
  let F := fun t (x : unitSphere d) => B (fieldRay a t x)*g x.val^2
  let D := fun t (x : unitSphere d) => (fieldSlope B (fieldRay a t x)*fieldSpeed a t x)*g x.val^2
  have r (t) : Continuous (fieldRay a t) := by unfold fieldRay height axisHeight; fun_prop
  have cf (t) : Continuous (F t) := (c.continuousOn.comp_continuous (r t) (field_ray_mem ha t)).mul
    ((cg.comp continuous_subtype_val).pow 2)
  have cd (t) : Continuous (D t) := (((field_slope_cont c).comp_continuous (r t) (field_ray_mem ha t)).mul
    (show Continuous (fieldSpeed a t) by unfold fieldSpeed height axisHeight; fun_prop)).mul
    ((cg.comp continuous_subtype_val).pow 2)
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn (field_slope_cont c)
  have p := (norm_nonneg _).trans (b _ (field_ray_mem ha 0 a))
  have bound : ∀ᵐ x ∂sigma d, ∀ t ∈ (univ : Set ℝ), ‖D t x‖ ≤ K*2*g x.val^2 := by
    filter_upwards with x t _
    unfold D
    rw [norm_mul,norm_mul,Real.norm_eq_abs (fieldSpeed _ _ _),Real.norm_eq_abs (_^2),
      abs_of_nonneg (sq_nonneg (g x.val))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (b _ (field_ray_mem ha t x))
      (field_speed_bound a t x) (abs_nonneg _) p) (sq_nonneg _)
  have der (x : unitSphere d) (t : ℝ) : HasDerivAt (fun s => F s x) (D t x) t := by
    have q : HasDerivAt (fun s => fieldRay a s x) (fieldSpeed a t x) t :=
      ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)
    exact (((c.differentiableOn (by simp) _ (field_ray_mem ha t x)).hasDerivWithinAt
      ).comp_hasDerivAt t q (Eventually.of_forall fun s => field_ray_mem ha s x)).mul_const _
  have f := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=D) (x₀:=0) univ_mem (Eventually.of_forall fun t => (cf t).aestronglyMeasurable)
    (cont_int (cf 0)) (cd 0).aestronglyMeasurable bound
    (cont_int (by fun_prop)) (ae_of_all _ fun x t _ => der x t)).2
  have l : IsLocalMin (fun t => ∫ x, F t x ∂sigma d) 0 := by
    filter_upwards with t
    obtain ⟨u,h⟩ := field_ray_axis ha t
    change (∫ x, F 0 x ∂sigma d) ≤ ∫ x, F t x ∂sigma d
    unfold F
    rw [h]
    simpa [fieldIntegral,fieldRay,restrictToSphere] using field_min_axis m u
  refine Eq.trans (integral_congr_ae ?_) (l.hasDerivAt_eq_zero f)
  filter_upwards with x
  simp [D,fieldRay,fieldSpeed]
  ring
end HeightField
end

section
open MeasureTheory Set Filter
open scoped ContDiff
namespace HeightField
variable {d : ℕ} {ρ : ℝ} {B : ℝ → ℝ} {v : SobolevPair d} {g : ambientSpace d → ℝ}

theorem field_signed (hd : 0 < d) (m : fieldLeast ρ B v)
    (b : fieldSol ρ (fieldCoeff B (fieldFunctional ρ B v)) g)
    (ae : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val) : fixedSign v := by
  have p := b.2.1
  have c : Continuous (restrictToSphere g) := b.1.continuous.comp continuous_subtype_val
  obtain ⟨x,_,u⟩ := isCompact_univ.exists_isMinOn (show (univ : Set (unitSphere d)).Nonempty from
    ⟨pole d,trivial⟩) c.continuousOn
  let δ := g x.val/2
  have l : 0 < δ := half_pos (p x)
  have hc : isWeakGradient (fun _ : unitSphere d => δ) (fun _ => 0) := by
    have e : tangentGradient (fun _ : ambientSpace d => δ) = fun _ => 0 := by
      funext y
      simp [tangentGradient,gradient]
    rw [← e]
    exact smooth_weak_gradient d _ contDiff_const
  have a := (weak_gradient_modulus hd _ _ (hc.linear m.1.1 1)).half
    (weak_gradient_modulus hd _ _ (hc.linear m.1.1 (-1))) (-1)
  have w : isWeakGradient (fun y => polarity (v.1 y)*δ) (fun _ => 0) := by
    have h : ∀ᵐ y ∂sigma d, |δ| < |v.1 y| := by
      filter_upwards [ae] with y hy
      rw [hy,abs_of_pos l]
      exact lt_of_lt_of_le (half_lt_self (p x)) (u (mem_univ y))
    apply a.transfer
    · filter_upwards [h] with y hy using (gate_value (Or.inl hy)).1
    filter_upwards [h] with y hy
    rw [(gate_value (Or.inl hy)).2.1,(gate_value (Or.inl hy)).2.2]
    module
  refine ⟨(∫ y, polarity (v.1 y)*δ ∂sigma d)/δ,?_⟩
  filter_upwards [zero_gradient hd w] with y hy
  rw [← hy,mul_div_cancel_right₀ _ l.ne']
  rcases lt_trichotomy (v.1 y) 0 with j|j|j
  · simp [polarity,j,j.not_gt,abs_of_neg j]
  · simp [j]
  simp [polarity,j,abs_of_pos j]

lemma field_lat_signed (sg : fixedSign v) (ae : ∀ᵐ x ∂sigma d, |v.1 x| = g x.val)
    (l : latitude g 1) : fieldAxial v.1 := by
  classical
  obtain ⟨s,se⟩ := sg
  obtain ⟨a,ax,t⟩ := l
  let f := fun u : ℝ => if h : ∃ x : unitSphere d, height x = u then s*g h.choose.val else 0
  refine ⟨f,?_⟩
  filter_upwards [se,ae] with x hx ex
  have h : ∃ y : unitSphere d, height y = height x := ⟨x,rfl⟩
  have r : axisHeight a x = axisHeight a h.choose := by
    simpa using (ax x).trans ((congrArg (fun u => (1:ℝ)*u) h.choose_spec.symm).trans
      (ax h.choose).symm)
  rw [hx,ex,t _ _ r]
  unfold f; rw [dif_pos h]

theorem field_sign_axial (hd : 0 < d) (hr : 0 < ρ) (c : ContDiffOn ℝ ∞ B fieldBand)
    (s : fieldSigns B) (reg : fieldRegular d ρ B) (m : fieldLeast ρ B v) : fieldAxial v.1 := by
  obtain ⟨g,b,e⟩ := reg v m
  have cv := field_height_cont d c.continuousOn
  have der (t) (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt B (fieldSlope B t) t :=
    (c.differentiableOn (by simp) _ (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨o,w⟩ := field_north s c.continuousOn (fun t ht => (der t ht).differentiableAt)
  apply field_lat_signed (field_signed hd m b e) e
  by_contra n
  obtain ⟨a,ha,side⟩ := field_transverse hd hr reg m e b cv n
  have north := field_north_pref hd hr reg m e b cv o w
  have p := field_two_orders hr b ha cv o side north s (field_slope_cont c)
    (fun t ht => (der t ht).deriv.symm)
  obtain ⟨G,mg,_⟩ := field_abs_least hd m e
  exact p.ne (field_rot_zero ha c b.1.continuous mg)
end HeightField
end

end TiltedSphere
