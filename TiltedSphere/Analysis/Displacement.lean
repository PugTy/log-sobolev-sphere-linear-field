import TiltedSphere.Analysis.Radial
import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Estimate radial displacement of the mean. Control the field term by the response of the unperturbed law. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin

open scoped ContDiff
variable {d : ℕ}
def massR (F : ambientSpace d → ℝ) := momentR F (fun _ => (1:ℝ))
def posR (F : ambientSpace d → ℝ) := momentR F (fun x => x.val)
def avgR (F : ambientSpace d → ℝ) (r : ℝ) := (massR F r)⁻¹ • posR F r
def velR (F : ambientSpace d → ℝ) (r : ℝ) :=
  (massR F r)⁻¹ • velocity F (fun x => x.val) r +
  (-velocity F (fun _ => (1:ℝ)) r / (massR F r)^2) • posR F r
lemma avg_d {F : ambientSpace d → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) :
    HasDerivAt (avgR F) (velR F r) r := by
  have c : Continuous (wt F r) := by have := h.continuous; unfold wt; fun_prop
  have p : 0 < massR F r := by
    simp only [massR,momentR,smul_eq_mul,mul_one]
    exact integral_pos_of_integrable_nonneg_nonzero c (cont_int c)
      (fun x => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
  exact ((moment_d h (continuous_const (y:=(1:ℝ))) r).fun_inv p.ne').smul
    (moment_d h continuous_subtype_val r)
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

lemma mass_pos {F : ambientSpace d → ℝ} (h : Continuous F) (r : ℝ) : 0 < massR F r := by
  have c : Continuous (wt F r) := by unfold wt; fun_prop
  simp only [massR,momentR,smul_eq_mul,mul_one]
  exact integral_pos_of_integrable_nonneg_nonzero c (cont_int c)
    (fun x => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'

lemma inner_r (w : unitSphere d → ℝ) (c : Continuous w) (b : ambientSpace d) :
    ⟪b,∫ x, w x • x.val ∂sigma d⟫ = ∫ x, w x*⟪b,x.val⟫ ∂sigma d := by
  have i : Integrable (fun x : unitSphere d => w x • x.val) (sigma d) :=
    (c.smul continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_inner (𝕜:=ℝ) i]
  simp only [real_inner_smul_right]

lemma flux_r {F : ambientSpace d → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) (b : ambientSpace d) :
    r*(∫ x, wt F r x * fderiv ℝ F (r • x.val) b ∂sigma d) =
      r*⟪b,velocity F (fun x => x.val) r⟫ + d*⟪b,posR F r⟫ := by
  have hc := h.continuous
  have hd := h.continuous_fderiv (by simp)
  have c : Continuous (wt F r) := by unfold wt; fun_prop
  have j : Continuous (dr F r) := by unfold dr; fun_prop
  have e := radial_ibp h r b
  simp_rw [real_inner_comm b _,show ∀ x : unitSphere d, wt F r x * (d*⟪b,x.val⟫) =
    d*(wt F r x*⟪b,x.val⟫) from fun x => by ring] at e
  have l : Continuous (fun x : unitSphere d => wt F r x * fderiv ℝ F (r • x.val) b) := by fun_prop
  have m : Continuous (fun x : unitSphere d => dr F r x * ⟪b,x.val⟫) := by fun_prop
  rw [integral_const_mul,integral_sub (cont_int l) (cont_int m),integral_const_mul] at e
  unfold posR momentR velocity
  rw [inner_r _ j,inner_r _ c]
  linarith

def expectR (F : ambientSpace d → ℝ) (r : ℝ) (u : unitSphere d → ℝ) :=
  (∫ x, wt F r x * u x ∂sigma d) / massR F r
def projR (b : ambientSpace d) (δ : ℝ) (x : unitSphere d) := b-δ • x.val
lemma force_r {F : ambientSpace d → ℝ} (h : ContDiff ℝ ∞ F) (r : ℝ) (b : ambientSpace d) :
    r*⟪b,velR F r⟫ + d*⟪b,avgR F r⟫ =
      r*expectR F r (fun x => fderiv ℝ F (r • x.val) (projR b ⟪b,avgR F r⟫ x)) := by
  let δ := ⟪b,avgR F r⟫
  have hc := h.continuous
  have hd := h.continuous_fderiv (by simp)
  have c : Continuous (wt F r) := by unfold wt; fun_prop
  have j : Continuous (dr F r) := by unfold dr; fun_prop
  have l : Continuous (fun x : unitSphere d => wt F r x * fderiv ℝ F (r • x.val) b) := by fun_prop
  have a : ∀ x : unitSphere d, wt F r x * fderiv ℝ F (r • x.val) (projR b δ x) =
      wt F r x * fderiv ℝ F (r • x.val) b - δ * dr F r x := by
    intro x
    simp [projR,dr]
    ring
  have p := mass_pos hc r
  have w := flux_r h r b
  unfold expectR
  change _ = r*((∫ x, wt F r x * fderiv ℝ F (r • x.val) (projR b δ x) ∂sigma d) / massR F r)
  simp_rw [a]
  rw [integral_sub (cont_int l) ((cont_int j).const_mul δ),integral_const_mul]
  unfold δ velR avgR
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right]
  simp only [velocity,smul_eq_mul,mul_one] at w ⊢
  field_simp
  linarith only [congrArg (fun u => massR F r*u) w]

lemma expect_affine {F : ambientSpace d → ℝ} (h : Continuous F) (r A B : ℝ) (a : ambientSpace d) :
    expectR F r (fun x => A + B*⟪a,x.val⟫) = A + B*⟪a,avgR F r⟫ := by
  have c : Continuous (wt F r) := by unfold wt; fun_prop
  have j : Continuous (fun x : unitSphere d => wt F r x*⟪a,x.val⟫) := by fun_prop
  have p := mass_pos h r
  have e : (∫ x, wt F r x ∂sigma d) = massR F r := by
    simp [massR,momentR]
  unfold expectR avgR posR momentR
  simp_rw [show ∀ x : unitSphere d, wt F r x*(A+B*⟪a,x.val⟫) =
    A*wt F r x+B*(wt F r x*⟪a,x.val⟫) from fun x => by ring]
  rw [integral_add ((cont_int c).const_mul _) ((cont_int j).const_mul _),
    integral_const_mul,integral_const_mul,real_inner_smul_right,inner_r _ c,e]
  field_simp

lemma expect_mono {F : ambientSpace d → ℝ} (h : Continuous F) (r : ℝ)
    {u v : unitSphere d → ℝ} (c : Continuous u) (l : Continuous v) (m : ∀ x, u x ≤ v x) :
    expectR F r u ≤ expectR F r v := by
  have j : Continuous (wt F r) := by unfold wt; fun_prop
  exact div_le_div_of_nonneg_right (integral_mono (cont_int (j.mul c)) (cont_int (j.mul l))
    (fun x => mul_le_mul_of_nonneg_left (m x) (Real.exp_pos _).le)) (mass_pos h r).le

lemma expect_lin {F : ambientSpace d → ℝ} (h : Continuous F) (r A B : ℝ)
    {u v : unitSphere d → ℝ} (c : Continuous u) (l : Continuous v) :
    expectR F r (fun x => A*u x+B*v x) = A*expectR F r u+B*expectR F r v := by
  have j : Continuous (wt F r) := by unfold wt; fun_prop
  unfold expectR
  simp_rw [show ∀ x : unitSphere d, wt F r x*(A*u x+B*v x) =
    A*(wt F r x*u x)+B*(wt F r x*v x) from fun x => by ring]
  erw [integral_add ((cont_int (j.mul c)).const_mul A) ((cont_int (j.mul l)).const_mul B),
    integral_const_mul,integral_const_mul]
  ring

lemma expect_sq {F : ambientSpace d → ℝ} (h : Continuous F) (r : ℝ)
    {u : unitSphere d → ℝ} (c : Continuous u) :
    (expectR F r u)^2 ≤ expectR F r (fun x => u x ^ 2) := by
  let m := expectR F r u
  have a : expectR F r (fun _ => m^2) = m^2 := by
    simpa using expect_affine h r (m^2) 0 (0:ambientSpace d)
  have e := expect_mono h r
    (show Continuous (fun x => (2*m)*u x + (-1)*(u x)^2) by fun_prop)
    (continuous_const (y:=m^2)) (fun x => by nlinarith [sq_nonneg (u x-m)])
  rw [expect_lin h r _ _ c (c.pow 2),a] at e
  unfold m at e
  linarith

def kick (F G : ambientSpace d → ℝ) (r : ℝ) (b : ambientSpace d) := expectR F r
  (fun x => fderiv ℝ G (r • x.val) (projR b ⟪b,avgR F r⟫ x))
lemma kick_bound {F G : ambientSpace d → ℝ} (f : Continuous F) (g : ContDiff ℝ ∞ G)
    {L : ℝ} (l : ∀ x, ‖fderiv ℝ G x‖ ≤ L) (r : ℝ) (b : ambientSpace d) :
    (kick F G r b)^2 ≤ L^2*(‖b‖^2-⟪b,avgR F r⟫^2) := by
  let δ := ⟪b,avgR F r⟫
  let u := fun x : unitSphere d => fderiv ℝ G (r • x.val) (projR b δ x)
  have c : Continuous u := by
    have := g.continuous_fderiv (by simp)
    unfold u projR
    fun_prop
  refine (expect_sq f r c).trans ?_
  let A := L^2*(‖b‖^2+δ^2)
  let B := -2*L^2*δ
  have v : Continuous (fun x : unitSphere d => A+B*⟪b,x.val⟫) := by fun_prop
  suffices w : expectR F r (fun x => u x ^ 2) ≤ expectR F r (fun x => A+B*⟪b,x.val⟫) by
    rw [expect_affine f] at w
    unfold A B δ at w
    linarith
  apply expect_mono f r (c.pow 2) v
  intro x
  have j : ‖u x‖ ≤ L*‖projR b δ x‖ :=
    ((fderiv ℝ G (r • x.val)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (l _) (norm_nonneg _))
  have w := pow_le_pow_left₀ (norm_nonneg _) j 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,projR,norm_sub_sq_real,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,norm_val_eq_one,mul_one,sq_abs] at w
  unfold A B
  linarith

def fieldR (a : ambientSpace d) := fun x => ⟪a,x⟫
lemma field_force (a b : ambientSpace d) (r : ℝ) :
    r*⟪b,velR (fieldR a) r⟫ + d*⟪b,avgR (fieldR a) r⟫ =
    r*(⟪a,b⟫-⟪b,avgR (fieldR a) r⟫*⟪a,avgR (fieldR a) r⟫) := by
  have h : ContDiff ℝ ∞ (fieldR a) := (innerSL ℝ a).contDiff
  rw [force_r h]
  let δ := ⟪b,avgR (fieldR a) r⟫
  have e (x : unitSphere d) : fderiv ℝ (fieldR a) (r • x.val) (projR b δ x) =
      ⟪a,b⟫ + (-δ)*⟪a,x.val⟫ := by
    have l : fieldR a = ⇑(innerSL ℝ a) := rfl
    rw [l,ContinuousLinearMap.fderiv]
    change ⟪a,b-δ • x.val⟫ = _
    rw [inner_sub_right,real_inner_smul_right,neg_mul,sub_eq_add_neg]
  change r*expectR (fieldR a) r (fun x => fderiv ℝ (fieldR a) (r • x.val)
    (projR b δ x)) = _
  simp_rw [e]
  rw [expect_affine h.continuous]
  unfold δ
  ring
end Spin
end

section
open MeasureTheory Set

namespace Spin

open scoped RealInnerProductSpace
lemma mean_norm {d : ℕ} (a : ambientSpace d) {g : unitSphere d → ℝ} (c : Continuous g) :
    ‖mean a g‖ ≤ 1 := by
  let w := fun s : unitSphere d => Real.exp (⟪a,s.val⟫ + g s)
  have f : Continuous w := by unfold w; fun_prop
  have p := integral_pos_of_integrable_nonneg_nonzero f (cont_int f)
    (fun s => (Real.exp_pos _).le) (x:=pole d) (Real.exp_pos _).ne'
  change ‖(∫ x, w x ∂sigma d)⁻¹ • (∫ x, w x • x.val ∂sigma d)‖ ≤ 1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p,mul_one]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with x
  rw [norm_smul,norm_val_eq_one,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

lemma avg_norm {F : ambientSpace d → ℝ} (h : Continuous F) (r : ℝ) : ‖avgR F r‖ ≤ 1 := by
  have u := mean_norm (0:ambientSpace d) (g:=fun x => F (r • x.val)) (by fun_prop)
  simpa [mean,avgR,posR,massR,momentR,wt] using u

lemma damping (hd : 0 < d) (a : ambientSpace d) {r : ℝ} (p : 0 ≤ r) :
    let n := (d:ℝ)+1
    let K := 1+r*⟪a,avgR (fieldR a) r⟫/n
    1 ≤ K ∧ (r*‖a‖/n)^2 ≤ K*(K-1) := by
  let m := avgR (fieldR a)
  let y := fun t : ℝ => t*⟪a,m t⟫
  let v := fun t : ℝ => ⟪a,m t⟫+t*⟪a,velR (fieldR a) t⟫
  have f : ContDiff ℝ ∞ (fieldR a) := (innerSL ℝ a).contDiff
  have e (t) : HasDerivAt y (v t) t := by
    have H := (hasDerivAt_id' t).mul ((hasDerivAt_const t a).inner ℝ (avg_d f t))
    simpa [y,v,m] using H
  have b (t : ℝ) (_ : 0 < t) : y t ^ 2 ≤ t^2*‖a‖^2 := by
    unfold y
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have l := (abs_real_inner_le_norm a (m t)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (avg_norm f.continuous t))
    nlinarith [sq_abs ⟪a,m t⟫,abs_nonneg ⟪a,m t⟫]
  have o (t : ℝ) (_ : 0 < t) :
      t*v t = t^2*‖a‖^2-((d:ℝ)+1-2)*y t-y t^2 := by
    have h := field_force a a t
    rw [real_inner_self_eq_norm_sq] at h
    unfold v y m
    linarith only [congrArg (fun height => t*height) h]
  have hn : (2:ℝ) ≤ d+1 := by
    have hh : (1:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨u,w⟩ := response hn (by simp [y]) e b o p
  have n : 0 < (d:ℝ)+1 := by positivity
  unfold y m at u w
  dsimp only
  constructor
  · exact le_add_of_nonneg_right (div_nonneg u n.le)
  field_simp
  linarith

lemma tilted_ode (a b : ambientSpace d) {G : ambientSpace d → ℝ} (g : ContDiff ℝ ∞ G) (r : ℝ) :
    let F := fieldR a + G
    r*⟪b,velR F r⟫ + d*⟪b,avgR F r⟫ =
    r*(⟪a,b⟫-⟪b,avgR F r⟫*⟪a,avgR F r⟫ + kick F G r b) := by
  let F := fieldR a + G
  let δ := ⟪b,avgR F r⟫
  let u := fun x : unitSphere d => ⟪a,b⟫ + (-δ)*⟪a,x.val⟫
  let v := fun x : unitSphere d => fderiv ℝ G (r • x.val) (projR b δ x)
  have f : ContDiff ℝ ∞ (fieldR a) := (innerSL ℝ a).contDiff
  have h : ContDiff ℝ ∞ F := f.add g
  have c : Continuous u := by unfold u; fun_prop
  have j : Continuous v := by
    have := g.continuous_fderiv (by simp)
    unfold v projR
    fun_prop
  have e (x : unitSphere d) : fderiv ℝ F (r • x.val) (projR b δ x) = 1*u x+1*v x := by
    unfold F
    rw [fderiv_add (f.differentiable (by simp) _) (g.differentiable (by simp) _),
      ContinuousLinearMap.add_apply,one_mul,one_mul]
    congr 1
    change fderiv ℝ ⇑(innerSL ℝ a) _ _ = _
    rw [ContinuousLinearMap.fderiv]
    change ⟪a,b-δ • x.val⟫ = _
    unfold u
    rw [inner_sub_right,real_inner_smul_right,neg_mul,sub_eq_add_neg]
  dsimp only
  rw [force_r h]
  change r*expectR F r (fun x => fderiv ℝ F (r • x.val) (projR b δ x)) = _
  simp_rw [e]
  rw [expect_lin h.continuous _ _ _ c j,one_mul,one_mul]
  unfold u
  rw [expect_affine h.continuous,neg_mul,← sub_eq_add_neg]
  rfl
end Spin
end

end TiltedSphere
