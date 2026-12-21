import TiltedSphere.Main.Tilt
import TiltedSphere.Main.SharpTilt
import TiltedSphere.Main.TheoremOne

/-! Apply the field estimate at zero tilt. Integrate along a ray to bound the partition function. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

lemma sub_gaussian (hd : 0 < d) (a : ambientSpace d) :
    logMass a 0 ≤ ‖a‖^2/(2*((d:ℝ)+1)) := by
  let F := fun t : ℝ => logMass (0+t • a) 0 - t^2*(‖a‖^2/(2*((d:ℝ)+1)))
  have e (t : ℝ) : HasDerivAt F (⟪a,mean (0+t • a) 0⟫-t*‖a‖^2/((d:ℝ)+1)) t := by
    unfold F
    convert (log_mean 0 a (g:=0) continuous_const t).sub
      (((hasDerivAt_id' t).pow 2).mul_const (‖a‖^2/(2*((d:ℝ)+1)))) using 1
    norm_num
    field_simp
  obtain ⟨t,ht,m⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one
    (fun x _ => (e x).continuousAt.continuousWithinAt) (fun x _ => e x)
  let g := fun x : unitSphere d => ⟪t • a,x.val⟫
  have l (x y : unitSphere d) : |g x-g y| ≤ ‖t • a‖*dist x y := by
    unfold g
    rw [← inner_sub_right,Subtype.dist_eq,dist_eq_norm]
    exact abs_real_inner_le_norm _ _
  have w := (tilt hd g _ (norm_nonneg _) l 0 0).1
  have j := (le_abs_self _).trans ((abs_real_inner_le_norm a _).trans
    (mul_le_mul_of_nonneg_left w (norm_nonneg a)))
  have v : mean 0 g = mean (t • a) 0 := by simp [mean,g]
  rw [inner_sub_right,mean_zero hd,v,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1] at j
  have height : logMass (0:ambientSpace d) 0 = 0 := by simp [logMass]
  simp only [F,one_smul,zero_smul,zero_add,height,one_pow,zero_pow (by decide : 2 ≠ 0),
    zero_mul,sub_zero,div_one] at m
  rw [mul_div_assoc',show ‖a‖*(t*‖a‖) = t*‖a‖^2 by ring] at j
  linarith

lemma log_z_bound (hd : 0 < d) (t : ℝ) :
    Real.log (partitionFunction d t) ≤ t^2/(2*((d:ℝ)+1)) := by
  simpa [logMass,partitionFunction,height,pole,real_inner_smul_left,EuclideanSpace.inner_single_left,
    norm_smul,sq_abs] using sub_gaussian hd (t • (pole d).val)
end Spin
end

end TiltedSphere
