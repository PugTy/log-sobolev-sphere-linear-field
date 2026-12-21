import TiltedSphere.Analysis.Displacement
import TiltedSphere.Main.TheoremOne

/-! Test the uniform law with a small linear tilt. Show that every smaller coefficient fails. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

lemma mean_lower (hd : 0 < d) (a : unitSphere d) {r : ℝ} (p : 0 < r) :
    r/((d:ℝ)+1+r) ≤ ⟪a.val,avgR (fieldR a.val) r⟫ := by
  let m := avgR (fieldR a.val) r
  let u := ⟪a.val,m⟫
  have h := damping hd a.val p.le
  dsimp only at h
  rw [norm_val_eq_one,mul_one] at h
  have n : 0 < (d:ℝ)+1 := by positivity
  have b : u ≤ 1 := by
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [norm_val_eq_one,one_mul]
    exact avg_norm (innerSL ℝ a.val).continuous r
  have j : 0 ≤ u := by
    apply nonneg_of_mul_nonneg_right _ p
    have y : 0 ≤ r*u/((d:ℝ)+1) := by unfold u m; linarith [h.1]
    simpa using (le_div_iff₀ n).mp y
  have w := h.2
  field_simp at w
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ p
  have height := mul_nonneg (sq_nonneg r) (mul_nonneg j (sub_nonneg.mpr b))
  unfold u m at height
  linarith

lemma mean_zero (hd : 0 < d) (b : ambientSpace d) : ⟪b,mean 0 (0 : unitSphere d → ℝ)⟫ = 0 := by
  have t := field_force (0 : ambientSpace d) b 0
  have p : (d:ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simpa [p,mean,avgR,fieldR,massR,posR,momentR,wt] using t
end Spin
end

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open Filter Topology
theorem sharp_tilt (hd : 0 < d) (c : ℝ) (hc : c < 1/((d:ℝ)+1)) :
    ∃ (g : unitSphere d → ℝ) (L : ℝ), 0 < L ∧ (∀ s t, |g s - g t| ≤ L * dist s t) ∧
      c*L < ‖mean 0 g - mean 0 (0 : unitSphere d → ℝ)‖ := by
  let a := pole d
  have t : Tendsto (fun r : ℝ => 1/((d:ℝ)+1+r)) (𝓝[>] 0) (𝓝 (1/((d:ℝ)+1))) := by
    have j : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero,Pi.div_apply] using (tendsto_const_nhds (x:=(1:ℝ))).div
      (j.const_add ((d:ℝ)+1)) (by positivity)
  obtain ⟨r,h,p⟩ := ((t.eventually (lt_mem_nhds hc)).and
    (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))).exists
  change 0 < r at p
  change c < 1/((d:ℝ)+1+r) at h
  let g := fun x : unitSphere d => ⟪a.val,r • x.val⟫
  refine ⟨g,r,p,?_,?_⟩
  · intro s u
    unfold g
    rw [← inner_sub_right,← smul_sub]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_val_eq_one,one_mul,norm_smul,Real.norm_eq_abs,abs_of_pos p]
    exact le_of_eq (by rw [Subtype.dist_eq,dist_eq_norm])
  have e : mean 0 g = avgR (fieldR a.val) r := by
    simp [mean,g,avgR,posR,massR,momentR,wt,fieldR]
  have height := mul_lt_mul_of_pos_right h p
  rw [div_mul_eq_mul_div,one_mul] at height
  rw [e]
  refine (height.trans_le (mean_lower hd a p)).trans_le ?_
  have j := abs_real_inner_le_norm a.val (avgR (fieldR a.val) r - mean 0 0)
  rw [inner_sub_right,mean_zero hd,sub_zero,norm_val_eq_one,one_mul] at j
  exact (le_abs_self _).trans j
end Spin
end

end TiltedSphere
