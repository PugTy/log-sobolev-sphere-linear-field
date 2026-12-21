import TiltedSphere.Main.Field
import TiltedSphere.Main.Gauge

/-! The conditional fields stay in balls about the outer fields. -/
noncomputable section
namespace TiltedSphere.Spin
open MeasureTheory Set
variable {d N : ℕ} {U : configuration d N → ℝ}
variable {h : Fin N → configuration d N → ambientSpace d}
variable {B : couplingMatrix N} {b c H : ℝ}

lemma field_control (hd : 0 < d) (u : Fin N → ambientSpace d)
    (high : ∀ i, H ≤ ‖u i‖) (near : ∀ i x, ‖h i x-u i‖ ≤ b) :
    log_control h (max ((d:ℝ)+1) ((H-b)/2)) := by
  intro i x y g L p l
  rcases le_total ((H-b)/2) ((d:ℝ)+1) with t|t
  · rw [max_eq_left t]
    exact (tilt hd g L p l _ _).2
  rw [max_eq_right t]
  have c : LipschitzWith ⟨L,p⟩ g :=
    LipschitzWith.of_dist_le_mul fun s r => by simpa [Real.dist_eq] using l s r
  apply log_segment _ _ c.continuous
  intro r hr
  let a := h i y + r • (h i x-h i y)
  have mem (z) : h i z ∈ Metric.closedBall (u i) b := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact near i z
  have w : a ∈ Metric.closedBall (u i) b := by
    rw [show a = (1-r) • h i y + r • h i x by unfold a; module]
    exact convex_closedBall (u i) b (mem y) (mem x) (sub_nonneg.mpr hr.2.le)
      hr.1.le (by ring)
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at w
  have k : H-b ≤ ‖a‖ := by linarith [norm_sub_norm_le (u i) a,high i]
  have j : 0 < (H-b)/2 := lt_of_lt_of_le (by positivity) t
  refine (field_displacement hd p l (show 0 < ‖a‖ by linarith)).trans ?_
  rw [div_le_div_iff₀ (by linarith : 0 < ‖a‖) j]
  linarith only [mul_le_mul_of_nonneg_left k p]

/-- The fields stay within b of their outer fields; c bounds the norm of the influence matrix. -/
theorem field_factorization (hd : 0 < d) (A : fields U h) (e : influences h B)
    (w : op B ≤ c) (u : Fin N → ambientSpace d)
    (high : ∀ i, H ≤ ‖u i‖) (near : ∀ i x, ‖h i x-u i‖ ≤ b) :
    factor U (c / max ((d:ℝ)+1) ((H-b)/2) * (d+1)) := by
  let D := max ((d:ℝ)+1) ((H-b)/2)
  have pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have q := field_continuous A
  letI := gibbs_prob q
  intro f p l
  have m := factor_at A pos (field_control hd u high near) e q f p l
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right w pos.le) (by positivity : 0 ≤ (d:ℝ)+1))
      (by positivity : 0 ≤ (d:ℝ)+1)) _) ?_) m
  exact entropy_nn (μ:=gibbs U) (f:=f) ⟨l.choose_spec.continuous,p⟩

theorem field_spins_op (hd : 0 < d) (A : fields U h) (e : influences h B)
    (w : op B ≤ c)
    (u : Fin N → ambientSpace d) (high : ∀ i, H ≤ ‖u i‖)
    (near : ∀ i x, ‖h i x-u i‖ ≤ b) :
    spinLSI U (d*(1-c/max ((d:ℝ)+1) ((H-b)/2))) := by
  have r := spin_of_factor hd A (field_factorization hd A e w u high near)
  rwa [mul_div_cancel_right₀ _ (by positivity : (d:ℝ)+1 ≠ 0)] at r

/-- Row and column bounds suffice, including the case of a nonpositive rate. -/
theorem field_spins (hd : 0 < d) (A : fields U h) (e : influences h B)
    (p : 0 ≤ b) (rows : ∀ i, ∑ j, B i j ≤ b) (cols : ∀ j, ∑ i, B i j ≤ b)
    (u : Fin N → ambientSpace d) (high : ∀ i, H ≤ ‖u i‖)
    (near : ∀ i x, ‖h i x-u i‖ ≤ b) :
    spinLSI U (d*(1-b/max ((d:ℝ)+1) ((H-b)/2))) := by
  exact field_spins_op hd A e (row_bound p e.2.1 rows cols) u high near

end TiltedSphere.Spin
