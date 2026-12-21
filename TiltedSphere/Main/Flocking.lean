import TiltedSphere.Main.OneSpin

/-! Specialize entropy dissipation to a normalized density. Multiply by the noise strength to obtain the instantaneous flocking estimate. -/

namespace TiltedSphere

section
open MeasureTheory
namespace Spin
theorem flock {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) (D : ℝ) (hD : 0 ≤ D)
    (f G) (hf : @isWeakGradient d f G) (h : (∫ x, f x ^ 2 ∂tiltedLaw d k) = 1) :
    2*D*d*(∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂tiltedLaw d k) ≤ D*loss k G := by
  have r : entropyRate d k (2*d) := (relaxation hd hk).1
  have e := r f G hf
  unfold entropy at e
  rw [h, Real.log_one, mul_zero, sub_zero] at e
  linarith only [mul_le_mul_of_nonneg_left e hD]
end Spin
end

end TiltedSphere
