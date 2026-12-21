import TiltedSphere.Basic.Spins
import TiltedSphere.Main.TheoremOne

/-! Express the optimal inequality as an entropy dissipation rate. Use sharpness to rule out every larger rate. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set
namespace Spin
theorem relaxation {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) :
    IsGreatest {r | entropyRate d k r} (2*d) := by
  obtain ⟨low,high,_⟩ := sharp_log_sobolev hd hk
  constructor
  · intro f G hf
    have h := low f G hf
    unfold weakGap at h
    unfold loss
    linarith
  · intro r hr
    change entropyRate d k r at hr
    have h : isValid d k (r/2) := by
      intro f G hf
      have e := hr f G hf
      unfold loss at e
      unfold weakGap
      linarith
    linarith [high _ h]
end Spin
end

end TiltedSphere
