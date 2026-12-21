import TiltedSphere.Basic.Spins
import TiltedSphere.Analysis.Minimizers

/-! Rotate the quadratic variational bound onto an arbitrary axis. Take the supremum over all field strengths. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set

namespace Spin
open scoped RealInnerProductSpace ContDiff
variable {d : ℕ}

open Submodule
lemma axis_bound (hd : 0 < d) {v : SobolevPair d} (h : v ∈ admissible d) (a : unitSphere d) :
    momentSupport d (axisMoment v.1 a) ≤ deficit v := by
  let R := (ℝ ∙ ((pole d).val-a.val))ᗮ.reflection
  have e : act R (pole d) = a := Subtype.ext (reflection_sub (by simp))
  have j : rotated R v ∈ admissible d :=
    ⟨h.1.pull R,(int_act R (fun x => v.1 x^2)).trans h.2⟩
  apply csSup_le
  · exact (nonempty_Ici).image _
  rintro _ ⟨k,hk,rfl⟩
  have w := minimum_value_le hd hk j
  rw [functional_rotated,e] at w
  simp only [axisMoment,pole_height,minimumValue,functional,perturbation] at w
  unfold deficit axisMoment
  linarith
end Spin
end

end TiltedSphere
