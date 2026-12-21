import TiltedSphere.Basic.Sphere

/-! Define the weighted mass and energy. Measure distance to the two equality lines. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory

namespace Spectral
variable {d : ℕ}

def weightedMass (k : ℝ) (f : unitSphere d → ℝ) := ∫ x, f x ^ 2 ∂tiltedLaw d k

def weightedEnergy (k : ℝ) (G : unitSphere d → ambientSpace d) := ∫ x, ‖G x‖ ^ 2 ∂tiltedLaw d k

def extremalDistance (k : ℝ) (f : unitSphere d → ℝ) :=
  ⨅ b : Bool, ⨅ c : ℝ, Real.sqrt (weightedMass k
    (fun x => f x - c * (if b then Real.exp (-k*height x) else 1)))

def spectralGap (d : ℕ) (k : ℝ) : Prop :=
  ∃ r : ℝ, d < r ∧ ∀ f G, @isWeakGradient d f G → (∫ x, f x ∂tiltedLaw d k) = 0 →
    r * weightedMass k f ≤ weightedEnergy k G

def quadraticStability (d : ℕ) (k : ℝ) : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∀ f G, @isWeakGradient d f G → weightedMass k f = 1 →
    c * extremalDistance k f ^ 2 ≤ 2 * weakGap k d f G) ∧
  ∀ p : ℝ, p < 2 → ∀ c : ℝ, 0 < c →
    ∃ f G, @isWeakGradient d f G ∧ weightedMass k f = 1 ∧ 0 < extremalDistance k f ∧
      2 * weakGap k d f G < c * extremalDistance k f ^ p
end Spectral
end

end TiltedSphere
