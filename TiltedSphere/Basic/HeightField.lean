import TiltedSphere.Basic.Sphere

/-! Define nonlinear height fields and their variational problem. State the interval reduction using unnormalized exponential moments. -/

noncomputable section
namespace TiltedSphere

section
open Set MeasureTheory
open scoped ContDiff

namespace HeightField
variable {d : ℕ}
def fieldPartition (d : ℕ) (V : ℝ → ℝ) :=
  ∫ x : unitSphere d, Real.exp (V (height x)) ∂sigma d
def fieldLaw (d : ℕ) (V : ℝ → ℝ) := (sigma d).withDensity fun x =>
  ENNReal.ofReal (Real.exp (V (height x)) / fieldPartition d V)
def fieldPotential (d : ℕ) (r : ℝ) (V : ℝ → ℝ) (t : ℝ) :=
  let D := fun f : ℝ → ℝ => derivWithin f (Icc (-1) 1)
  2*((1-t^2)*D (D V) t - d*t*D V t + r*V t) + (1-t^2)*(D V t)^2
def fieldSigns (B : ℝ → ℝ) :=
  (∀ t ∈ Ioo (0:ℝ) 1, deriv B t ≤ 0 ∧ deriv B t + deriv B (-t) ≤ 0) ∧
  ∃ t ∈ Ioo (0:ℝ) 1, deriv B t + deriv B (-t) < 0
def fieldQuadratic (B : ℝ → ℝ) :=
  ∃ C b : ℝ, 0 ≤ b ∧ ∀ t ∈ Icc (-1:ℝ) 1, B t = C - b*t^2
def fieldCost (V : ℝ → ℝ) (r : ℝ) (v : SobolevPair d) :=
  4*(∫ x, ‖v.2 x‖^2 ∂fieldLaw d V) - 2*r*entropy (fieldLaw d V) (fun x => v.1 x ^ 2)
def fieldUnit (V : ℝ → ℝ) (v : SobolevPair d) :=
  isWeakGradient v.1 v.2 ∧ (∫ x, v.1 x ^ 2 ∂fieldLaw d V) = 1
def fieldMinimum (V : ℝ → ℝ) (r : ℝ) (v : SobolevPair d) :=
  fieldUnit V v ∧ ∀ w : SobolevPair d, fieldUnit V w → fieldCost V r v ≤ fieldCost V r w
def fieldAxial (f : unitSphere d → ℝ) :=
  ∃ p : ℝ → ℝ, ∀ᵐ x ∂sigma d, f x = p (height x)
def widerConclusion (d : ℕ) (r : ℝ) (V : ℝ → ℝ) :=
  (∃ v : SobolevPair d, fieldMinimum V r v) ∧
  (∀ v : SobolevPair d, fieldMinimum V r v → fieldAxial v.1) ∧
  (r = d → ConcaveOn ℝ (Icc (-1) 1) V → ∀ v : SobolevPair d, isWeakGradient v.1 v.2 → 0 ≤ fieldCost V r v)
end HeightField
end

section
open MeasureTheory Set

namespace HeightField
def intervalMoment (a b k : ℝ) (T : ℝ → ℝ) :=
  ∫ x in Icc a b, T x * Real.exp (k*x)
def intervalLocalization : Prop :=
  ∀ (a b : ℝ) (V T F : ℝ → ℝ), a < b →
    ContinuousOn V (Icc a b) → ConcaveOn ℝ (Icc a b) V →
    ContinuousOn T (Icc a b) → ContinuousOn F (Icc a b) →
    (∫ x in Icc a b, T x * Real.exp (V x)) = 0 →
    (∀ x ∈ Icc a b, T x = 0 → F x ≤ 0) →
    (∀ l r k, a ≤ l → l < r → r ≤ b → intervalMoment l r k T = 0 →
      intervalMoment l r k F ≤ 0) →
    (∫ x in Icc a b, F x * Real.exp (V x)) ≤ 0
end HeightField
end

end TiltedSphere
