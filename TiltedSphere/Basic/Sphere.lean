import Mathlib

/-! Define the sphere, the tilted law and entropy. Express weak differentiation by testing against projected constant vectors. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

abbrev ambientSpace (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))
abbrev unitSphere (d : ℕ) := Metric.sphere (0 : ambientSpace d) 1
def sigma (d : ℕ) : Measure (unitSphere d) :=
  let m := (volume : Measure (ambientSpace d)).toSphere
  (m univ)⁻¹ • m
variable {d : ℕ}
def height (x : unitSphere d) : ℝ := x.val 0
def partitionFunction (d : ℕ) (k : ℝ) := ∫ x : unitSphere d, Real.exp (k*height x) ∂sigma d
def tiltedLaw (d : ℕ) (k : ℝ) := (sigma d).withDensity fun x =>
  ENNReal.ofReal (Real.exp (k*height x) / partitionFunction d k)
def entropy (μ : Measure (unitSphere d)) (f : unitSphere d → ℝ) :=
  (∫ x, f x * Real.log (f x) ∂μ) -
  (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)
def tangentGradient (f : ambientSpace d → ℝ) (x : unitSphere d) :=
  gradient f x.val - ⟪gradient f x.val, x.val⟫ • x.val
def smoothGap (k r : ℝ) (f : ambientSpace d → ℝ) :=
  2 * (∫ x, ‖tangentGradient f x‖ ^ 2 ∂tiltedLaw d k) -
  r * entropy (tiltedLaw d k) (fun x => f x.val ^ 2)
def isSmoothValid (d : ℕ) (k r : ℝ) : Prop :=
  ∀ f : ambientSpace d → ℝ, ContDiff ℝ ∞ f → 0 ≤ smoothGap k r f
end

section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ}

def isWeakGradient (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) : Prop :=
  MemLp f 2 (sigma d) ∧ MemLp G 2 (sigma d) ∧
  (∀ᵐ x ∂sigma d, ⟪G x,x.val⟫ = 0) ∧
  ∀ (a : ambientSpace d) (φ : ambientSpace d → ℝ), ContDiff ℝ ∞ φ →
    (∫ x, φ x.val * ⟪G x,a⟫ ∂sigma d) =
    ∫ x, f x * (d * φ x.val * ⟪x.val,a⟫ - ⟪tangentGradient φ x,a⟫) ∂sigma d

def dirichletEnergy (G : unitSphere d → ambientSpace d) := ∫ x, ‖G x‖^2 ∂sigma d

def directMethod (d : ℕ) : Prop :=
  ∀ (q : ℝ) (P : (unitSphere d → ℝ) → ℝ) (a b : ℝ),
  2 < q → (d : ℝ)*(q-2) < 2*q → 0 < a →
  (∀ f G, isWeakGradient f G → (∫ x, f x ^ 2 ∂sigma d) = 1 →
    a * dirichletEnergy G - b ≤ dirichletEnergy G + P f) →
  (∀ (f : ℕ → unitSphere d → ℝ) (G : ℕ → unitSphere d → ambientSpace d) u V C,
    (∀ i, isWeakGradient (f i) (G i) ∧ dirichletEnergy (G i) ≤ C ∧ (∫ x, f i x ^ 2 ∂sigma d) = 1) →
    isWeakGradient u V → Filter.Tendsto (fun i => ∫ x, |f i x - u x| ^ q ∂sigma d)
      Filter.atTop (nhds 0) → Filter.Tendsto (fun i => P (f i)) Filter.atTop (nhds (P u))) →
  ∃ f G, isWeakGradient f G ∧ (∫ x, f x ^ 2 ∂sigma d) = 1 ∧
    ∀ u V, isWeakGradient u V → (∫ x, u x ^ 2 ∂sigma d) = 1 → dirichletEnergy G + P f ≤ dirichletEnergy V + P u

def weakPoisson (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) (r : unitSphere d → ℝ) :=
  isWeakGradient f G ∧ Integrable r (sigma d) ∧ ∀ φ : ambientSpace d → ℝ, ContDiff ℝ ∞ φ →
  (∫ x, ⟪G x,tangentGradient φ x⟫ ∂sigma d) = -(∫ x, r x * φ x.val ∂sigma d)

def sphereLaplacian (u : ambientSpace d → ℝ) (x : unitSphere d) : ℝ :=
  ∑ i : Fin (d+1), deriv (deriv (fun t : ℝ =>
    u (‖x.val + t • EuclideanSpace.single i (1 : ℝ)‖⁻¹ •
      (x.val + t • EuclideanSpace.single i (1 : ℝ))))) 0

def schauder (d : ℕ) : Prop :=
  ∀ f G (r : unitSphere d → ℝ) (C α : ℝ), weakPoisson f G r → 0 < α → α < 1 →
  (∀ x y, |r x - r y| ≤ C * dist x y ^ α) →
  ∃ u : ambientSpace d → ℝ, ContDiff ℝ 2 u ∧ (∀ᵐ x ∂sigma d, f x = u x.val) ∧ sphereLaplacian u = r

def strongMaximumPrinciple (d : ℕ) : Prop :=
  ∀ (Ω : Set (unitSphere d)) (u : ambientSpace d → ℝ) (C : ℝ), IsOpen Ω → IsPreconnected Ω →
  ContDiff ℝ 2 u → (∀ x ∈ Ω, 0 ≤ u x.val ∧ sphereLaplacian u x ≤ C * u x.val) →
  (∀ x ∈ Ω, u x.val = 0) ∨ ∀ x ∈ Ω, 0 < u x.val
end

end TiltedSphere

namespace TiltedSphere
open MeasureTheory Set
open scoped RealInnerProductSpace
variable {d : ℕ}

abbrev SobolevPair (d : ℕ) := (unitSphere d → ℝ) × (unitSphere d → ambientSpace d)
def admissible (d : ℕ) : Set (SobolevPair d) := {u | isWeakGradient u.1 u.2 ∧ (∫ x, u.1 x ^ 2 ∂sigma d) = 1}

def axisHeight (a x : unitSphere d) : ℝ := ⟪a.val,x.val⟫
def axisMoment (f : unitSphere d → ℝ) (a : unitSphere d) :=
  ∫ x, TiltedSphere.axisHeight a x^2 * f x^2 ∂sigma d

def weakGap (k r : ℝ) (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) :=
  2 * (∫ x, ‖G x‖ ^ 2 ∂tiltedLaw d k) - r * entropy (tiltedLaw d k) (fun x => f x ^ 2)
def isExtremal (k : ℝ) (f : unitSphere d → ℝ) :=
  ∃ c : ℝ, (∀ᵐ x ∂sigma d, f x = c) ∨ ∀ᵐ x ∂sigma d, f x = c * Real.exp (-k*height x)
def isValid (d : ℕ) (k r : ℝ) := ∀ f G, @isWeakGradient d f G → 0 ≤ weakGap k r f G
def theoremOne (d : ℕ) (k : ℝ) :=
  isValid d k d ∧ (∀ r, isValid d k r → r ≤ d) ∧
  ∀ f G, @isWeakGradient d f G → (weakGap k d f G = 0 ↔ isExtremal k f)
end TiltedSphere
