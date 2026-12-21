import TiltedSphere.Basic.Sphere

/-! Define the entropy loss and one-axis support function. Specify the spin system, the tilt and the conditional entropy inequality. -/

noncomputable section
namespace TiltedSphere

section
open MeasureTheory Set
open scoped RealInnerProductSpace ContDiff

namespace Spin
variable {d N : ℕ}

def loss (k : ℝ) (G : unitSphere d → ambientSpace d) := 4 * ∫ x, ‖G x‖ ^ 2 ∂tiltedLaw d k
def entropyRate (d : ℕ) (k r : ℝ) := ∀ f G, @isWeakGradient d f G →
  r * entropy (tiltedLaw d k) (fun x => f x ^ 2) ≤ loss k G
def beck (k q : ℝ) (f : unitSphere d → ℝ) (G : unitSphere d → ambientSpace d) :=
  (d:ℝ)/(q-2)*((∫ x, |f x| ^ q ∂tiltedLaw d k) ^ (2/q) -
    ∫ x, f x ^ 2 ∂tiltedLaw d k) ≤ ∫ x, ‖G x‖ ^ 2 ∂tiltedLaw d k

def deficit (v : SobolevPair d) := 4*dirichletEnergy v.2 - 2*d*
  (∫ x, v.1 x ^ 2 * Real.log (v.1 x ^ 2) ∂sigma d)
def momentSupport (d : ℕ) (l : ℝ) := sSup ((fun k : ℝ =>
  2*d*Real.log (partitionFunction d k)-k^2*(1-l)) '' Ici 0)
abbrev configuration (d N : ℕ) := Fin N → unitSphere d
def gibbs (U : configuration d N → ℝ) :=
  let μ := Measure.pi (fun _ : Fin N => sigma d)
  μ.withDensity fun x => ENNReal.ofReal (Real.exp (U x) / ∫ y, Real.exp (U y) ∂μ)
def prodEnt (μ : Measure (configuration d N)) (f : configuration d N → ℝ) :=
  (∫ x, f x * Real.log (f x) ∂μ) - (∫ x, f x ∂μ)*Real.log (∫ x, f x ∂μ)
def spinLSI (U : configuration d N → ℝ) (r : ℝ) :=
  ∀ F : (Fin N → ambientSpace d) → ℝ, ContDiff ℝ ∞ F →
  r * prodEnt (gibbs U) (fun x => F (fun i => (x i).val) ^ 2) ≤
  2 * ∫ x, ∑ i : Fin N, ‖tangentGradient (fun y => F
    (Function.update (fun j => (x j).val) i y)) (x i)‖ ^ 2 ∂gibbs U
abbrev couplingMatrix (N : ℕ) := Matrix (Fin N) (Fin N) ℝ
def op (B : couplingMatrix N) := sSup (Set.range fun v : EuclideanSpace ℝ (Fin N) =>
  ‖WithLp.toLp 2 (B.mulVec v.ofLp)‖ / ‖v‖)
def system (U : configuration d N → ℝ) (b : ℝ) :=
  ∃ h : Fin N → configuration d N → ambientSpace d,
  (∀ i x (s : unitSphere d), U (Function.update x i s) - U x =
    ⟪h i x,s.val - (x i).val⟫) ∧
  b = op (Matrix.of fun i j => if i = j then 0 else
    sSup (Set.range fun p : configuration d N × unitSphere d =>
      ‖h i (Function.update p.1 j p.2) - h i p.1‖ / dist (p.1 j) p.2))
def bound (d : ℕ) (b : ℝ) := (d:ℝ)*max (1-b/(d+1)) 0
def allSizes (d : ℕ) (b r : ℝ) :=
  ∀ N : ℕ, ∀ U : configuration d N → ℝ, system U b → spinLSI U r
def mean (a : ambientSpace d) (g : unitSphere d → ℝ) :=
  (∫ s, Real.exp (⟪a,s.val⟫ + g s) ∂sigma d)⁻¹ •
  ∫ s, Real.exp (⟪a,s.val⟫ + g s) • s.val ∂sigma d
def logTilt (a : ambientSpace d) (g : unitSphere d → ℝ) :=
  Real.log ((∫ s, Real.exp (⟪a,s.val⟫ + g s) ∂sigma d) /
    ∫ s : unitSphere d, Real.exp ⟪a,s.val⟫ ∂sigma d)

def quat (x : unitSphere 3) : Quaternion ℝ := ⟨x.val 0,x.val 1,x.val 2,x.val 3⟩
def wilson {m P : ℕ} (p : Fin P → Fin m → Fin N) (rev : Fin P → Fin m → Bool)
    (u : Fin N → ambientSpace 3) (β : ℝ) (x : configuration 3 N) :=
  (∑ i, ⟪u i,(x i).val⟫) + β * ∑ a,
    ((List.ofFn fun j => if rev a j then star (quat (x (p a j)))
      else quat (x (p a j))).prod).re

def conditional (U f : configuration d N → ℝ) (i : Fin N) (x : configuration d N) :=
  (∫ y, Real.exp (U (Function.update x i y)) * f (Function.update x i y) ∂sigma d) /
  (∫ y, Real.exp (U (Function.update x i y)) ∂sigma d)
def factor (U : configuration d N → ℝ) (b : ℝ) :=
  ∀ f : configuration d N → ℝ, (∀ x, 0 < f x) → (∃ L, LipschitzWith L f) →
    (1-b/(d+1))*prodEnt (gibbs U) f ≤
      ∑ i, (prodEnt (gibbs U) f - prodEnt (gibbs U) (conditional U f i))

def tiltStatement (d : ℕ) :=
  ∀ (g : unitSphere d → ℝ) (L : ℝ), 0 ≤ L →
    (∀ s t, |g s - g t| ≤ L * dist s t) → ∀ a c : ambientSpace d,
    ‖mean a g - mean a 0‖ ≤ L/(d+1) ∧
    |logTilt a g - logTilt c g| ≤ L/(d+1)*‖a-c‖
end Spin
end

end TiltedSphere
