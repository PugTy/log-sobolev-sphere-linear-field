# The sharp logarithmic Sobolev inequality for a sphere in a linear field

[![Lean](https://github.com/PugTy/log-sobolev-sphere-linear-field/actions/workflows/lean.yml/badge.svg)](https://github.com/PugTy/log-sobolev-sphere-linear-field/actions/workflows/lean.yml)

This repository contains a Lean 4 proof, checked against Mathlib, of the main results of the paper
[*The sharp logarithmic Sobolev inequality for a sphere in a linear field*](https://hexagonmath.org/abs/2612.05558v1)
(T. Pugachev, 2026, Hexagon preprint 2612.05558).

On the unit sphere S^d (d ≥ 1) with the tilted measure dν = e^{κz} dσ / Z(κ), κ ≥ 0,

    d · Ent_ν(f²) ≤ 2 ∫ |∇f|² dν      for every f in H¹(S^d),

the constant d is the best possible for every field strength, and equality holds exactly on the two lines
spanned by 1 and e^{−κz}.

In Lean, the main theorem reads

```lean
example {d : ℕ} {k : ℝ} (hd : 0 < d) (hk : 0 ≤ k) :
    isValid d k d ∧ (∀ r, isValid d k r → r ≤ d) ∧
    ∀ f G, @isWeakGradient d f G → (weakGap k d f G = 0 ↔ isExtremal k f) :=
  theorem_one hd hk
```

Here `isValid d k r` is the inequality with constant `r`, `isWeakGradient f G` says that f is in H¹ with weak gradient G,
`weakGap` is the difference of the two sides, and `isExtremal` describes the two lines.

## Where to start

[`TiltedSphere/Statements.lean`](TiltedSphere/Statements.lean) states the first sixteen results below as propositions.
It imports only the definitions and Mathlib, so these statements can be read without any proof.
[`TiltedSphere/Main.lean`](TiltedSphere/Main.lean) proves each of them. The other results are stated where they are proved.

| Result in the paper | Proposition | Lean theorem | Proof |
|---|---|---|---|
| Theorem 1: sharp constant and equality cases | `sharpInequality` | `theorem_one` | [TheoremOne.lean](TiltedSphere/Main/TheoremOne.lean) |
| Localization lemma for height fields | `localizationPrinciple` | `localization` | [Localization.lean](TiltedSphere/Main/Localization.lean) |
| Theorem for other height fields | `heightFieldTheorem` | `wider_theorem` | [Wider.lean](TiltedSphere/Main/Wider.lean) |
| Theorem 4: quadratic stability, power two optimal | `optimalStability` | `stability` | [Stability.lean](TiltedSphere/Main/Stability.lean) |
| Lemma 5: spectral gap larger than d | `strictGap` | `spectral_gap` | [SpectralGap.lean](TiltedSphere/Main/SpectralGap.lean) |
| Moment Theorem, one axis | `oneAxisBound` | `one_axis` | [OneAxis.lean](TiltedSphere/Main/OneAxis.lean) |
| One spin: optimal dissipation rate | `optimalDissipation` | `one_spin` | [OneSpin.lean](TiltedSphere/Main/OneSpin.lean) |
| Exponents below two | `subquadraticExponents` | `below_two` | [Below.lean](TiltedSphere/Main/Below.lean) |
| Exponents above two | `superquadraticFailure` | `above_two` | [Above.lean](TiltedSphere/Main/Above.lean) |
| Flocking estimate | `instantaneousFlocking` | `flocking` | [Flocking.lean](TiltedSphere/Main/Flocking.lean) |
| Lipschitz tilt | `lipschitzTilt` | `tilt` | [Tilt.lean](TiltedSphere/Main/Tilt.lean) |
| Lipschitz tilt is sharp | `optimalTilt` | `sharp_tilt` | [SharpTilt.lean](TiltedSphere/Main/SharpTilt.lean) |
| Partition function bound | `partitionBound` | `partition_bound` | [Partition.lean](TiltedSphere/Main/Partition.lean) |
| Many spins: entropy factorization | `entropyFactorization` | `factorization` | [Factorization.lean](TiltedSphere/Main/Factorization.lean) |
| Many spins: optimal uniform constant | `uniformSpinBound` | `many_spins` | [ManySpins.lean](TiltedSphere/Main/ManySpins.lean) |
| Gauge examples | `wilsonBound` | `gauge` | [Gauge.lean](TiltedSphere/Main/Gauge.lean) |
| Strong outer field: displacement at most 2L/\|a\|, and 2 is optimal | | `field_displacement`, `field_optimal` | [Field.lean](TiltedSphere/Main/Field.lean) |
| Strong outer fields: many spins | | `field_factorization`, `field_spins_op`, `field_spins` | [FieldSpins.lean](TiltedSphere/Main/FieldSpins.lean) |
| Pair interactions of either sign | | `signs` | [Signs.lean](TiltedSphere/Main/Signs.lean) |
| Moment Theorem: the constant 1 cannot be improved | | `sharp_moment` | [Moment.lean](TiltedSphere/Main/Moment.lean) |

## Scope

Formalised: Theorem 1, the theorem for other height fields, stability with the spectral gap, and the many-spin theorems,
with the bounds for strong outer fields and for interactions of either sign.

Proved by hand in the paper:

- the Moment Theorem beyond one axis, apart from the optimality of its constant;
- the explicit constants and their asymptotic orders;
- the passage from the instantaneous dissipation rate to all times;
- the remaining corollaries, examples and remarks. In the gauge example the face lengths and incidence counts are hypotheses.

## Build and check

Install [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.27.0) and Mathlib are pinned. Then run

```sh
lake exe cache get
lake build
lake env lean TiltedSphere/Audit.lean
```

The last command prints the axioms each main theorem uses. Every line must read `[propext, Classical.choice, Quot.sound]`,
the standard axioms of Lean and Mathlib; compare with [`audit/axioms.txt`](audit/axioms.txt). No `sorry` appears.

Build notes: after `lake exe cache get` (which downloads about 6 GB of compiled Mathlib), `lake build` took about
3 minutes on an Apple M4 Max laptop and used up to about 7 GB of memory. The source is about 19,800 lines in 64 files.

## Licence and citation

Apache License 2.0, see [LICENSE](LICENSE). To cite, see [CITATION.cff](CITATION.cff).
