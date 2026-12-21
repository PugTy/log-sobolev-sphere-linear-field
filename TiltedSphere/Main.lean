import TiltedSphere.Main.FieldSpins
import TiltedSphere.Main.Moment
import TiltedSphere.Statements
import TiltedSphere.Main.TheoremOne
import TiltedSphere.Main.Localization
import TiltedSphere.Main.Wider
import TiltedSphere.Main.Stability
import TiltedSphere.Main.SpectralGap
import TiltedSphere.Main.OneAxis
import TiltedSphere.Main.Flocking
import TiltedSphere.Main.Below
import TiltedSphere.Main.Above
import TiltedSphere.Main.Tilt
import TiltedSphere.Main.SharpTilt
import TiltedSphere.Main.Partition
import TiltedSphere.Main.Factorization
import TiltedSphere.Main.ManySpins
import TiltedSphere.Main.Gauge

/-! Prove the public propositions in paper order. Each proof refers to the corresponding result in its topic module. -/

namespace TiltedSphere

theorem theorem_one : sharpInequality := @sharp_log_sobolev

theorem localization : localizationPrinciple := @HeightField.localize

theorem wider_theorem : heightFieldTheorem := @HeightField.wider_bound

theorem stability : optimalStability := @Spectral.optimal_stability

theorem spectral_gap : strictGap := @Spectral.strict_spectral_gap

theorem one_axis : oneAxisBound := @Spin.axis_bound

theorem one_spin : optimalDissipation := @Spin.relaxation

theorem below_two : subquadraticExponents := @Spin.below

theorem above_two : superquadraticFailure := @Spin.above

theorem flocking : instantaneousFlocking := @Spin.flock

theorem tilt : lipschitzTilt := @Spin.tilt

theorem sharp_tilt : optimalTilt := @Spin.sharp_tilt

theorem partition_bound : partitionBound := @Spin.log_z_bound

theorem factorization : entropyFactorization := @Spin.factorization

theorem many_spins : uniformSpinBound := @Spin.spins

theorem gauge : wilsonBound := @Spin.gauge

end TiltedSphere
