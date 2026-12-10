import SofaProof.Obtuse.Relaxed

/-!
# The one-dimensional area formula with multiplicity (track U2x)

The proof of Lemma 17.4.1 (pairing crossings) uses the one-dimensional area formula for a
Lipschitz function `p` (cited in the paper as [EG15, Section 3.3]):

* almost every height `h` is *regular*: `p` takes the value `h` only finitely often on `[a, b]`,
  only at interior times, and `p` is differentiable with `p′ ≠ 0` at each of them;
* the weighted signed formula `∫ g p′ = ∫ (∑_{p t = h} g t · sgn p′ t) dh` holds.

Mathlib has the change of variables only for injective maps
(`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`). `BanachIndicatrix` states the
formula. Lemmas 17.4.1, 19.4.5 and 20.6.2 use it. It is an outstanding obligation (plan §5.1).
-/

noncomputable section

namespace AngledSofa.Obtuse

open MeasureTheory Set
open scoped NNReal

/-- The times in `[a, b]` at which `p` takes the value `h`. -/
def crossings (p : ℝ → ℝ) (a b h : ℝ) : Set ℝ := {t ∈ Icc a b | p t = h}

/-- A regular height (proof of Lemma 17.4.1): finitely many visits, all at interior times of
differentiability with nonzero derivative. -/
def IsRegularHeight (p : ℝ → ℝ) (a b h : ℝ) : Prop :=
  (crossings p a b h).Finite ∧
    ∀ t ∈ crossings p a b h, t ∈ Ioo a b ∧ HasDerivAt p (deriv p t) t ∧ deriv p t ≠ 0

/-- **The one-dimensional area formula with multiplicity** ([EG15, Section 3.3], used in the
proof of Lemma 17.4.1): for `p` Lipschitz on `[a, b]` and `g` integrable there, almost every
height is regular and `∫ₐᵇ g p′ = ∫ ∑_{t ∈ p⁻¹(h)} g(t) sgn p′(t) dh`. -/
def BanachIndicatrix : Prop :=
  ∀ (p g : ℝ → ℝ) (a b : ℝ) (C : ℝ≥0), a ≤ b → LipschitzOnWith C p (Icc a b) →
    IntegrableOn g (Icc a b) →
      (∀ᵐ h, IsRegularHeight p a b h) ∧
      ∫ t in a..b, g t * deriv p t =
        ∫ h, ∑ᶠ t ∈ crossings p a b h, g t * (SignType.sign (deriv p t) : ℝ)

end AngledSofa.Obtuse
