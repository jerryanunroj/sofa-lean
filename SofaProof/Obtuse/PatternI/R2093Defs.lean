import SofaProof.Obtuse.PatternI.Thm2094

/-!
# Lemma 20.9.3 (rigidity under horizontal contraction): the contact data of `G_θ`

The printed proof of Lemma 20.9.3 runs on contacts of `G_θ` along the turn. We record them in
the following form.

Write `n(γ) = (sin γ, cos γ)`. Then `n(θ − t) = u_α(t)` and `n(−t) = u_β(t)`.

A **unit contact** of `G` with normal `n(γ)` against the normal `n(δ)` is a pair `P, Q` with:

* `P ∈ G`;
* `(P − Q) · n(γ) = 1`;
* for some `W ∈ G`, `Q` is a limit of points `p ∈ G` with `(W − p) · n(δ) > 1`.

At an interior core time `t` the proof uses:

* `P = c_α(t)`, `Q = q(t)`, `W = c_β(t)`;
* the approximating points `p = q(t − h)`, `h ↓ 0`.

The strict inequality there is `q'(t) · u_β(t) = s G_*(t) > 0` (Lemma 19.3.3(a)).

On the tail it uses:

* `P = c_α(t)`;
* the tail point `Q = E_B(t) = q(t) − s F_*(t) v_α(t)`, which has the strict inequality
  itself.

The `β`-contacts are the reflections.

The proof then uses two facts about these contacts, which together form the Prop `GContacts θ`.

* **Cut-out.** The supporting inequalities at the contact times, together with the floor, cut
  out the cap `K* = K_{G_θ}`. This is Proposition 19.3.2 and Lemma 2.3.4, by continuity and
  reflection.
* **Cover.** The open intervals between the abscissae of `Q = q(t)` and `P = c_α(t)`, and
  their reflections, cover the interior of the horizontal projection of `G_θ`. This uses
  Lemma 13.2.4(b) (`q₁'(θ/2) < 0`), the unit contact equations and Proposition 19.3.2.

## Main definitions

* `UContact G γ δ P Q`: a unit contact.
* `AlphaContact θ G t P Q`, `BetaContact θ G t P Q`: contacts at a time `t ∈ (0, θ)` with
  the normals `u_α(t)` and `u_β(t)`.
* `ContactData θ G`: the cut-out and the cover for a set `G`.
* `GContacts θ`: `ContactData θ G_θ`. This is the contact input of the proof of
  Lemma 20.9.3, from Proposition 19.3.2, Lemmas 19.3.3(a), 2.3.4 and 13.2.4(b).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace R2093

/-- A **unit contact** of `G` with normal `n(γ)` against `n(δ)` (proof of Lemma 20.9.3):
`P ∈ G`, `(P − Q) · n(γ) = 1`, and `Q` is a limit of points `p ∈ G` with
`(W − p) · n(δ) > 1` for a fixed `W ∈ G`. -/
structure UContact (G : Set ℝ²) (γ δ : ℝ) (P Q : ℝ²) : Prop where
  memP : P ∈ G
  unit : ⟪P - Q, nv γ⟫ = 1
  approx : ∃ W ∈ G, Q ∈ closure {p ∈ G | 1 < ⟪W - p, nv δ⟫}

/-- An `α`-contact at time `t ∈ (0, θ)`: a unit contact with normal `u_α(t) = n(θ − t)`
against `u_β(t) = n(−t)`. -/
def AlphaContact (θ : ℝ) (G : Set ℝ²) (t : ℝ) (P Q : ℝ²) : Prop :=
  t ∈ Ioo 0 θ ∧ UContact G (θ - t) (-t) P Q

/-- A `β`-contact at time `t ∈ (0, θ)`: a unit contact with normal `u_β(t) = n(−t)` against
`u_α(t) = n(θ − t)`. -/
def BetaContact (θ : ℝ) (G : Set ℝ²) (t : ℝ) (P Q : ℝ²) : Prop :=
  t ∈ Ioo 0 θ ∧ UContact G (-t) (θ - t) P Q

/-- The contact data of a set `G` used in the proof of Lemma 20.9.3.

* `cut`: a point of the strip `P` that satisfies the supporting inequality
  `r · n ≤ P · n` of every contact lies in the cap `K_G`.
* `cover`: the horizontal projection of `G` lies in `[A, B]`, and every abscissa in `(A, B)`
  lies strictly between the abscissae of `P` and `Q` for some contact. -/
structure ContactData (θ : ℝ) (G : Set ℝ²) : Prop where
  cut : ∀ r ∈ Hstrip,
    (∀ t P Q, AlphaContact θ G t P Q → ⟪r, nv (θ - t)⟫ ≤ ⟪P, nv (θ - t)⟫) →
    (∀ t P Q, BetaContact θ G t P Q → ⟪r, nv (-t)⟫ ≤ ⟪P, nv (-t)⟫) → r ∈ capOf θ G
  cover : ∃ A B : ℝ, projX G ⊆ Icc A B ∧ ∀ y ∈ Ioo A B, ∃ t P Q,
    (AlphaContact θ G t P Q ∨ BetaContact θ G t P Q) ∧ min (P 0) (Q 0) < y ∧
      y < max (P 0) (Q 0)

end R2093

/-- **The contacts of `G_θ`** in the proof of Lemma 20.9.3.

* The core contacts `(c_α(t), q(t))` and the tail contacts `(c_α(t), E_B(t))`, with their
  reflections, cut out `K* = K_{G_θ}` together with the floor. This is Proposition 19.3.2
  and Lemma 2.3.4 (using Lemma 19.3.3(a) for the core contacts and the tail sign for the tail
  contacts).
* The open intervals between their abscissae cover the interior of the horizontal projection
  of `G_θ`. This is Lemma 13.2.4(b) and Proposition 19.3.2. -/
def GContacts (θ : ℝ) : Prop := R2093.ContactData θ (Gobtuse θ)

end AngledSofa.Obtuse.PatternI
