import SofaProof.Obtuse.PatternI.R2093Main
import SofaProof.Obtuse.PatternI.R2093CThree

/-!
# The contacts of `G_θ` (proof of Lemma 20.9.3): assembly

`GContacts θ` is proved on the three-phase range `[θ₂, θc]` (`R2093.gContacts_three`). On the
five-phase range `(π/2, θ₂)` it remains an input. There it would follow from the `β`-contact
family `R2093.BetaFamily` of the obtuse five-phase sofa (`R2093.BetaFamily.contactData`), whose
fields are the five-phase forms of the facts used in `R2093CThree.lean`:

* the tail contacts `(c_β(t), E_D(t))` for `0 < t < φ`;
* the core contacts `(c_β(t), q(t))` for `φ < t < θ − φ`;
* the cover of the left half of the projection.

## Main statements

* `gContacts_of_five`: `GContacts θ` for `π/2 < θ ≤ θc`, given it on `(π/2, θ₂)`.
* `lem2093_of_five`: **Lemma 20.9.3** (`Lem2093`) from `GobtuseFacts` and the five-phase
  contacts.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set

/-- `GContacts θ` on `(π/2, θc]`, given it on the five-phase range `(π/2, θ₂)`. -/
theorem gContacts_of_five (h5 : ∀ θ, π / 2 < θ → θ < θ₂ → GContacts θ) :
    ∀ θ, π / 2 < θ → θ ≤ θc → GContacts θ := by
  intro θ h0 hc
  rcases lt_or_ge θ θ₂ with h | h
  · exact h5 θ h0 h
  · exact R2093.gContacts_three h hc

/-- **Lemma 20.9.3** (rigidity under horizontal contraction), from `GobtuseFacts`
(Propositions 13.3.5, 19.3.2, 20.9.1) and the contacts of the five-phase sofa `G_θ` for
`π/2 < θ < θ₂` (proof of Lemma 20.9.3: Proposition 19.3.2, Lemmas 19.3.3(a), 2.3.4, 13.2.4(b)).
On `[θ₂, θc]` the contacts are proved. -/
theorem lem2093_of_five (hF : ∀ θ, π / 2 < θ → θ ≤ θc → GobtuseFacts θ)
    (h5 : ∀ θ, π / 2 < θ → θ < θ₂ → GContacts θ) : Lem2093 :=
  lem2093_of hF (gContacts_of_five h5)

end AngledSofa.Obtuse.PatternI
