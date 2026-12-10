import SofaProof.Obtuse.CapI
import SofaProof.Paper.Ch09Lem913

/-!
# Caps of Definition 4.1.2 versus θ-caps of Definition 5.3.1

After Definition 4.1.2 the paper says: "For θ ≤ π/2 these caps are the θ-caps of
Definition 5.3.1." After Definition 5.3.1 it says, conversely: "For ω = θ these are precisely
the caps of Definition 4.1.2."

The caps of Definition 4.1.2 are `AngledSofa.Obtuse.IsCapI θ K` (a convex body `K ⊆ P` with
`h_K(π/2) = 1` and `K = P ∩ ⋂_{ψ ∈ J} H_K(ψ)`, `J = [π/2 − θ, π/2 + θ]`). The ω-caps of
Definition 5.3.1 are `AngledSofa.Acute.IsCapθ θ ω K`, which `AngledSofa.Acute.isCapθ_iff`
identifies with the printed definition under `Setup θ ω` (`0 < ω ≤ θ ≤ π/2`). For `ω = θ` we
have `P_ε = P` (the strip, `Pθ_self`), `α(ω) = π/2` (`al_self`), so the extra condition
`h_K(π/2 − ε) = 1` is `h_K(π/2) = 1`, and the normal set `α([0, θ]) ∪ β([0, θ])` is
`J = [π/2 − θ, π/2 + θ]` (`capJ_self_eq`).

The statement concerns caps only. The niches and area functionals of Definition 4.1.2 and
Definition 5.3.5 differ (the latter truncates the niche to `Υ` and uses the open time interval),
as the paper says after Definition 4.1.2; nothing about them is claimed here.

## Main statements

* `AngledSofa.Paper.Jθ_eq_capJ_self`: `J = α([0, θ]) ∪ β([0, θ])` for `0 < θ ≤ π/2`.
* `AngledSofa.Paper.isCapI_iff_isCapθ`: for `0 < θ ≤ π/2`, a set is a cap of
  Definition 4.1.2 if and only if it is a θ-cap of Definition 5.3.1.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute

variable {θ : ℝ} {K : Set ℝ²}

/-- For `0 < θ ≤ π/2`, the arc `J = [π/2 − θ, π/2 + θ]` of Definition 4.1.2 is the normal set
`α([0, θ]) ∪ β([0, θ])` of Definition 5.3.1 with `ω = θ`. -/
theorem Jθ_eq_capJ_self (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : Obtuse.Jθ θ = capJ θ θ := by
  rw [capJ_self_eq hθ0 hθ1, Obtuse.Jθ]
  congr 1 <;> simp only [al, be] <;> ring

/-- **The remark after Definition 4.1.2** (and its converse after Definition 5.3.1). For
`0 < θ ≤ π/2`, the caps of Definition 4.1.2 are exactly the θ-caps of Definition 5.3.1
(ω = θ). -/
theorem isCapI_iff_isCapθ (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    Obtuse.IsCapI θ K ↔ IsCapθ θ θ K := by
  rw [isCapθ_iff ⟨hθ0, hθ1, hθ0, le_rfl⟩, Pθ_self, ← Jθ_eq_capJ_self hθ0 hθ1, al_self]
  constructor
  · intro h
    exact ⟨h.convex, h.isCompact, h.nonempty, h.subset, h.supp_top, h.supp_top, h.eq_iInter⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h7⟩

end AngledSofa.Paper
