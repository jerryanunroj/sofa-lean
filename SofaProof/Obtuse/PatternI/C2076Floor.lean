import SofaProof.Obtuse.PatternI.C2076Lem2074

/-!
# The floor-width step of Theorem 20.7.5 and Lemma 20.8.2

Two contacts, one at height zero and one at height one, cost the horizontal distance
`b*(t) = sec(δ − t) + tan(t/2)` (proofs of Theorem 20.7.5 and Lemma 20.8.2). "Replacing the latter
by its tangent at zero gives the following common lower bound" (before Lemma 20.7.4):
`b*(t) ≥ L(δ)` for `0 ≤ t ≤ δ`. So a floor width that dominates `b*` at some time in `[0, δ]` is
at least `L(δ)`. Both "`w_p ≥ L(δ)`" in (20.11) and "`w ≥ L(δ)`" in the proof of Lemma 20.8.2 are
of this form.

## Main statements

* `Floor.lfun_le_bstar`: `L(δ) ≤ sec(δ − t) + tan(t/2)` for `t ∈ [0, δ]`, `0 < δ < π/2`.
* `Floor.lfun_le_of_bstar_le`: the floor-width step. If `b*(t) ≤ w` for some `t ∈ [0, δ]`, then
  `L(δ) ≤ w`.
* `Atom2075 θ K S u`: the data of an `α(0)`-atom with the unit chord of Proposition 20.7.2 at `u`.
* `Floor2075` (open): the first floor width in the proof of Theorem 20.7.5,
  `w_p ≥ min_{0≤t≤δ} b*(t)`.
* `Floor.floor2075_lfun`: from `Floor2075`, `w_p ≥ L(δ)`, the first half of (20.11).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

namespace Floor

/-- `b*(t) ≥ L(δ)`: the minimum defining `L(δ)` uses `t/2 ≤ tan(t/2)`. -/
theorem lfun_le_bstar {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < π / 2) (ht : t ∈ Icc 0 δ) :
    Lfun δ ≤ 1 / cos (δ - t) + tan (t / 2) := by
  have h := L2074.Lfun_le hδ0.le hδ1 ht
  have htan : t / 2 ≤ tan (t / 2) := le_tan (by linarith [ht.1]) (by linarith [ht.2, pi_pos])
  linarith

/-- **The floor-width step** (Theorem 20.7.5, Lemma 20.8.2): a width that dominates
`b*(t) = sec(δ − t) + tan(t/2)` at some `t ∈ [0, δ]` is at least `L(δ)`. -/
theorem lfun_le_of_bstar_le {δ w : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < π / 2)
    (h : ∃ t ∈ Icc 0 δ, 1 / cos (δ - t) + tan (t / 2) ≤ w) : Lfun δ ≤ w := by
  obtain ⟨t, ht, hw⟩ := h
  exact (lfun_le_bstar hδ0 hδ1 ht).trans hw

end Floor

/-- The data of an `α(0)`-atom in the proof of Theorem 20.7.5: the hypotheses of Section 20.7
(`UnsepMax`, `AppSeq2023`), the upper end `p = v⁺_K(α(0))` of the end face at height `h > 0`,
and the unit chord of Proposition 20.7.2 at `u ∈ (π/2, θ)`. -/
structure Atom2075 (θ : ℝ) (K S : Set ℝ²) (u₀ : ℝ) : Prop where
  unsep : UnsepMax θ K S
  seq : AppSeq2023 θ K
  high : 0 < vtxP K (al θ 0) 1
  mem : u₀ ∈ Ioo (π / 2) θ
  chord : edge K (al θ u₀) = {vtxP K (al θ 0) + u (al θ u₀)}
  hidden : segment ℝ (VR K) (vtxP K (al θ 0)) \ {vtxP K (al θ 0)} ⊆ wedgeS θ K u₀
  dmax : supportFn K (al θ u₀) - ⟪vtxP K (al θ 0), u (al θ u₀)⟫ = 1
  dle : ∀ t ∈ Icc 0 θ, supportFn K (al θ t) - ⟪vtxP K (al θ 0), u (al θ t)⟫ ≤ 1
  height : vtxP K (al θ 0) 1 ≤ 1 - cos (θ - u₀)

/-- **The first floor width** in the proof of Theorem 20.7.5: "First,
`w_p ≥ min_{0≤t≤δ} {sec(δ − t) + tan(t/2)}`", where `w_p = p₁ − T_{L,1}`, `δ = θ − π/2`. The
printed proof: otherwise `q₂ < 0` just after zero, the contacts stay at `p`, `T_L` until `q₂`
returns to zero, and `p` would still support at the horizontal normal `α(δ)`, contrary to
`r₁ > p₁`. -/
def Floor2075 : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ ≤ θc → ∀ (K S : Set ℝ²) (u₀ : ℝ), Atom2075 θ K S u₀ →
    ∃ t ∈ Icc 0 (θ - π / 2),
      1 / cos (θ - π / 2 - t) + tan (t / 2) ≤ vtxP K (al θ 0) 0 - topL K

/-- `w_p ≥ L(δ)`, the first half of (20.11), from `Floor2075`. -/
theorem Floor.floor2075_lfun (hF : Floor2075) {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ θc)
    (hπ : θ < π) {K S : Set ℝ²} {u₀ : ℝ} (hA : Atom2075 θ K S u₀) :
    Lfun (θ - π / 2) ≤ vtxP K (al θ 0) 0 - topL K :=
  Floor.lfun_le_of_bstar_le (by linarith) (by linarith) (hF θ h0 h1 K S u₀ hA)

end AngledSofa.Obtuse.PatternI.C2076
