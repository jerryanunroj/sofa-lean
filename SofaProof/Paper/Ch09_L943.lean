import SofaProof.Acute.AleQ

/-!
# Lemma 9.4.3: the tail half-planes are disjoint

**Lemma 9.4.3 (The tail half-planes are disjoint).** If `K` satisfies (W), then
`P ∩ H̆^R ∩ H̆^L = ∅`. Moreover `(Z^L_K)₁ < (W^R_K)₁`.

Conventions of Chapter 9 (geometric part): `0 < θ ≤ π/2`, `φ ∈ (0, θ/2)`, `χ = θ − φ`,
`P = {0 ≤ y ≤ 1}` (`Sofa.Hstrip`), `H̆^R = H^b_K(φ)` (`Acute.hpB θ K φ`), `H̆^L = H^d_K(χ)`
(`Acute.hpD K (θ − φ)`), and `W^R_K`, `Z^L_K` the floor points of their boundary lines
(`Acute.WR`, `Acute.ZL`, with abscissae `(a(φ) − 1)/sin χ` and `−(b(χ) − 1)/sin χ`). The width
condition (W) is `a(φ) + b(χ) > 2 + 2 cos χ` (`Acute.WidthCond`). We prove the lemma under the
weaker hypothesis `0 < φ < θ` in place of `φ < θ/2`, for any set `K` (the support values `a, b`
are those of `K`); the first claim even holds for every point of height at most one.

The first claim is `Acute.inter_hpB_hpD_eq_empty` (pointwise form); here it is restated as the
printed set identity. The second claim is new.

## Proof (as printed)

At height `y`, `H̆^R = {x ≥ x_R(y)}` and `H̆^L = {x ≤ x_L(y)}`, with
`x_R(y) − x_L(y) = (a(φ) + b(χ) − 2 − 2y cos χ)/sin χ > 0` for `0 ≤ y ≤ 1` by (W). At `y = 0`
this is the second claim.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-- **Lemma 9.4.3**, first claim: `P ∩ H̆^R ∩ H̆^L = ∅` under (W). -/
theorem lemma943_inter {θ φ : ℝ} {K : Set ℝ²} (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hW : WidthCond θ φ K) : Hstrip ∩ hpB θ K φ ∩ hpD K (θ - φ) = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro ⟨hP, hB⟩ hD
  exact inter_hpB_hpD_eq_empty hθ1 hφ0 hφθ hW hP.2 hB hD

/-- **Lemma 9.4.3**, second claim: `(Z^L_K)₁ < (W^R_K)₁` under (W). -/
theorem lemma943_floor {θ φ : ℝ} {K : Set ℝ²} (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hW : WidthCond θ φ K) : ZL θ φ K 0 < WR θ φ K 0 := by
  have hs : 0 < sin (θ - φ) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  have hc : 0 < cos (θ - φ) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  simp only [ZL, WR, vec_coord_zero]
  unfold WidthCond at hW
  rw [div_lt_div_iff_of_pos_right hs]
  linarith

/-- **Lemma 9.4.3** (The tail half-planes are disjoint), both claims. -/
theorem lemma943 {θ φ : ℝ} {K : Set ℝ²} (hθ1 : θ ≤ π / 2) (hφ0 : 0 < φ) (hφθ : φ < θ)
    (hW : WidthCond θ φ K) :
    Hstrip ∩ hpB θ K φ ∩ hpD K (θ - φ) = ∅ ∧ ZL θ φ K 0 < WR θ φ K 0 :=
  ⟨lemma943_inter hθ1 hφ0 hφθ hW, lemma943_floor hθ1 hφ0 hφθ hW⟩

end AngledSofa.Paper
