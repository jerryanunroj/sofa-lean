import SofaProof.Obtuse.PartialII.Thm1834

/-!
# Theorem 18.3.4 (the area bound), as printed

"Let `K` be a `κ`-cap such that `K ∖ N^κ(K)` contains a point of each of the three lines
`z₂ = 1/2`, `z₂ = −1/2` and `Π⁻`. Then `|K ∖ N^κ(K)| ≤ Q_κ(K)`. In particular
`|S| ≤ Q_κ(K_κ(S))` for every full `S ∈ U_κ`."

The first sentence is `Thm1834` (`thm1834`). Here `thm1834_full` adds the "in particular": by
Lemma 18.3.2 (`lem1832`), `K = K_κ(S)` is a `κ`-cap, `S ⊆ K ∖ N^κ(K)`, and `S` has points on the
three lines (`z₂ = ±1/2` and `e₁(κ) · z = a_K(κ) − 1`, which is `Π⁻`), so
`|S| ≤ |K ∖ N^κ(K)| ≤ Q_κ(K)`. The range is the one of `Thm1834`: `π/2 < θ < π`,
`0 < κ < γ = π − θ`.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

/-- **Theorem 18.3.4**, "in particular": `|S| ≤ Q_κ(K_κ(S))` for every full `S ∈ U_κ`
(`π/2 < θ < π`, `0 < κ < γ`). -/
theorem thm1834_full {θ κ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ)
    {S : Set ℝ²} (hU : S ∈ classU θ κ) (hF : IsFullU θ κ S) :
    volume S ≤ ENNReal.ofReal (QK (capK θ κ S) θ κ) := by
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hc : 1 + cos θ ≠ 0 := (one_add_cos_pos hθ0 h1).ne'
  obtain ⟨hK, -, hsub, ⟨u, hu, eu⟩, ⟨l, hl, el⟩, -, ⟨m, hm, em⟩⟩ := lem1832 hs hc hκ0.le hU hF
  calc volume S ≤ areaK (capK θ κ S) θ κ := measure_mono hsub
    _ ≤ ENNReal.ofReal (QK (capK θ κ S) θ κ) :=
      thm1834 θ h0 h1 κ hκ0 hκ1 _ hK ⟨u, hsub hu, eu⟩ ⟨l, hsub hl, el⟩ ⟨m, hsub hm, em⟩

end AngledSofa.Obtuse
