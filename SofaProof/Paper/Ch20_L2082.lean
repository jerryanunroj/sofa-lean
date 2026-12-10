import SofaProof.Obtuse.PatternI.C2087V2

/-!
# Lemma 20.8.2 (Excursions below the floor), as printed

**Lemma 20.8.2.** Every component of `{q₂ < 0}` adjoins an endpoint. Let `π/2 < θ ≤ θc` and
`δ = θ − π/2`. A component adjoining `0` lies in `[0, δ/2)` and satisfies `V < 1 − s` on its
closure. The reflected statement holds at `θ` with `U` in place of `V`. In particular, since
`δ/2 < θ/2`, every point of `[0, θ/2]` with `q₂ < 0` lies in a component adjoining `0`.

Setting: Section 20.8, i.e. `K` is a regular cap satisfying the refined law and (20.6) a.e. on
`[0, θ]`, and (20.13) (`Sec208Hyp θ K`). Here `q₂ = cornerH θ K`, `U = F⁻ = max(−F, 0)`,
`V = G⁻ = max(−G, 0)` with `F = armF θ K`, `G = armG θ K`, and `s = sin θ`. The set
`{q₂ < 0}` is taken in `[0, θ]` (`negSet θ K`), and a component is a connected component
(`connectedComponentIn`). "Adjoins `0`" is `0 ∈ closure C`, and "adjoins `θ`" is
`θ ∈ closure C`.

The proof assembles the existing pieces: `C2087V.component` (every point of `{q₂ < 0}` lies in an
interval `(0, r)` or `(u, θ)` on which `q₂ < 0`, with `q₂ = 0` at the inner end; this rests on
the first statement `C2087L.no_interior_excursion`), `C2087V.left_core` and
`C2087V.right_core` (the bounds `r ≤ δ − δ*` and `V < 1 − s`, resp. their reflections), and
`δ/2 < δ*` from Lemma 20.7.4 (`C2076.L2074.half_lt`).

## Main results

* `AngledSofa.Obtuse.PatternI.Ch20L2082.lem2082`: **Lemma 20.8.2**.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch20L2082

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse AngledSofa.Obtuse.PatternI

variable {θ : ℝ} {K : Set ℝ²}

/-- The set `{q₂ < 0}` in `[0, θ]`. -/
def negSet (θ : ℝ) (K : Set ℝ²) : Set ℝ := {t | t ∈ Icc 0 θ ∧ cornerH θ K t < 0}

/-- An interval `(a, b) ⊆ [0, θ]` on which `q₂ < 0`, with `q₂ ≥ 0` at both ends, is the
component of each of its points. -/
theorem component_eq_Ioo {a b t₀ : ℝ} (ha : 0 ≤ a) (hb : b ≤ θ)
    (hneg : ∀ t ∈ Ioo a b, cornerH θ K t < 0) (hqa : 0 ≤ cornerH θ K a)
    (hqb : 0 ≤ cornerH θ K b) (ht₀ : t₀ ∈ Ioo a b) :
    connectedComponentIn (negSet θ K) t₀ = Ioo a b := by
  have hsub : Ioo a b ⊆ negSet θ K := fun t ht =>
    ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, hneg t ht⟩
  refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn ht₀ hsub)
  intro x hx
  have hC := isPreconnected_connectedComponentIn (F := negSet θ K) (x := t₀)
  have ht₀C : t₀ ∈ connectedComponentIn (negSet θ K) t₀ := mem_connectedComponentIn (hsub ht₀)
  have hCN := connectedComponentIn_subset (negSet θ K) t₀
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have : a ∈ connectedComponentIn (negSet θ K) t₀ :=
      hC.Icc_subset hx ht₀C ⟨h, ht₀.1.le⟩
    linarith [(hCN this).2]
  · by_contra h
    push Not at h
    have : b ∈ connectedComponentIn (negSet θ K) t₀ :=
      hC.Icc_subset ht₀C hx ⟨ht₀.2.le, h⟩
    linarith [(hCN this).2]

/-- **Lemma 20.8.2 (Excursions below the floor).** Let `π/2 < θ ≤ θc`, `δ = θ − π/2`, and let
`K` satisfy the hypotheses of Section 20.8. Then:

* every component `C` of `{q₂ < 0}` adjoins an endpoint: `C = (0, r)` with `r < θ`, or
  `C = (u, θ)` with `0 < u`;
* a component adjoining `0` lies in `[0, δ/2)` and `V = G⁻ < 1 − s` on its closure;
* a component adjoining `θ` lies in `(θ − δ/2, θ]` and `U = F⁻ < 1 − s` on its closure;
* `δ/2 < θ/2`, and every point of `[0, θ/2]` with `q₂ < 0` lies in a component adjoining `0`. -/
theorem lem2082 (hθ : π / 2 < θ) (hc : θ ≤ θc) (hK : Sec208Hyp θ K) :
    (∀ t₀ ∈ negSet θ K,
      (∃ r, t₀ < r ∧ r < θ ∧ connectedComponentIn (negSet θ K) t₀ = Ioo 0 r) ∨
      (∃ u, 0 < u ∧ u < t₀ ∧ connectedComponentIn (negSet θ K) t₀ = Ioo u θ)) ∧
    (∀ t₀ ∈ negSet θ K, 0 ∈ closure (connectedComponentIn (negSet θ K) t₀) →
      connectedComponentIn (negSet θ K) t₀ ⊆ Ico 0 ((θ - π / 2) / 2) ∧
      ∀ t ∈ closure (connectedComponentIn (negSet θ K) t₀),
        max (-armG θ K t) 0 < 1 - sin θ) ∧
    (∀ t₀ ∈ negSet θ K, θ ∈ closure (connectedComponentIn (negSet θ K) t₀) →
      connectedComponentIn (negSet θ K) t₀ ⊆ Ioc (θ - (θ - π / 2) / 2) θ ∧
      ∀ t ∈ closure (connectedComponentIn (negSet θ K) t₀),
        max (-armF θ K t) 0 < 1 - sin θ) ∧
    (θ - π / 2) / 2 < θ / 2 ∧
    (∀ t₀ ∈ negSet θ K, t₀ ≤ θ / 2 → 0 ∈ closure (connectedComponentIn (negSet θ K) t₀)) := by
  have c := C2087V.ctx_of hθ hc hK
  have hθ0 := c.θ_pos
  have hπ := c.θ_lt
  have hs1 : 0 < 1 - sin θ := by
    have hc0 : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt hθ (by linarith [pi_pos])
    have := sin_sq_add_cos_sq θ
    have := sin_le_one θ
    by_contra h
    push Not at h
    nlinarith
  -- `δ/2 < δ*` (Lemma 20.7.4)
  have hδ : (θ - π / 2) / 2 < C2076.δstar := by
    refine C2076.L2074.half_lt (by linarith) (by linarith) ?_
    rw [sin_sub_pi_div_two]
    exact c.h_lt
  have hδ0 : 0 < C2076.δstar := C2076.L2074.δstar_pos
  -- the components
  have hcomp : ∀ t₀ ∈ negSet θ K,
      (∃ r, t₀ < r ∧ r < θ ∧ (∀ t ∈ Ioo 0 r, cornerH θ K t < 0) ∧ cornerH θ K r = 0 ∧
        connectedComponentIn (negSet θ K) t₀ = Ioo 0 r) ∨
      (∃ u, 0 < u ∧ u < t₀ ∧ (∀ t ∈ Ioo u θ, cornerH θ K t < 0) ∧ cornerH θ K u = 0 ∧
        connectedComponentIn (negSet θ K) t₀ = Ioo u θ) := by
    intro t₀ ht₀
    have ht0 : 0 < t₀ := lt_of_le_of_ne ht₀.1.1
      (fun h => by have := ht₀.2; rw [← h, c.q0] at this; exact lt_irrefl _ this)
    have htθ : t₀ < θ := lt_of_le_of_ne ht₀.1.2
      (fun h => by have := ht₀.2; rw [h, c.qθ] at this; exact lt_irrefl _ this)
    rcases C2087V.component c ⟨ht0, htθ⟩ ht₀.2 with ⟨r, htr, hrθ, hneg, hqr⟩ |
      ⟨u, hu0, hut, hneg, hqu⟩
    · exact Or.inl ⟨r, htr, hrθ, hneg, hqr, component_eq_Ioo le_rfl hrθ.le hneg c.q0.ge
        hqr.ge ⟨ht0, htr⟩⟩
    · exact Or.inr ⟨u, hu0, hut, hneg, hqu, component_eq_Ioo hu0.le le_rfl hneg hqu.ge
        c.qθ.ge ⟨hut, htθ⟩⟩
  -- a component adjoining `0` is of the first kind
  have hleft : ∀ t₀ ∈ negSet θ K, 0 ∈ closure (connectedComponentIn (negSet θ K) t₀) →
      ∃ r, 0 < r ∧ r < θ ∧ (∀ t ∈ Ioo 0 r, cornerH θ K t < 0) ∧ cornerH θ K r = 0 ∧
        connectedComponentIn (negSet θ K) t₀ = Ioo 0 r := by
    intro t₀ ht₀ h0
    rcases hcomp t₀ ht₀ with ⟨r, htr, hrθ, hneg, hqr, hC⟩ | ⟨u, hu0, hut, hneg, hqu, hC⟩
    · exact ⟨r, ht₀.1.1.trans_lt htr, hrθ, hneg, hqr, hC⟩
    · exfalso
      rw [hC, closure_Ioo (hut.trans_le ht₀.1.2).ne] at h0
      linarith [h0.1]
  have hright : ∀ t₀ ∈ negSet θ K, θ ∈ closure (connectedComponentIn (negSet θ K) t₀) →
      ∃ u, 0 < u ∧ u < θ ∧ (∀ t ∈ Ioo u θ, cornerH θ K t < 0) ∧ cornerH θ K u = 0 ∧
        connectedComponentIn (negSet θ K) t₀ = Ioo u θ := by
    intro t₀ ht₀ hθC
    rcases hcomp t₀ ht₀ with ⟨r, htr, hrθ, hneg, hqr, hC⟩ | ⟨u, hu0, hut, hneg, hqu, hC⟩
    · exfalso
      rw [hC, closure_Ioo (by linarith [ht₀.1.1])] at hθC
      linarith [hθC.2]
    · exact ⟨u, hu0, hut.trans_le ht₀.1.2, hneg, hqu, hC⟩
  refine ⟨fun t₀ ht₀ => ?_, fun t₀ ht₀ h0 => ?_, fun t₀ ht₀ hθC => ?_, by linarith [pi_pos],
    fun t₀ ht₀ ht₀2 => ?_⟩
  · rcases hcomp t₀ ht₀ with ⟨r, htr, hrθ, -, -, hC⟩ | ⟨u, hu0, hut, -, -, hC⟩
    · exact Or.inl ⟨r, htr, hrθ, hC⟩
    · exact Or.inr ⟨u, hu0, hut, hC⟩
  · obtain ⟨r, hr0, hrθ, hneg, hqr, hC⟩ := hleft t₀ ht₀ h0
    obtain ⟨hrb, hV⟩ := C2087V.left_core c hr0 hrθ hneg hqr
    rw [hC, closure_Ioo hr0.ne]
    refine ⟨fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩, fun t ht => max_lt (hV t ht) hs1⟩
  · obtain ⟨u, hu0, huθ, hneg, hqu, hC⟩ := hright t₀ ht₀ hθC
    obtain ⟨hub, hU⟩ := C2087V.right_core c hu0 huθ hneg hqu
    rw [hC, closure_Ioo huθ.ne]
    refine ⟨fun t ht => ⟨by linarith [ht.1], ht.2.le⟩, fun t ht => max_lt (hU t ht) hs1⟩
  · rcases hcomp t₀ ht₀ with ⟨r, htr, hrθ, -, -, hC⟩ | ⟨u, hu0, hut, hneg, hqu, hC⟩
    · rw [hC, closure_Ioo (by linarith [ht₀.1.1])]
      exact ⟨le_rfl, (ht₀.1.1.trans_lt htr).le⟩
    · exfalso
      have := (C2087V.right_core c hu0 (hut.trans_le ht₀.1.2) hneg hqu).1
      linarith

end AngledSofa.Obtuse.PatternI.Ch20L2082
