import SofaProof.Obtuse.Relaxed
import Sofa.SupportLipschitz

/-!
# Extending a turn (Lemma 3.3.2 and the strip lemma)

* `inner_rotateTranslate_u`, `inner_rotateTranslate_sub`: projections under the rigid motion
  `rotateTranslate t p` of the specification.
* `continuous_width`: widths of a nonempty compact set depend continuously on the direction.
* `sub_le_of_width_le`, `le_add_of_width_le`: a set of width at most one in direction `u r` lies
  in the unit strip below its support line.
* `subset_hallAt_of_width_be`, `subset_hallAt_of_width_al`: **the strip lemma** (used in
  Lemma 18.2.2(b) and Lemma 3.3.2): a compact set of width at most one in the direction `u_β(t)`
  or `u_α(t)` fits the hallway `L_t(y)` with outer corner `y = y_S(t)`.
* `exists_max_ext`: a one-sided maximal extension of a width condition.
* `lem332_widths`: **Lemma 3.3.2** (extending at both ends) for the width conditions. Given
  continuous widths `w₀, w₁` with `w₀(b) ≤ 1` and `w₁(a) ≤ 1` on a turn `[a, b]` of length at
  most `L`, there are `d₀, d₁ ≥ 0` with `w₀ ≤ 1` on `[b, b + d₀]`, `w₁ ≤ 1` on `[a − d₁, a]`, total
  length at most `L`, and either the total length is `L` or both new end widths equal one.
  (The paper extends `w₀` backward and `w₁` forward; the statement is the same up to
  reflection of time.) With the strip lemma the set fits the hallway at every time of the
  extended interval.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa AngledSofa.Acute
open scoped RealInnerProductSpace

/-! ## Projections under the rigid motions of the specification -/

theorem inner_rotateTranslate_u (t : ℝ) (p x : ℝ²) (φ : ℝ) :
    ⟪rotateTranslate (t : Real.Angle) p x, u φ⟫ = ⟪x + p, u (φ - t)⟫ := by
  rw [rotateTranslate_apply]
  have hw : x + p = !₂[(x + p) 0, (x + p) 1] := by ext i; fin_cases i <;> rfl
  rw [hw, rotation_apply_coord, inner_eq, inner_eq]
  simp only [Real.Angle.cos_coe, Real.Angle.sin_coe, u_coord_zero, u_coord_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, cos_sub, sin_sub]
  ring

theorem inner_rotateTranslate_sub (t : ℝ) (p x z : ℝ²) (φ : ℝ) :
    ⟪rotateTranslate (t : Real.Angle) p x - rotateTranslate (t : Real.Angle) p z, u φ⟫ =
      ⟪x - z, u (φ - t)⟫ := by
  rw [inner_sub_left, inner_rotateTranslate_u, inner_rotateTranslate_u, ← inner_sub_left]
  congr 1
  abel

/-! ## Widths -/

theorem continuous_width {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) :
    Continuous (width S) :=
  (continuous_supportFn hS hne).add ((continuous_supportFn hS hne).comp
    (continuous_id.add continuous_const))

/-- A point of a set of width at most one in direction `u r` lies within one of the support
line. -/
theorem sub_le_of_width_le {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) {r : ℝ}
    (hw : width S r ≤ 1) {p : ℝ²} (hp : p ∈ S) : supportFn S r - 1 ≤ ⟪p, u r⟫ := by
  obtain ⟨p₀, hp₀, h₀⟩ := exists_supportFn_eq hS hne r
  have := (width_le_one_iff hS hne r).1 hw p₀ hp₀ p hp
  rw [inner_sub_left, h₀] at this
  linarith

/-- If the width in direction `u r` equals one, the set has a point on the line one unit below
the support line. -/
theorem exists_eq_sub_one_of_width_eq {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty)
    {r : ℝ} (hw : width S r = 1) : ∃ p ∈ S, ⟪p, u r⟫ = supportFn S r - 1 := by
  obtain ⟨q₀, hq₀, h₁⟩ := exists_supportFn_eq hS hne (r + π)
  refine ⟨q₀, hq₀, ?_⟩
  rw [width] at hw
  rw [u_add_pi, inner_neg_right] at h₁
  linarith

/-! ## The strip lemma -/

/-- **Strip lemma** (first wall): a compact set of width at most one in the direction `u_β(t)`
fits the hallway `L_t(y_S(t))`. -/
theorem subset_hallAt_of_width_be {θ t : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²} (hS : IsCompact S)
    (hne : S.Nonempty) (hw : width S (be t) ≤ 1) : S ⊆ hallAt θ t (outerC θ S t) := by
  intro p hp
  rw [mem_hallAt_iff_sub, inner_sub_left, inner_sub_left, inner_outerC_u_al hθ,
    inner_outerC_u_be hθ]
  have h1 := le_supportFn hS hp (al θ t)
  have h2 := le_supportFn hS hp (be t)
  have h3 := sub_le_of_width_le hS hne hw hp
  exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩

/-- **Strip lemma** (second wall): a compact set of width at most one in the direction
`u_α(t)` fits the hallway `L_t(y_S(t))`. -/
theorem subset_hallAt_of_width_al {θ t : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²} (hS : IsCompact S)
    (hne : S.Nonempty) (hw : width S (al θ t) ≤ 1) : S ⊆ hallAt θ t (outerC θ S t) := by
  intro p hp
  rw [mem_hallAt_iff_sub, inner_sub_left, inner_sub_left, inner_outerC_u_al hθ,
    inner_outerC_u_be hθ]
  have h1 := le_supportFn hS hp (al θ t)
  have h2 := le_supportFn hS hp (be t)
  have h3 := sub_le_of_width_le hS hne hw hp
  exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩

/-! ## Lemma 3.3.2 -/

/-- A maximal one-sided extension: if `f` is continuous with `f 0 ≤ 1` and `0 ≤ L`, there is
`d ∈ [0, L]` with `f ≤ 1` on `[0, d]` and `f d = 1` unless `d = L`. -/
theorem exists_max_ext {f : ℝ → ℝ} (hf : Continuous f) {L : ℝ} (hL : 0 ≤ L) (h0 : f 0 ≤ 1) :
    ∃ d ∈ Icc 0 L, (∀ t ∈ Icc 0 d, f t ≤ 1) ∧ (d < L → f d = 1) := by
  set B := {t ∈ Icc 0 L | 1 < f t} with hB
  rcases B.eq_empty_or_nonempty with hBe | hBn
  · refine ⟨L, ⟨hL, le_rfl⟩, fun t ht => ?_, fun h => absurd h (lt_irrefl _)⟩
    by_contra hc
    have : t ∈ B := ⟨ht, lt_of_not_ge hc⟩
    rw [hBe] at this
    exact this
  have hbdd : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
  set d := sInf B with hd
  have hd0 : 0 ≤ d := le_csInf hBn fun t ht => ht.1.1
  have hdL : d ≤ L := by
    obtain ⟨t, ht⟩ := hBn
    exact (csInf_le hbdd ht).trans ht.1.2
  have hbelow : ∀ t ∈ Ico 0 d, f t ≤ 1 := by
    intro t ht
    by_contra hc
    have : t ∈ B := ⟨⟨ht.1, ht.2.le.trans hdL⟩, lt_of_not_ge hc⟩
    exact absurd (csInf_le hbdd this) (not_le.2 ht.2)
  have hclosed : IsClosed {t | f t ≤ 1} := isClosed_le hf continuous_const
  have hfd_le : f d ≤ 1 := by
    rcases hd0.lt_or_eq with hpos | hzero
    · have hcl : d ∈ closure (Ico 0 d) := by
        rw [closure_Ico hpos.ne]; exact ⟨hd0, le_rfl⟩
      exact (closure_minimal hbelow hclosed) hcl
    · rw [← hzero]; exact h0
  have hfd_ge : 1 ≤ f d := by
    have hcl : d ∈ closure B := csInf_mem_closure hBn hbdd
    have hsub : B ⊆ {t | 1 ≤ f t} := fun t ht => ht.2.le
    exact (closure_minimal hsub (isClosed_le continuous_const hf)) hcl
  refine ⟨d, ⟨hd0, hdL⟩, fun t ht => ?_, fun _ => le_antisymm hfd_le hfd_ge⟩
  rcases ht.2.lt_or_eq with hlt | heq
  · exact hbelow t ⟨ht.1, hlt⟩
  · rw [heq]; exact hfd_le

/-- **Lemma 3.3.2** (extending at both ends), for the width conditions. -/
theorem lem332_widths {w₀ w₁ : ℝ → ℝ} (h₀ : Continuous w₀) (h₁ : Continuous w₁) {a b L : ℝ}
    (hL : b - a ≤ L) (hw₀ : w₀ b ≤ 1) (hw₁ : w₁ a ≤ 1) :
    ∃ d₀ d₁ : ℝ, 0 ≤ d₀ ∧ 0 ≤ d₁ ∧ b - a + d₀ + d₁ ≤ L ∧
      (∀ t ∈ Icc b (b + d₀), w₀ t ≤ 1) ∧ (∀ t ∈ Icc (a - d₁) a, w₁ t ≤ 1) ∧
      (b - a + d₀ + d₁ = L ∨ (w₀ (b + d₀) = 1 ∧ w₁ (a - d₁) = 1)) := by
  obtain ⟨d₀, ⟨hd₀0, hd₀L⟩, hd₀, hd₀'⟩ := exists_max_ext (f := fun t => w₀ (b + t))
    (h₀.comp (continuous_const.add continuous_id)) (L := L - (b - a)) (by linarith)
    (by simpa using hw₀)
  obtain ⟨d₁, ⟨hd₁0, hd₁L⟩, hd₁, hd₁'⟩ := exists_max_ext (f := fun t => w₁ (a - t))
    (h₁.comp (continuous_const.sub continuous_id)) (L := L - (b - a) - d₀) (by linarith)
    (by simpa using hw₁)
  refine ⟨d₀, d₁, hd₀0, hd₁0, by linarith, fun t ht => ?_, fun t ht => ?_, ?_⟩
  · have := hd₀ (t - b) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa using this
  · have := hd₁ (a - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using this
  · by_cases hT : b - a + d₀ + d₁ = L
    · exact Or.inl hT
    · right
      have h0lt : d₀ < L - (b - a) := by
        rcases hd₀L.lt_or_eq with h | h
        · exact h
        · exfalso; apply hT; have : d₁ = 0 := by linarith
          rw [this]; linarith
      have h1lt : d₁ < L - (b - a) - d₀ := by
        rcases hd₁L.lt_or_eq with h | h
        · exact h
        · exact absurd (by linarith) hT
      exact ⟨hd₀' h0lt, hd₁' h1lt⟩

end AngledSofa.Obtuse
