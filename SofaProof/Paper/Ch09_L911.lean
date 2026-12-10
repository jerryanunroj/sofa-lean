import Mathlib

/-!
# Lemma 9.1.1: maxima of concave quadratic functionals

Section 9.1 identifies a convex body with its support function in `C(S¹)`. A family closed
under Minkowski combinations `(1 − λ)K + λL` is a *convex domain*; a functional is *quadratic*
if its restriction to each segment is a polynomial of degree at most two; and
`Df(x; y)` is the right derivative of `f((1 − λ)x + λy)` at `λ = 0`.

**Lemma 9.1.1.** A concave quadratic `f` attains its maximum at `x` if and only if
`Df(x; y) ≤ 0` for every `y` in its domain.

## Formalization

The convex domain is a convex set `D` in a real vector space `E` (for convex bodies,
`E = C(S¹)` and `D` the set of support functions of the family; under the identification of
Section 9.1 Minkowski combinations are the linear combinations `(1 − λ)x + λy`). The functional
`f : E → ℝ` is concave on `D` (`ConcaveOn ℝ D f`) and quadratic on segments
(`Lemma911Quadratic`: for all `x, y ∈ D` there are `A, B, C` with
`f((1 − λ)x + λy) = A + Bλ + Cλ²` for `λ ∈ [0, 1]`). The right derivative is
`derivWithin (λ ↦ f((1 − λ)x + λy)) [0, ∞) 0` (`lemma911D`); for a quadratic `f` it exists and
equals the linear coefficient `B` (`lemma911D_eq`).

## Proof (as printed)

The derivative at a maximum is nonpositive in every feasible direction. Conversely, concavity
on the segment from `x` to `y` gives `f(y) − f(x) ≤ Df(x; y)` (`lemma911_sub_le`).
-/

noncomputable section

namespace AngledSofa.Paper

open Set Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A functional is quadratic on `D` if its restriction to each segment of `D` is a polynomial of
degree at most two (Section 9.1). -/
def Lemma911Quadratic (D : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∃ A B C : ℝ, ∀ l ∈ Icc (0 : ℝ) 1,
    f ((1 - l) • x + l • y) = A + B * l + C * l ^ 2

/-- `Df(x; y)`: the right derivative of `λ ↦ f((1 − λ)x + λy)` at `λ = 0` (Section 9.1). -/
def lemma911D (f : E → ℝ) (x y : E) : ℝ :=
  derivWithin (fun l : ℝ => f ((1 - l) • x + l • y)) (Ici 0) 0

/-- For a quadratic restriction `A + Bλ + Cλ²` on `[0, 1]`, the right derivative at `0` is `B`. -/
theorem lemma911_hasDerivWithinAt {f : E → ℝ} {x y : E} {A B C : ℝ}
    (h : ∀ l ∈ Icc (0 : ℝ) 1, f ((1 - l) • x + l • y) = A + B * l + C * l ^ 2) :
    HasDerivWithinAt (fun l : ℝ => f ((1 - l) • x + l • y)) B (Ici 0) 0 := by
  have hp : HasDerivAt (fun l : ℝ => A + B * l + C * l ^ 2) B 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul B).const_add A |>.add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul C)
    refine this.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun l => ?_)
    · simp
    · simp
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simpa using h 0 ⟨le_rfl, zero_le_one⟩)
  have : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] 0 := Icc_mem_nhdsGE zero_lt_one
  filter_upwards [this] with l hl
  exact h l hl

theorem lemma911D_eq {f : E → ℝ} {x y : E} {A B C : ℝ}
    (h : ∀ l ∈ Icc (0 : ℝ) 1, f ((1 - l) • x + l • y) = A + B * l + C * l ^ 2) :
    lemma911D f x y = B :=
  (lemma911_hasDerivWithinAt h).derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Concavity on the segment: `f(y) − f(x) ≤ Df(x; y)` for a concave quadratic `f`. -/
theorem lemma911_sub_le {D : Set E} {f : E → ℝ} (hconc : ConcaveOn ℝ D f)
    (hq : Lemma911Quadratic D f) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    f y - f x ≤ lemma911D f x y := by
  obtain ⟨A, B, C, h⟩ := hq x hx y hy
  rw [lemma911D_eq h]
  have h0 := h 0 ⟨le_rfl, zero_le_one⟩
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  have hm := h (1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [sub_zero, one_smul, zero_smul, add_zero, mul_zero, zero_add, sub_self, one_pow,
    mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0 h1
  have hc := hconc.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    norm_num
  rw [e] at hm
  simp only [smul_eq_mul] at hc
  rw [hm, h0, h1] at hc
  rw [h0, h1]
  nlinarith

/-- **Lemma 9.1.1.** A concave quadratic `f` on a convex domain `D` attains its maximum over `D`
at `x ∈ D` if and only if `Df(x; y) ≤ 0` for every `y ∈ D`. -/
theorem lemma911 {D : Set E} (hD : Convex ℝ D) {f : E → ℝ} (hconc : ConcaveOn ℝ D f)
    (hq : Lemma911Quadratic D f) {x : E} (hx : x ∈ D) :
    IsMaxOn f D x ↔ ∀ y ∈ D, lemma911D f x y ≤ 0 := by
  constructor
  · intro hmax y hy
    obtain ⟨A, B, C, h⟩ := hq x hx y hy
    rw [lemma911D_eq h]
    -- `B λ + C λ² ≤ 0` on `(0, 1]`, hence `B ≤ 0`
    have hle : ∀ l ∈ Ioc (0 : ℝ) 1, B + C * l ≤ 0 := by
      intro l hl
      have hmem : (1 - l) • x + l • y ∈ D :=
        hD hx hy (by linarith [hl.2]) hl.1.le (by ring)
      have h1 := hmax hmem
      simp only [mem_ofPred_eq] at h1
      have h0 := h 0 ⟨le_rfl, zero_le_one⟩
      simp only [sub_zero, one_smul, zero_smul, add_zero, mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h0
      rw [h l (Ioc_subset_Icc_self hl), h0] at h1
      have : l * (B + C * l) ≤ 0 := by nlinarith
      by_contra hcon
      push Not at hcon
      nlinarith [mul_pos hl.1 hcon]
    have ht : Tendsto (fun l : ℝ => B + C * l) (𝓝[>] 0) (𝓝 (B + C * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [mul_zero, add_zero] at ht
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with l hl
    exact hle l ⟨hl.1, hl.2.le⟩
  · intro hD' y hy
    have := lemma911_sub_le hconc hq hx hy
    have := hD' y hy
    simp only [mem_ofPred_eq]
    linarith

end AngledSofa.Paper
