import SofaProof.Acute.Hallway
import SofaStatement.Normalization

/-!
# Part III: relaxed classes (Definition 3.1.2) and congruences

This is the first module of the obtuse upper-bound development (`docs/PART3_PLAN.md`, §2.1).
The hallway turned by `t` with outer corner `y` is `Acute.hallAt θ t y`, whose outer normals are
`u (al θ t) = (sin (θ − t), cos (θ − t))` and `u (be t) = (−sin t, cos t)`. It is defined for
every real `t`, so negative times (pattern II) are allowed. The strip is `P = Sofa.Hstrip =
{0 ≤ y ≤ 1}`, the frame of the specification's `firstArm`.

## Main definitions (Definition 3.1.2)

* `relaxed θ Θ = S(Θ)`: compact sets `S ⊆ P` such that every `t ∈ Θ` has some `y` with
  `S ⊆ L_t(y)`. The translations are chosen independently.
* `classI θ = S_I = S([0, θ])`, `classII θ = S_II = S([θ − π, 0])`.
* `exitStrip θ ω h = {h − 1 ≤ p · u_α(ω) ≤ h}` and `classOmega θ ω = S_ω`: the sets of
  `S([min(0, ω), max(0, ω)])` that lie in some exit strip.
* `muI θ = µ*_I`, `muII θ = µ*_II`: the area suprema.

## Main statements

* `volume_image_E2`: isometries of the plane preserve Lebesgue measure.
* `translateE2 v`: the translation by `v` as an element of `E(2)`.
* `width_le_one_iff`, `one_lt_width_iff`: widths (`Sofa.width`) through pairs of points.
* `lem342_width`: Lemma 3.4.2 in the width form used by Theorem 21.2.1. If an isometry
  carries a compact set `S` with unit widths in the vertical direction and in the direction
  `u r₀` onto a set whose width exceeds one in every non-vertical direction, then
  `r₀ − π/2 ∈ πℤ`. Reflections are allowed.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal unitInterval

/-! ## Definition 3.1.2 -/

/-- The relaxed class `S(Θ)` (Definition 3.1.2). -/
def relaxed (θ : ℝ) (Θ : Set ℝ) : Set (Set ℝ²) :=
  {S | IsCompact S ∧ S ⊆ Hstrip ∧ ∀ t ∈ Θ, ∃ y, S ⊆ hallAt θ t y}

/-- `S_I = S([0, θ])` (Definition 3.1.2). -/
def classI (θ : ℝ) : Set (Set ℝ²) := relaxed θ (Icc 0 θ)

/-- `S_II = S([θ − π, 0])` (Definition 3.1.2). -/
def classII (θ : ℝ) : Set (Set ℝ²) := relaxed θ (Icc (θ - π) 0)

/-- The exit strip `{h − 1 ≤ p · u_α(ω) ≤ h}` (Definition 3.1.2). -/
def exitStrip (θ ω h : ℝ) : Set ℝ² :=
  {p | h - 1 ≤ ⟪p, u (al θ ω)⟫ ∧ ⟪p, u (al θ ω)⟫ ≤ h}

/-- `S_ω`, for `θ − π < ω < θ` (Definition 3.1.2): sets of
`S([min(0, ω), max(0, ω)])` lying in an exit strip. -/
def classOmega (θ ω : ℝ) : Set (Set ℝ²) :=
  {S | S ∈ relaxed θ (uIcc 0 ω) ∧ ∃ h, S ⊆ exitStrip θ ω h}

/-- `µ*_I(θ)`, the area supremum of `S_I` (Definition 3.1.2). -/
def muI (θ : ℝ) : ℝ≥0∞ := ⨆ S ∈ classI θ, volume S

/-- `µ*_II(θ)`, the area supremum of `S_II` (Definition 3.1.2). -/
def muII (θ : ℝ) : ℝ≥0∞ := ⨆ S ∈ classII θ, volume S

variable {θ : ℝ}

theorem volume_le_muI {S : Set ℝ²} (hS : S ∈ classI θ) : volume S ≤ muI θ :=
  le_iSup₂ (f := fun S (_ : S ∈ classI θ) => volume S) S hS

theorem volume_le_muII {S : Set ℝ²} (hS : S ∈ classII θ) : volume S ≤ muII θ :=
  le_iSup₂ (f := fun S (_ : S ∈ classII θ) => volume S) S hS

theorem relaxed_mono {Θ Θ' : Set ℝ} (h : Θ' ⊆ Θ) : relaxed θ Θ ⊆ relaxed θ Θ' :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun t ht => h3 t (h ht)⟩

theorem translate_mem_hallAt {S : Set ℝ²} {t : ℝ} {y : ℝ²} (h : S ⊆ hallAt θ t y) (v : ℝ²) :
    (· + v) '' S ⊆ hallAt θ t (y + v) := by
  rintro _ ⟨p, hp, rfl⟩
  have := h hp
  rw [mem_hallAt_iff_sub] at this ⊢
  simpa only [add_sub_add_right_eq_sub] using this

/-! ## Isometries -/

/-- An isometry of the plane is a linear isometry followed by a translation. -/
theorem E2_apply (g : E(2)) (x : ℝ²) : g x = g.linearIsometryEquiv x + g 0 := by
  have := g.map_vadd 0 x
  simpa using this

theorem E2_sub (g : E(2)) (x y : ℝ²) : g x - g y = g.linearIsometryEquiv (x - y) := by
  rw [E2_apply g x, E2_apply g y, map_sub]; abel

/-- Isometries of the plane preserve Lebesgue measure. -/
theorem volume_image_E2 (g : E(2)) (X : Set ℝ²) : volume (g '' X) = volume X := by
  set L := g.linearIsometryEquiv
  have himg : g '' X = (· + g 0) '' (L '' X) := by
    rw [image_image]; exact image_congr fun x _ => E2_apply g x
  rw [himg, volume_translate]
  have hmp := LinearIsometryEquiv.measurePreserving L
  have : L '' X = L.toHomeomorph.toMeasurableEquiv.symm ⁻¹' X := by
    ext z; simp [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hz; exact ⟨L.symm z, hz, by simp⟩
  rw [this]
  have hmp' : MeasurePreserving L.toHomeomorph.toMeasurableEquiv.symm volume volume := by
    have h1 : MeasurePreserving L.toHomeomorph.toMeasurableEquiv volume volume := hmp
    exact h1.symm _
  exact hmp'.measure_preimage_equiv X

/-- The translation by `v` as an isometry. -/
def translateE2 (v : ℝ²) : E(2) := AffineIsometryEquiv.vaddConst ℝ v

@[simp] theorem translateE2_apply (v x : ℝ²) : translateE2 v x = x + v := rfl

theorem image_translateE2 (v : ℝ²) (X : Set ℝ²) :
    translateE2 v '' X = (· + v) '' X := rfl

/-- If `s = g '' X` then `X = g⁻¹ '' s`. -/
theorem eq_image_symm {g : E(2)} {s X : Set ℝ²} (h : s = g '' X) : X = g.symm '' s := by
  rw [h, image_image]; simp

/-! ## Widths -/

theorem width_le_one_iff {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) (r : ℝ) :
    width S r ≤ 1 ↔ ∀ p ∈ S, ∀ q ∈ S, ⟪p - q, u r⟫ ≤ 1 := by
  obtain ⟨p₀, hp₀, h₀⟩ := exists_supportFn_eq hS hne r
  obtain ⟨q₀, hq₀, h₁⟩ := exists_supportFn_eq hS hne (r + π)
  have hw : width S r = ⟪p₀ - q₀, u r⟫ := by
    rw [width, ← h₀, ← h₁, u_add_pi, inner_neg_right, inner_sub_left]; ring
  constructor
  · intro h p hp q hq
    have h2 := le_supportFn hS hp r
    have h3 := le_supportFn hS hq (r + π)
    rw [u_add_pi, inner_neg_right] at h3
    rw [inner_sub_left]
    have : supportFn S r + supportFn S (r + π) ≤ 1 := h
    linarith
  · intro h
    rw [hw]; exact h p₀ hp₀ q₀ hq₀

theorem one_lt_width_iff {S : Set ℝ²} (hS : IsCompact S) (hne : S.Nonempty) (r : ℝ) :
    1 < width S r ↔ ∃ p ∈ S, ∃ q ∈ S, 1 < ⟪p - q, u r⟫ := by
  rw [← not_le, width_le_one_iff hS hne]
  simp only [not_forall, not_le, exists_prop]

/-- A unit vector, or its negative, is `u r` with `r ∈ [0, π]`. -/
theorem exists_u_eq_of_norm_eq_one {w : ℝ²} (hw : ‖w‖ = 1) :
    ∃ r ∈ Icc 0 π, w = u r ∨ -w = u r := by
  have hsq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := EuclideanSpace.norm_eq w
    rw [hw, Fin.sum_univ_two] at this
    have h2 := congrArg (· ^ 2) this
    simp only [one_pow, Real.norm_eq_abs, sq_abs] at h2
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  have hb : |w 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (w 1)]
  rcases le_total 0 (w 1) with h1 | h1
  · refine ⟨arccos (w 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, Or.inl ?_⟩
    have hs : sin (arccos (w 0)) = w 1 := by
      rw [sin_arccos, show 1 - w 0 ^ 2 = w 1 ^ 2 by linarith, Real.sqrt_sq h1]
    refine ext_two ?_ ?_
    · simp [cos_arccos (abs_le.1 hb).1 (abs_le.1 hb).2]
    · simp [hs]
  · have hb' : |(-w) 0| ≤ 1 := by simpa using hb
    refine ⟨arccos ((-w) 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, Or.inr ?_⟩
    have hs : sin (arccos ((-w) 0)) = (-w) 1 := by
      rw [sin_arccos, show 1 - (-w) 0 ^ 2 = ((-w) 1) ^ 2 by simp; linarith,
        Real.sqrt_sq (by simp; linarith)]
    refine ext_two ?_ ?_
    · simp only [u_coord_zero]; rw [cos_arccos (abs_le.1 hb').1 (abs_le.1 hb').2]
    · simp only [u_coord_one]; rw [hs]

/-- **Lemma 3.4.2** (width form; reflections allowed). Let `Z` have width `> 1` in every
non-vertical direction and let an isometry `g` carry a nonempty compact `S` onto `Z`. If `S`
has width at most one vertically and in the direction `u r₀`, then `r₀ − π/2 ∈ πℤ`. -/
theorem lem342_width {Z S : Set ℝ²} (g : E(2)) {r₀ : ℝ} (hS : IsCompact S)
    (hne : S.Nonempty) (hZ : ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r)
    (h₁ : width S (π / 2) ≤ 1) (h₂ : width S r₀ ≤ 1) (hg : g '' S = Z) :
    ∃ n : ℤ, r₀ - π / 2 = n * π := by
  set L := g.linearIsometryEquiv
  -- a direction of `S` with width at most one is carried to a vertical direction
  have key : ∀ w : ℝ², ‖w‖ = 1 → (∀ p ∈ S, ∀ q ∈ S, ⟪p - q, w⟫ ≤ 1) → (L w) 0 = 0 := by
    intro w hw hS'
    have hLw : ‖L w‖ = 1 := by rw [L.norm_map, hw]
    have hZ' : ∀ p ∈ Z, ∀ q ∈ Z, ⟪p - q, L w⟫ ≤ 1 := by
      rw [← hg]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
      rw [E2_sub, L.inner_map_map]; exact hS' p hp q hq
    obtain ⟨r, hr, hr'⟩ := exists_u_eq_of_norm_eq_one hLw
    have hrv : r = π / 2 := by
      by_contra hne'
      have hZc : IsCompact Z := hg ▸ hS.image g.continuous
      have hZn : Z.Nonempty := hg ▸ hne.image g
      obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_width_iff hZc hZn r).1 (hZ r hr hne')
      rcases hr' with h | h
      · rw [← h] at hpq; linarith [hZ' p hp q hq]
      · rw [← h, inner_neg_right, ← inner_neg_left, neg_sub] at hpq; linarith [hZ' q hq p hp]
    subst hrv
    rcases hr' with h | h
    · rw [h]; simp
    · have := congrArg (· 0) h; simp at this; linarith
  have hL1 := key (u (π / 2)) (norm_u _) ((width_le_one_iff hS hne _).1 h₁)
  have hL2 := key (u r₀) (norm_u _) ((width_le_one_iff hS hne _).1 h₂)
  -- unit vectors with vanishing first coordinate
  have hsq : ∀ w : ℝ², ‖w‖ = 1 → w 0 = 0 → w 1 ^ 2 = 1 := by
    intro w hw h0
    have := inner_eq w w
    rw [real_inner_self_eq_norm_sq, hw, h0] at this
    nlinarith
  have ha := hsq _ (by rw [L.norm_map, norm_u]) hL1
  have hb := hsq _ (by rw [L.norm_map, norm_u]) hL2
  have hin : ⟪u r₀, u (π / 2)⟫ = (L (u r₀)) 1 * (L (u (π / 2))) 1 := by
    rw [← L.inner_map_map, inner_eq, hL1, hL2]; ring
  have hsin : sin r₀ ^ 2 = 1 := by
    have h' : ⟪u r₀, u (π / 2)⟫ = sin r₀ := by
      rw [inner_eq]; simp [cos_pi_div_two, sin_pi_div_two]
    rw [← h', hin, mul_pow, ha, hb, one_mul]
  have hcos : cos r₀ = 0 := by
    have := sin_sq_add_cos_sq r₀
    nlinarith [sq_nonneg (cos r₀)]
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 hcos
  exact ⟨k, by rw [hk]; ring⟩

end AngledSofa.Obtuse
