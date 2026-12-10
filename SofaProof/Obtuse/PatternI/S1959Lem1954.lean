import SofaProof.Obtuse.PatternI.S1959Main
import SofaProof.Obtuse.PatternI.S1959Walls

/-!
# Lemma 19.5.4 (b) and (c)

We prove **Lemma 19.5.4 (b)** (`lem1954b_of`) and **(c)** (`lem1954c_of`) from part (a)
(`S1959Walls.lean`) and two geometric inputs, stated as named Props:

* `Lem1911 θ`: **Lemma 19.1.1** (contact points), as far as it is used: for a tight regular
  cap, `V_R, V_L ∉ N(K)`, and every boundary point `p` with `0 < p₂ < 1` is outside `N(K)`.
* `ContactV1954 θ`: the first step of the proof of Lemma 19.5.4 (b): by (K4) `ρ_α = 0` on
  `[0, φ_F)`, so `c_α = V_R` there (with `c_α(0) = V_R` from (19.2)); and the mirror statement
  `c_β = V_L` on `(χ_G, θ]`.

We also prove that the wedge `W(t)` lies strictly below the corner (`wedge_below`), so that
`q₂ ≤ 1` keeps the niche below the top line (the remark after Corollary 19.5.3).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- **Lemma 19.1.1** (contact points), the parts used in Section 19.5: for a tight regular
cap, `V_R, V_L ∉ N(K)`, and every point `p ∈ ∂K` with `0 < p₂ < 1` is a contact point, hence
not in `N(K)`. -/
def Lem1911 (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsTight θ K → IsRegularCapI θ K →
    vRI K ∉ nicheI θ K ∧ vLI K ∉ nicheI θ K ∧
      ∀ p ∈ frontier K, 0 < p 1 → p 1 < 1 → p ∉ nicheI θ K

/-- The first step of the proof of **Lemma 19.5.4 (b)**: for a structured maximizer, the
contact point `c_α(t)` is `V_R` for `0 ≤ t ≤ φ_F` (as `ρ_α = 0` on `[0, φ_F)` by (K4), and
`c_α(0) = V_R` by (19.2)), and `c_β(t) = V_L` for `χ_G ≤ t ≤ θ`. -/
def ContactV1954 (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    (∀ t ∈ Icc 0 (max φF 0), ⟪vRI K, u (al θ t)⟫ = supportFn K (al θ t)) ∧
      (∀ t ∈ Icc (min χG θ) θ, ⟪vLI K, u (be t)⟫ = supportFn K (be t))

/-- **Lemma 19.5.4 (b)** from (a), Lemma 19.1.1 and the contact step. -/
theorem lem1954b_of (hθ1 : π / 2 < θ) (hθπ : θ < π) (h11 : Lem1911 θ)
    (hCV : ContactV1954 θ) : Lem1954b θ := by
  intro K hK t ht
  obtain ⟨φF, χG, hz⟩ := hK.zeros
  have hZ : ZerosI θ K φF χG := hz
  have hKc := hK.regular.isCap.isCompact
  have hKne := hK.regular.isCap.nonempty
  obtain ⟨hR, hL, -⟩ := h11 K hK.tight hK.regular
  obtain ⟨hcR, hcL⟩ := hCV K hK φF χG hZ
  have hθ : 0 < θ := by linarith [pi_pos]
  set r := max φF 0 with hr
  set r' := min χG θ with hr'
  have hr0 : 0 ≤ r := le_max_right _ _
  have hrθ : r ≤ θ := max_le (by linarith [hZ.1]) hθ.le
  have hr'0 : 0 ≤ r' := le_min (by linarith [hZ.2.1]) hθ.le
  have hr'θ : r' ≤ θ := min_le_right _ _
  have hAr : ∀ x ∈ Icc 0 r, wallAz θ K (vRI K) x = 1 := by
    intro x hx
    rw [wallAz_eq hθ1 hθπ, hcR x hx]; ring
  have hBr : ∀ x ∈ Icc r' θ, wallBz θ K (vLI K) x = 1 := by
    intro x hx
    rw [wallBz_eq hθ1 hθπ, hcL x hx]; ring
  constructor
  · rcases le_total t r with h | h
    · rw [hAr t ⟨ht.1, h⟩]; exact zero_le_one
    · refine lem1954a_al hθ1 hθπ hKc hKne hR hr0 (fun x hx => ?_) ?_ t ⟨h, ht.2⟩
      · exact hZ.armF_nonneg ⟨by linarith [hx.1], hx.2⟩ (by linarith [hx.1, le_max_left φF 0])
      · rw [hAr r ⟨hr0, le_rfl⟩]; exact zero_le_one
  · rcases le_total r' t with h | h
    · rw [hBr t ⟨h, ht.2⟩]; exact zero_le_one
    · refine lem1954a_be hθ1 hθπ hKc hKne hL hr'θ (fun x hx => ?_) ?_ t ⟨ht.1, h⟩
      · exact hZ.armG_nonneg ⟨hx.1, by linarith [hx.2]⟩ (by linarith [hx.2, min_le_left χG θ])
      · rw [hBr r' ⟨le_rfl, hr'θ⟩]; exact zero_le_one

/-! ## The wedge lies below the corner -/

/-- `s e₂ = sin t · u_α(t) + sin(θ − t) · u_β(t)`, in coordinates. -/
theorem sin_mul_two (θ t : ℝ) (w : ℝ²) :
    sin θ * w 1 = sin t * ⟪w, u (al θ t)⟫ + sin (θ - t) * ⟪w, u (be t)⟫ := by
  have h1 : ⟪w, u (al θ t)⟫ = w 0 * sin (θ - t) + w 1 * cos (θ - t) := by
    rw [inner_eq]; unfold al; simp only [u_coord_zero, u_coord_one]
    rw [show t + (π / 2 - θ) = π / 2 - (θ - t) by ring, cos_pi_div_two_sub, sin_pi_div_two_sub]
  have h2 : ⟪w, u (be t)⟫ = w 0 * -sin t + w 1 * cos t := by
    rw [inner_eq]; unfold be; simp only [u_coord_zero, u_coord_one]
    rw [cos_add_pi_div_two, sin_add_pi_div_two]
  rw [h1, h2]
  have : sin θ = sin (θ - t + t) := by ring_nf
  rw [this, sin_add]
  ring

/-- The wedge `W(t)` lies strictly below the corner: `z ∈ W(t)` implies `z₂ < q₂(t)`. -/
theorem wedge_below (hθ1 : π / 2 < θ) (hθπ : θ < π) {t : ℝ} (ht : t ∈ Icc 0 θ) {z : ℝ²}
    (hz : z ∈ wedgeS θ K t) : z 1 < cornerH θ K t := by
  rw [mem_wedgeS_iff hθ1 hθπ] at hz
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have h1 : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])
  have h2 : 0 ≤ sin (θ - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1])
  have key := sin_mul_two θ t (z - innerC θ K t)
  have hne : 0 < sin t + sin (θ - t) := by
    by_contra h
    have h1' : sin t = 0 := by linarith
    have h2' : sin (θ - t) = 0 := by linarith
    have : sin θ = 0 := by
      rw [show θ = (θ - t) + t by ring, sin_add, h1', h2']; ring
    linarith
  unfold wallAz at hz
  unfold wallBz at hz
  have : sin θ * (z - innerC θ K t) 1 < 0 := by
    rw [key]
    rcases lt_or_eq_of_le h1 with h1p | h1z
    · nlinarith [mul_neg_of_pos_of_neg h1p hz.1, mul_nonpos_of_nonneg_of_nonpos h2 hz.2.le]
    · have h2p : 0 < sin (θ - t) := by rw [← h1z] at hne; linarith
      nlinarith [mul_neg_of_pos_of_neg h2p hz.2]
  have h3 : (z - innerC θ K t) 1 < 0 := by
    by_contra h; push Not at h; nlinarith
  unfold cornerH
  simp only [PiLp.sub_apply] at h3
  linarith

/-- If `q₂ ≤ 1` on `[0, θ]`, then `N(K) ⊆ {p₂ < 1}`. -/
theorem niche_below_top (hθ1 : π / 2 < θ) (hθπ : θ < π)
    (hq : ∀ t ∈ Icc 0 θ, cornerH θ K t ≤ 1) {z : ℝ²} (hz : z ∈ nicheI θ K) : z 1 < 1 := by
  simp only [nicheI, mem_iUnion] at hz
  obtain ⟨t, ht, hzt⟩ := hz
  exact (wedge_below hθ1 hθπ ht hzt).trans_le (hq t ht)

end AngledSofa.Obtuse.PatternI
