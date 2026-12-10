import SofaProof.Acute.RotationHammersley
import SofaProof.Acute.Interfaces2

/-!
# Remark 9.4.8: a cap with the injectivity condition whose niche leaves the strip

Remark 9.4.8 (Comparison with Baek) observes that the definition of `K^i_θ` (Definition 9.4.1)
does not impose `N(K) ⊆ K`, and gives an example: the cap in the proof of Lemma 5.6.1 at
`θ = π/2`, with `r > 1`, has area `2r + π/2` and a niche of height `r`. Both outer arcs have unit
radius and `q(t) = r u_{2t}`, so the cap satisfies the injectivity condition even though its
niche leaves the strip. In that example the inner `α`-lines all pass through `(r, 0)`, and
reflection gives the corresponding statement for the `β`-lines through `(−r, 0)`.

Here `K = hamCap (π/2) r` is the cap of the proof of Lemma 5.6.1
(`SofaProof/Acute/RotationHammersley.lean`): `K = P ∩ ⋂_{φ ∈ [0, π]} H(φ, 1 + r |cos φ|)`.
We prove, for `θ = π/2`:

* `supportFn_eq`: `h_K(φ) = 1 + r |cos φ|` for `φ ∈ [0, π]`;
* `vtx_right`, `vtx_left`: the contact points are `(r, 0) + u_φ` for `φ ∈ (0, π/2)` and
  `(−r, 0) + u_φ` for `φ ∈ (π/2, π)` (both outer arcs have unit radius);
* `innerC_eq`: `q_K(t) = r u_{2t}` on `[0, π/2]`;
* `inner_alpha_line`, `inner_beta_line`: the inner `α`-lines pass through `(r, 0)` and the
  inner `β`-lines through `(−r, 0)`;
* `injCond`: for `r > 0`, `K` satisfies the injectivity condition (I1), (I2) of
  Definition 9.4.1; `isInjCapθ`: for `r > 1` and every cut `0 < φ ≤ π/4`, `K ∈ K^i_{π/2}`
  (including the width condition (W));
* `volume_eq`: `|K| = 2r + π/2`;
* `niche_height`: every point of `N(K)` has height `< r`, and `(0, y) ∈ N(K)` for `0 ≤ y < r`
  (the niche has height `r`);
* `remark948`: for `r > 1` and `0 < φ ≤ π/4`, `K ∈ K^i_{π/2}`, `|K| = 2r + π/2`, and
  `N(K) ⊄ K` (the niche leaves the strip).
-/

noncomputable section

namespace AngledSofa.Paper.R948

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace

variable {r : ℝ}

theorem al_half (t : ℝ) : al (π / 2) t = t := by simp [al]

theorem mem_iff {p : ℝ²} :
    p ∈ hamCap (π / 2) r ↔ (0 ≤ p 1 ∧ p 1 ≤ 1) ∧ ∀ t ∈ Icc 0 (π / 2),
      p 0 * cos t + p 1 * sin t ≤ 1 + r * cos t ∧
      -(p 0 * sin t) + p 1 * cos t ≤ 1 + r * sin t := by
  rw [mem_hamCap_iff (by linarith [pi_pos])]
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub]

/-- The contact point `(r + cos ψ, sin ψ)` on the right unit arc. -/
def ptA (r ψ : ℝ) : ℝ² := !₂[r + cos ψ, sin ψ]

/-- The contact point `(−r + cos ψ, sin ψ)` on the left unit arc. -/
def ptB (r ψ : ℝ) : ℝ² := !₂[-r + cos ψ, sin ψ]

theorem ptA_mem (hr : 0 ≤ r) {ψ : ℝ} (hψ : ψ ∈ Icc 0 (π / 2)) : ptA r ψ ∈ hamCap (π / 2) r := by
  rw [mem_iff]
  simp only [ptA, vec_coord_zero, vec_coord_one]
  have hs0 : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, pi_pos])
  refine ⟨⟨hs0, sin_le_one ψ⟩, fun t ht => ⟨?_, ?_⟩⟩
  · have h := cos_le_one (ψ - t)
    rw [cos_sub] at h
    nlinarith
  · have h := sin_le_one (ψ - t)
    rw [sin_sub] at h
    have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos])
    nlinarith

theorem ptB_mem (hr : 0 ≤ r) {ψ : ℝ} (hψ : ψ ∈ Icc (π / 2) π) : ptB r ψ ∈ hamCap (π / 2) r := by
  rw [mem_iff]
  simp only [ptB, vec_coord_zero, vec_coord_one]
  have hs0 : 0 ≤ sin ψ := sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1, pi_pos]) hψ.2
  refine ⟨⟨hs0, sin_le_one ψ⟩, fun t ht => ⟨?_, ?_⟩⟩
  · have h := cos_le_one (ψ - t)
    rw [cos_sub] at h
    have hct : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩
    nlinarith
  · have h := sin_le_one (ψ - t)
    rw [sin_sub] at h
    nlinarith

theorem isCompact_K : IsCompact (hamCap (π / 2) r) :=
  isCompact_hamCap (by linarith [pi_pos]) le_rfl

theorem nonempty_K (hr : 0 ≤ r) : (hamCap (π / 2) r).Nonempty :=
  ⟨_, pt_zero_one_mem_hamCap le_rfl hr⟩

theorem mem_capJ {ψ : ℝ} (hψ : ψ ∈ Icc 0 π) : ψ ∈ capJ (π / 2) (π / 2) := by
  rcases le_or_gt ψ (π / 2) with h | h
  · exact Or.inl ⟨ψ, ⟨hψ.1, h⟩, al_half ψ⟩
  · exact Or.inr ⟨ψ - π / 2, ⟨by linarith, by linarith [hψ.2]⟩, by simp [be]⟩

/-- `h_K(φ) = 1 + r |cos φ|` on `[0, π]`. -/
theorem supportFn_eq (hr : 0 ≤ r) {ψ : ℝ} (hψ : ψ ∈ Icc 0 π) :
    supportFn (hamCap (π / 2) r) ψ = 1 + r * |cos ψ| := by
  refine le_antisymm ((supportFn_le_iff isCompact_K (nonempty_K hr) ψ _).2 fun q hq => ?_) ?_
  · exact mem_iInter₂.1 hq.2 ψ (mem_capJ hψ)
  · rcases le_or_gt ψ (π / 2) with h | h
    · have := le_supportFn isCompact_K (ptA_mem hr ⟨hψ.1, h⟩) ψ
      rw [inner_eq] at this
      simp only [ptA, vec_coord_zero, vec_coord_one, u_coord_zero, u_coord_one] at this
      rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, pi_pos], h⟩)]
      nlinarith [sin_sq_add_cos_sq ψ]
    · have := le_supportFn isCompact_K (ptB_mem hr ⟨h.le, hψ.2⟩) ψ
      rw [inner_eq] at this
      simp only [ptB, vec_coord_zero, vec_coord_one, u_coord_zero, u_coord_one] at this
      rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith [hψ.2]))]
      nlinarith [sin_sq_add_cos_sq ψ]

theorem supportFn_al (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    supportFn (hamCap (π / 2) r) (al (π / 2) t) = 1 + r * cos t := by
  rw [al_half, supportFn_eq hr ⟨ht.1, by linarith [ht.2, pi_pos]⟩,
    abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩)]

theorem supportFn_be (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    supportFn (hamCap (π / 2) r) (be t) = 1 + r * sin t := by
  rw [be, supportFn_eq hr ⟨by linarith [ht.1, pi_pos], by linarith [ht.2]⟩, cos_add_pi_div_two,
    abs_neg, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, pi_pos]))]

/-- The outer corner: `y_K(t) = (1 + r cos t) u_t + (1 + r sin t) v_t`. -/
theorem outerC_eq (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    outerC (π / 2) (hamCap (π / 2) r) t = (1 + r * cos t) • u t + (1 + r * sin t) • v t := by
  rw [outerC, supportFn_al hr ht, supportFn_be hr ht, sin_pi_div_two, inv_one, one_smul,
    al_half, be, v_add_pi_div_two]
  module

/-- **Remark 9.4.8**: `q(t) = r u_{2t}` on `[0, π/2]`. -/
theorem innerC_eq (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    innerC (π / 2) (hamCap (π / 2) r) t = r • u (2 * t) := by
  rw [innerC, outerC_eq hr ht, wθ, cos_pi_div_two, add_zero, inv_one, one_smul, al_half, be,
    u_add_pi_div_two]
  ext i
  fin_cases i <;> simp [u, v, cos_two_mul, sin_two_mul] <;> nlinarith [sin_sq_add_cos_sq t]

/-- **Remark 9.4.8**: the inner `α`-lines `{p · u_α = a − 1}` all pass through `(r, 0)`. -/
theorem inner_alpha_line (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    ⟪(!₂[r, 0] : ℝ²), u (al (π / 2) t)⟫ = supportFn (hamCap (π / 2) r) (al (π / 2) t) - 1 := by
  rw [supportFn_al hr ht, al_half, inner_eq]; simp

/-- **Remark 9.4.8** (reflection): the inner `β`-lines all pass through `(−r, 0)`. -/
theorem inner_beta_line (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    ⟪(!₂[-r, 0] : ℝ²), u (be t)⟫ = supportFn (hamCap (π / 2) r) (be t) - 1 := by
  rw [supportFn_be hr ht, inner_u_be]; simp

/-! ## One-sided derivatives of the support function and the contact points -/

theorem hasDerivWithinAt_right_Ioi (hr : 0 ≤ r) {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ < π / 2) :
    HasDerivWithinAt (supportFn (hamCap (π / 2) r)) (-(r * sin ψ)) (Ioi ψ) ψ := by
  have hd : HasDerivAt (fun φ => 1 + r * cos φ) (-(r * sin ψ)) ψ := by
    simpa using ((hasDerivAt_cos ψ).const_mul r).const_add 1
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT h1] with s hs
    rw [supportFn_eq hr ⟨by linarith [hs.1], by linarith [hs.2, pi_pos]⟩,
      abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, pi_pos], hs.2.le⟩)]
  · rw [supportFn_eq hr ⟨h0, by linarith [pi_pos]⟩,
      abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1.le⟩)]

theorem hasDerivWithinAt_right_Iio (hr : 0 ≤ r) {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ ≤ π / 2) :
    HasDerivWithinAt (supportFn (hamCap (π / 2) r)) (-(r * sin ψ)) (Iio ψ) ψ := by
  have hd : HasDerivAt (fun φ => 1 + r * cos φ) (-(r * sin ψ)) ψ := by
    simpa using ((hasDerivAt_cos ψ).const_mul r).const_add 1
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT h0] with s hs
    rw [supportFn_eq hr ⟨hs.1.le, by linarith [hs.2, pi_pos]⟩,
      abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hs.1, pi_pos], by linarith [hs.2]⟩)]
  · rw [supportFn_eq hr ⟨h0.le, by linarith [pi_pos]⟩,
      abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1⟩)]

theorem hasDerivWithinAt_left_Ioi (hr : 0 ≤ r) {ψ : ℝ} (h0 : π / 2 ≤ ψ) (h1 : ψ < π) :
    HasDerivWithinAt (supportFn (hamCap (π / 2) r)) (r * sin ψ) (Ioi ψ) ψ := by
  have hd : HasDerivAt (fun φ => 1 - r * cos φ) (r * sin ψ) ψ := by
    simpa using ((hasDerivAt_cos ψ).const_mul r).const_sub 1
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT h1] with s hs
    rw [supportFn_eq hr ⟨by linarith [hs.1, pi_pos], hs.2.le⟩,
      abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1])
        (by linarith [hs.2, pi_pos]))]
    ring
  · rw [supportFn_eq hr ⟨by linarith [pi_pos], h1.le⟩,
      abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h0 (by linarith [pi_pos]))]
    ring

theorem hasDerivWithinAt_left_Iio (hr : 0 ≤ r) {ψ : ℝ} (h0 : π / 2 < ψ) (h1 : ψ ≤ π) :
    HasDerivWithinAt (supportFn (hamCap (π / 2) r)) (r * sin ψ) (Iio ψ) ψ := by
  have hd : HasDerivAt (fun φ => 1 - r * cos φ) (r * sin ψ) ψ := by
    simpa using ((hasDerivAt_cos ψ).const_mul r).const_sub 1
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT h0] with s hs
    rw [supportFn_eq hr ⟨by linarith [hs.1, pi_pos], by linarith [hs.2]⟩,
      abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hs.1.le (by linarith [hs.2, pi_pos]))]
    ring
  · rw [supportFn_eq hr ⟨by linarith [pi_pos], h1⟩,
      abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h0.le (by linarith [pi_pos]))]
    ring

theorem edgeMax_right (hr : 0 ≤ r) {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ < π / 2) :
    edgeMax (hamCap (π / 2) r) ψ = -(r * sin ψ) :=
  (uniqueDiffWithinAt_Ioi ψ).eq_deriv _
    (hasDerivWithinAt_supportFn_Ioi isCompact_K (nonempty_K hr) ψ)
    (hasDerivWithinAt_right_Ioi hr h0 h1)

theorem edgeMin_right (hr : 0 ≤ r) {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ ≤ π / 2) :
    edgeMin (hamCap (π / 2) r) ψ = -(r * sin ψ) :=
  (uniqueDiffWithinAt_Iio ψ).eq_deriv _
    (hasDerivWithinAt_supportFn_Iio isCompact_K (nonempty_K hr) ψ)
    (hasDerivWithinAt_right_Iio hr h0 h1)

theorem edgeMax_left (hr : 0 ≤ r) {ψ : ℝ} (h0 : π / 2 ≤ ψ) (h1 : ψ < π) :
    edgeMax (hamCap (π / 2) r) ψ = r * sin ψ :=
  (uniqueDiffWithinAt_Ioi ψ).eq_deriv _
    (hasDerivWithinAt_supportFn_Ioi isCompact_K (nonempty_K hr) ψ)
    (hasDerivWithinAt_left_Ioi hr h0 h1)

theorem edgeMin_left (hr : 0 ≤ r) {ψ : ℝ} (h0 : π / 2 < ψ) (h1 : ψ ≤ π) :
    edgeMin (hamCap (π / 2) r) ψ = r * sin ψ :=
  (uniqueDiffWithinAt_Iio ψ).eq_deriv _
    (hasDerivWithinAt_supportFn_Iio isCompact_K (nonempty_K hr) ψ)
    (hasDerivWithinAt_left_Iio hr h0 h1)

/-- **Remark 9.4.8** (the right outer arc has unit radius): for `φ ∈ (0, π/2)` the face of `K`
with normal `u_φ` is the single point `(r, 0) + u_φ`. -/
theorem vtx_right (hr : 0 ≤ r) {ψ : ℝ} (h0 : 0 < ψ) (h1 : ψ < π / 2) :
    vtxP (hamCap (π / 2) r) ψ = !₂[r, 0] + u ψ ∧ vtxM (hamCap (π / 2) r) ψ = !₂[r, 0] + u ψ := by
  have hs := supportFn_eq hr ⟨h0.le, by linarith [pi_pos]⟩
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], h1.le⟩)] at hs
  rw [vtxP, vtxM, edgeMax_right hr h0.le h1, edgeMin_right hr h0 h1.le, hs]
  constructor <;>
  · ext i
    fin_cases i <;> simp [u, v] <;> nlinarith [sin_sq_add_cos_sq ψ]

/-- **Remark 9.4.8** (the left outer arc has unit radius): for `φ ∈ (π/2, π)` the face of `K`
with normal `u_φ` is the single point `(−r, 0) + u_φ`. -/
theorem vtx_left (hr : 0 ≤ r) {ψ : ℝ} (h0 : π / 2 < ψ) (h1 : ψ < π) :
    vtxP (hamCap (π / 2) r) ψ = !₂[-r, 0] + u ψ ∧
      vtxM (hamCap (π / 2) r) ψ = !₂[-r, 0] + u ψ := by
  have hs := supportFn_eq hr ⟨by linarith [pi_pos], h1.le⟩
  rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h0.le (by linarith [pi_pos]))] at hs
  rw [vtxP, vtxM, edgeMax_left hr h0.le h1, edgeMin_left hr h0 h1.le, hs]
  constructor <;>
  · ext i
    fin_cases i <;> simp [u, v] <;> nlinarith [sin_sq_add_cos_sq ψ]

/-! ## The injectivity condition -/

theorem edgeLength_zero (hr : 0 ≤ r) {ψ : ℝ}
    (hψ : ψ ∈ Ico (al (π / 2) 0) (π / 2) ∪ Ioc (π / 2) (be (π / 2))) :
    edgeLength (hamCap (π / 2) r) ψ = 0 := by
  have hK := isCompact_K (r := r)
  have hne := nonempty_K hr
  refine le_antisymm ?_ (edgeLength_nonneg hK hne ψ)
  rw [edgeLength, sub_nonpos]
  rw [al_half] at hψ
  simp only [be] at hψ
  rcases hψ with hψ | hψ
  · rw [edgeMax_right hr hψ.1 hψ.2]
    rcases eq_or_lt_of_le hψ.1 with h | h
    · subst h
      -- `e_K(0)` lies in `{y ≥ 0}`, so `m⁻ = min p · v_0 ≥ 0`
      rw [sin_zero, mul_zero, neg_zero, edgeMin, neg_nonneg]
      refine (supportFn_le_iff (isCompact_edge hK 0) (edge_nonempty hK hne 0) _ _).2
        fun p hp => ?_
      have hp1 := ((mem_iff.1 (edge_subset _ _ hp)).1).1
      rw [inner_eq]
      simp only [u_coord_zero, u_coord_one]
      have e1 : cos (0 + π / 2 + π) = 0 := by
        rw [zero_add, cos_add, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi]; ring
      have e2 : sin (0 + π / 2 + π) = -1 := by
        rw [zero_add, sin_add, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi]; ring
      rw [e1, e2]; linarith
    · rw [edgeMin_right hr h hψ.2.le]
  · rcases eq_or_lt_of_le hψ.2 with h | h
    · have hπ : ψ = π := by linarith
      subst hπ
      -- `e_K(π)` lies in `{y ≥ 0}`, so `m⁺ = max p · v_π ≤ 0`
      rw [edgeMin_left hr hψ.1 le_rfl, sin_pi, mul_zero, edgeMax]
      refine (supportFn_le_iff (isCompact_edge hK π) (edge_nonempty hK hne π) _ _).2
        fun p hp => ?_
      have hp1 := ((mem_iff.1 (edge_subset _ _ hp)).1).1
      rw [inner_eq]
      simp only [u_coord_zero, u_coord_one]
      have e1 : cos (π + π / 2) = 0 := by
        rw [cos_add, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi]; ring
      have e2 : sin (π + π / 2) = -1 := by
        rw [sin_add, cos_pi_div_two, sin_pi_div_two, cos_pi, sin_pi]; ring
      rw [e1, e2]; linarith
    · rw [edgeMax_left hr hψ.1.le (by linarith), edgeMin_left hr hψ.1 (by linarith)]

/-- **Remark 9.4.8**: for `r > 0` the cap satisfies the injectivity condition of
Definition 9.4.1: no atoms of `σ_K` on `[α(0), π/2) ∪ (π/2, β(θ)]`, and
`f⁺(t) = 1 + 2r sin t > τ = 1`, `g⁺(t) = 1 + 2r cos t > τ` on `(0, π/2)`. -/
theorem injCond (hr : 0 < r) : InjCond (π / 2) (hamCap (π / 2) r) where
  noAtoms ψ hψ := by
    rw [sigmaK_singleton isCompact_K (nonempty_K hr.le), edgeLength_zero hr.le hψ,
      ENNReal.ofReal_zero]
  f_gt t ht := by
    have ht' : t ∈ Icc 0 (π / 2) := Ioo_subset_Icc_self ht
    rw [Acute.armFp_eq, outerC_eq hr.le ht', al_half, edgeMax_right hr.le ht.1.le ht.2,
      show π / 2 / 2 = π / 4 by ring, tan_pi_div_four, inner_add_left, inner_smul_left,
      inner_smul_left, inner_u_v, inner_v_v]
    have := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    simp only [RCLike.conj_to_real]
    nlinarith
  g_gt t ht := by
    have ht' : t ∈ Icc 0 (π / 2) := Ioo_subset_Icc_self ht
    have hb : be t < π := by simp only [be]; linarith [ht.2]
    rw [Acute.armGp_eq, outerC_eq hr.le ht', edgeMax_left hr.le (by simp only [be]; linarith [ht.1]) hb,
      show π / 2 / 2 = π / 4 by ring, tan_pi_div_four, be, v_add_pi_div_two, sin_add_pi_div_two,
      inner_add_left, inner_smul_left, inner_smul_left, inner_neg_right, inner_neg_right,
      inner_u_u, inner_v_u]
    have := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
    simp only [RCLike.conj_to_real]
    nlinarith

/-- **Remark 9.4.8**: for `r > 1` and every cut `0 < φ ≤ π/4`, the cap belongs to `K^i_{π/2}`
(Definition 9.4.1: a cap with the injectivity condition and the width condition (W)). -/
theorem isInjCapθ (hr : 1 < r) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ π / 4) :
    IsInjCapθ (π / 2) φ (hamCap (π / 2) r) where
  isCap := isCapθ_hamCap (by linarith [pi_pos]) le_rfl (by linarith)
  inj := injCond (by linarith)
  width := by
    have hc : 0 < cos φ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    have hsc : sin φ ≤ cos φ := by
      rw [← cos_pi_div_two_sub]
      exact cos_le_cos_of_nonneg_of_le_pi hφ0.le (by linarith [pi_pos]) (by linarith)
    rw [WidthCond, supportFn_al (by linarith) ⟨hφ0.le, by linarith [pi_pos]⟩, be,
      show π / 2 - φ + π / 2 = π - φ by ring,
      supportFn_eq (by linarith) ⟨by linarith [pi_pos], by linarith⟩, cos_pi_sub, abs_neg,
      abs_of_pos hc, cos_pi_div_two_sub]
    nlinarith

/-! ## The area -/

theorem hamEnd_half {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : hamEnd (π / 2) y = √(1 - y ^ 2) := by
  rw [hamEnd, cos_pi_div_two, sin_pi_div_two]
  split_ifs with h
  · have : y = 0 := le_antisymm h hy.1
    subst this; simp
  · rfl

/-- The slice bound: `x ≤ r + √(1 − y²)` for `(x, y) ∈ K`. -/
theorem slice_le {x y : ℝ} (h : !₂[x, y] ∈ hamCap (π / 2) r) :
    x ≤ r + √(1 - y ^ 2) := by
  obtain ⟨⟨hy0, hy1⟩, hc⟩ := mem_iff.1 h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 hy1 hc
  rcases le_or_gt x r with hx | hx
  · linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  set a := x - r
  have ha : 0 < a := by simp only [a]; linarith
  set ρ := √(a ^ 2 + y ^ 2)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ a / ρ := by positivity
  have hz1 : a / ρ ≤ 1 := by
    rw [div_le_one hρ]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  set t := arccos (a / ρ)
  have hct : cos t = a / ρ := cos_arccos (by linarith) hz1
  have hst : sin t = y / ρ := by
    rw [sin_arccos, show 1 - (a / ρ) ^ 2 = (y / ρ) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  have ht : t ∈ Icc 0 (π / 2) := ⟨arccos_nonneg _, arccos_le_pi_div_two.2 hz0⟩
  have h1 := (hc t ht).1
  rw [hct, hst] at h1
  have h2 : ρ ≤ 1 := by
    have : a * (a / ρ) + y * (y / ρ) ≤ 1 := by simp only [a] at *; nlinarith
    rw [show a * (a / ρ) + y * (y / ρ) = ρ by field_simp; linarith] at this
    exact this
  have h3 : a ≤ √(1 - y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  simp only [a] at h3
  linarith

/-- The slice bound on the left: `−x ≤ r + √(1 − y²)` for `(x, y) ∈ K`. -/
theorem slice_ge {x y : ℝ} (h : !₂[x, y] ∈ hamCap (π / 2) r) :
    -x ≤ r + √(1 - y ^ 2) := by
  obtain ⟨⟨hy0, hy1⟩, hc⟩ := mem_iff.1 h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy0 hy1 hc
  rcases le_or_gt (-x) r with hx | hx
  · linarith [Real.sqrt_nonneg (1 - y ^ 2)]
  set a := -x - r
  have ha : 0 < a := by simp only [a]; linarith
  set ρ := √(a ^ 2 + y ^ 2)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = a ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hz0 : 0 ≤ a / ρ := by positivity
  have hz1 : a / ρ ≤ 1 := by
    rw [div_le_one hρ]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  set t := arcsin (a / ρ)
  have hst : sin t = a / ρ := sin_arcsin (by linarith) hz1
  have hct : cos t = y / ρ := by
    rw [cos_arcsin, show 1 - (a / ρ) ^ 2 = (y / ρ) ^ 2 by field_simp; linarith]
    exact Real.sqrt_sq (by positivity)
  have ht : t ∈ Icc 0 (π / 2) := ⟨arcsin_nonneg.2 hz0, arcsin_le_pi_div_two _⟩
  have h1 := (hc t ht).2
  rw [hct, hst] at h1
  have h2 : ρ ≤ 1 := by
    have : a * (a / ρ) + y * (y / ρ) ≤ 1 := by simp only [a] at *; nlinarith
    rw [show a * (a / ρ) + y * (y / ρ) = ρ by field_simp; linarith] at this
    exact this
  have h3 : a ≤ √(1 - y ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  simp only [a] at h3
  linarith

/-- **Remark 9.4.8**: `|K| = 2r + π/2`. -/
theorem volume_eq (hr : 0 ≤ r) :
    volume (hamCap (π / 2) r) = ENNReal.ofReal (2 * r + π / 2) := by
  have hθ0 : 0 < π / 2 := by linarith [pi_pos]
  refine le_antisymm ?_ ?_
  · have hcont := continuous_hamEnd hθ0 (by linarith [pi_pos])
    have hint : ∫ y in (0 : ℝ)..1, (2 * (r + hamEnd (π / 2) y)) = 2 * r + π / 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const (hcont.intervalIntegrable _ _), intervalIntegral.integral_const,
        integral_hamEnd hθ0 le_rfl, smul_eq_mul, cos_pi_div_two, zero_div]
      ring
    rw [← hint]
    refine volume_le_of_slices_Icc (isClosed_hamCap _ r).measurableSet zero_le_one
      (continuous_const.mul (continuous_const.add hcont))
      (fun y hy => by have := hamEnd_nonneg hθ0 le_rfl hy.1; positivity)
      (fun p hp => (mem_iff.1 hp).1) fun y hy => ?_
    rw [show 2 * (r + hamEnd (π / 2) y) = (r + hamEnd (π / 2) y) - (-(r + hamEnd (π / 2) y)) by
      ring, ← Real.volume_Icc, hamEnd_half hy]
    refine measure_mono fun x hx => ?_
    simp only [mem_ofPred_eq] at hx
    exact ⟨by linarith [slice_ge hx], slice_le hx⟩
  · have := ofReal_le_volume_hamCap (r := r) hθ0 le_rfl hr
    rwa [cos_pi_div_two, zero_div, add_zero] at this

/-! ## The niche -/

/-- **Remark 9.4.8** (the niche has height `r`): every point of `N(K)` lies below height `r`,
and `(0, y) ∈ N(K)` for every `0 ≤ y < r`. -/
theorem niche_height (hr : 0 ≤ r) :
    (∀ p ∈ nicheθ (π / 2) (π / 2) (hamCap (π / 2) r), p 1 < r) ∧
      ∀ y ∈ Ico 0 r, (!₂[0, y] : ℝ²) ∈ nicheθ (π / 2) (π / 2) (hamCap (π / 2) r) := by
  constructor
  · rintro p ⟨-, hw⟩
    simp only [mem_iUnion, exists_prop] at hw
    obtain ⟨t, ht, h1, h2⟩ := hw
    have ht' : t ∈ Icc 0 (π / 2) := Ioo_subset_Icc_self ht
    simp only [hpLt, mem_ofPred_eq] at h1 h2
    rw [supportFn_al hr ht', al_half, inner_u_decomp] at h1
    rw [supportFn_be hr ht', inner_u_be] at h2
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
    have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩
    have e := sin_sq_add_cos_sq t
    have k1 := mul_lt_mul_of_pos_right h1 hs
    have k2 := mul_lt_mul_of_pos_right h2 hc
    nlinarith [sq_nonneg (sin t - cos t), mul_nonneg hr (sq_nonneg (sin t - cos t))]
  · intro y hy
    have hq : π / 4 ∈ Icc 0 (π / 2) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    refine ⟨⟨by simpa using hy.1, ?_⟩, ?_⟩
    · rw [al_half, inner_u_pi_div_two]; simpa using hy.1
    · simp only [mem_iUnion, exists_prop]
      refine ⟨π / 4, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, ?_, ?_⟩
      · simp only [hpLt, mem_ofPred_eq]
        rw [supportFn_al hr hq, al_half, inner_u_decomp]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sin_pi_div_four, cos_pi_div_four]
        have : 0 < √2 / 2 := by positivity
        nlinarith [hy.2]
      · simp only [hpLt, mem_ofPred_eq]
        rw [supportFn_be hr hq, inner_u_be]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sin_pi_div_four, cos_pi_div_four]
        have : 0 < √2 / 2 := by positivity
        nlinarith [hy.2]

/-- **Remark 9.4.8**: for `r > 1` and every cut `0 < φ ≤ π/4`, the cap `K` of the proof of
Lemma 5.6.1 at `θ = π/2` belongs to `K^i_{π/2}`, has area `2r + π/2` and corner path
`q(t) = r u_{2t}`, and its niche is not contained in `K` (it leaves the strip). -/
theorem remark948 (hr : 1 < r) {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ ≤ π / 4) :
    IsInjCapθ (π / 2) φ (hamCap (π / 2) r) ∧
      volume (hamCap (π / 2) r) = ENNReal.ofReal (2 * r + π / 2) ∧
      (∀ t ∈ Icc 0 (π / 2), innerC (π / 2) (hamCap (π / 2) r) t = r • u (2 * t)) ∧
      ¬ nicheθ (π / 2) (π / 2) (hamCap (π / 2) r) ⊆ hamCap (π / 2) r := by
  have hr0 : 0 ≤ r := by linarith
  refine ⟨isInjCapθ hr hφ0 hφ1, volume_eq hr0, fun t ht => innerC_eq hr0 ht, fun hsub => ?_⟩
  have hm := hsub ((niche_height hr0).2 ((1 + r) / 2) ⟨by linarith, by linarith⟩)
  have := (mem_iff.1 hm).1.2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
  linarith

end AngledSofa.Paper.R948
