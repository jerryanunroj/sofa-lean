import SofaProof.Obtuse.Relaxed

/-!
# Lemmas 3.3.1 and 3.4.1: strips and width criteria

* **Lemma 3.3.1** (Strips). Let `S` be compact and `t ∈ ℝ`. If `S` lies in a strip
  `{h − 1 ≤ p · u_α(t) ≤ h}` or in a strip `{h − 1 ≤ p · u_β(t) ≤ h}`, then `S ⊂ L_t(y)` for
  some `y`. Here `L_t(y)` is `Acute.hallAt θ t y`. The two normals are independent because
  `sin θ ≠ 0` (the paper's standing assumption `0 < θ < π`; we assume only `sin θ ≠ 0`).
  (`lem331_al`, `lem331_be`.)
* **Lemma 3.4.1** (Width criteria). Let `Z ⊆ {0 ≤ p₂ ≤ 1}` be compact.
  (a) (Two diagonals.) If `Z` contains points `T^±` on `{p₂ = 1}` and `V^±` on `{p₂ = 0}` with
  `(V⁺ − T⁺)₁ > 1` and `(T⁻ − V⁻)₁ > 1`, then `w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`.
  (b) (A triangle.) If the convex hull of `Z` contains a triangle with a base of length
  `L > 2/√3` on `{p₂ = 0}` and its apex on `{p₂ = 1}` above the midpoint of the base, then
  `w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`.
  The width `w_r(Z) = max_{p,p' ∈ Z} (p − p') · u_r` is `Sofa.width Z r` (the sum of the
  support values at `r` and `r + π`, see `width_le_one_iff`). (`lem341a`, `lem341b`.)

The printed proof of Lemma 3.4.1 goes through the difference body. Here we exhibit directly, for
each non-vertical direction, two points of `conv Z` whose projections differ by more than one
(`one_lt_triangle_width`, `one_lt_diag_width`); this is the same polygon estimate.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace

/-! ## Lemma 3.3.1 -/

theorem mem_hallAt_iff {θ t : ℝ} {y p : ℝ²} :
    p ∈ hallAt θ t y ↔ (⟪p, u (al θ t)⟫ ≤ ⟪y, u (al θ t)⟫ ∧ ⟪p, u (be t)⟫ ≤ ⟪y, u (be t)⟫) ∧
      ¬ (⟪p, u (al θ t)⟫ < ⟪y, u (al θ t)⟫ - 1 ∧ ⟪p, u (be t)⟫ < ⟪y, u (be t)⟫ - 1) := Iff.rfl

/-- **Lemma 3.3.1** (Strips), strip normal to `u_α(t)`. -/
theorem lem331_al {θ t h : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²} (hS : IsCompact S)
    (hstrip : ∀ p ∈ S, h - 1 ≤ ⟪p, u (al θ t)⟫ ∧ ⟪p, u (al θ t)⟫ ≤ h) :
    ∃ y : ℝ², S ⊆ hallAt θ t y := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · exact ⟨0, by simp [hS0]⟩
  refine ⟨cornerAt θ t h (supportFn S (be t)), fun p hp => ?_⟩
  rw [mem_hallAt_iff, inner_cornerAt_u_al hθ, inner_cornerAt_u_be hθ]
  have h1 := hstrip p hp
  have h2 := le_supportFn hS hp (be t)
  refine ⟨⟨h1.2, h2⟩, fun hw => ?_⟩
  linarith [hw.1]

/-- **Lemma 3.3.1** (Strips), strip normal to `u_β(t)`. -/
theorem lem331_be {θ t h : ℝ} (hθ : sin θ ≠ 0) {S : Set ℝ²} (hS : IsCompact S)
    (hstrip : ∀ p ∈ S, h - 1 ≤ ⟪p, u (be t)⟫ ∧ ⟪p, u (be t)⟫ ≤ h) :
    ∃ y : ℝ², S ⊆ hallAt θ t y := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · exact ⟨0, by simp [hS0]⟩
  refine ⟨cornerAt θ t (supportFn S (al θ t)) h, fun p hp => ?_⟩
  rw [mem_hallAt_iff, inner_cornerAt_u_al hθ, inner_cornerAt_u_be hθ]
  have h1 := hstrip p hp
  have h2 := le_supportFn hS hp (al θ t)
  refine ⟨⟨h2, h1.2⟩, fun hw => ?_⟩
  linarith [hw.2]

/-! ## Lemma 3.4.1 -/

theorem pt_inner_u (a b r : ℝ) : ⟪(!₂[a, b] : ℝ²), u r⟫ = a * cos r + b * sin r := by
  rw [inner_eq]; simp

/-- Two points of the convex hull bound the width from below. -/
theorem inner_sub_le_width {Z : Set ℝ²} (hZ : IsCompact Z) {p q : ℝ²}
    (hp : p ∈ convexHull ℝ Z) (hq : q ∈ convexHull ℝ Z) (r : ℝ) :
    ⟪p - q, u r⟫ ≤ width Z r := by
  have hsub : ∀ t, convexHull ℝ Z ⊆ hpLe t (supportFn Z t) := fun t =>
    convexHull_min (fun x hx => le_supportFn hZ hx t) (convex_hpLe _ _)
  have h1 : ⟪p, u r⟫ ≤ supportFn Z r := hsub r hp
  have h2 : ⟪q, u (r + π)⟫ ≤ supportFn Z (r + π) := hsub (r + π) hq
  rw [u_add_pi, inner_neg_right] at h2
  rw [inner_sub_left, width]
  linarith

/-- A non-vertical direction `u r`, `r ∈ [0, π]`, has `sin r ≥ 0` and `cos r ≠ 0`. -/
theorem sin_nonneg_cos_ne {r : ℝ} (hr : r ∈ Icc 0 π) (hr2 : r ≠ π / 2) :
    0 ≤ sin r ∧ cos r ≠ 0 := by
  refine ⟨sin_nonneg_of_nonneg_of_le_pi hr.1 hr.2, fun h => ?_⟩
  rcases (cos_eq_zero_iff.1 h) with ⟨n, hn⟩
  have h1' : (0 : ℝ) ≤ (2 * n + 1) * π / 2 := hn ▸ hr.1
  have h2' : (2 * n + 1) * π / 2 ≤ π := hn ▸ hr.2
  have hn0 : (-1 : ℝ) < n := by nlinarith [pi_pos]
  have hn1 : (n : ℝ) < 1 := by nlinarith [pi_pos]
  have : n = 0 := by
    have a : -1 < n := by exact_mod_cast hn0
    have b : n < 1 := by exact_mod_cast hn1
    omega
  subst this
  exact hr2 (by rw [hn]; simp)

/-- The polygon estimate for the triangle with base `L`, `L² > 4/3`, and apex above the
midpoint of the base: in a direction `(c, s)` with `s ≥ 0`, `c ≠ 0`, either the base or one of
the two slanted sides projects to length more than one. -/
theorem one_lt_triangle_width {L c s : ℝ} (hL : 4 / 3 < L ^ 2) (hL0 : 0 < L) (hs : 0 ≤ s)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 0) :
    1 < L * |c| ∨ 1 < L / 2 * |c| + s := by
  by_cases h : 1 < L * |c|
  · exact Or.inl h
  right
  push Not at h
  set t := |c| with ht
  have ht0 : 0 < t := abs_pos.2 hc
  have ht2 : t ^ 2 = c ^ 2 := sq_abs c
  have hpos : 0 < 1 - L / 2 * t := by nlinarith
  have hkey : t * (1 + L ^ 2 / 4) < L := by
    have h1 : t * (1 + L ^ 2 / 4) ≤ 1 / L * (1 + L ^ 2 / 4) := by
      have : t ≤ 1 / L := by rw [le_div_iff₀ hL0]; linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h2 : 1 / L * (1 + L ^ 2 / 4) < L := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hL0]; nlinarith
    linarith
  have hsq : (1 - L / 2 * t) ^ 2 < s ^ 2 := by nlinarith
  have := lt_of_pow_lt_pow_left₀ 2 hs hsq
  linarith

/-- **Lemma 3.4.1(b)** (A triangle). Let `Z ⊆ {0 ≤ p₂ ≤ 1}` be compact, and suppose its convex
hull contains the triangle with vertices `(m − L/2, 0)`, `(m + L/2, 0)`, `(m, 1)`, where
`L > 2/√3`. Then `w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`. (A triangle lies in the convex
set `conv Z` exactly when its vertices do.) -/
theorem lem341b {Z : Set ℝ²} (hZ : IsCompact Z) (_hP : Z ⊆ Hstrip) {m L : ℝ}
    (hL : 2 / √3 < L) (hA : (!₂[m - L / 2, 0] : ℝ²) ∈ convexHull ℝ Z)
    (hB : (!₂[m + L / 2, 0] : ℝ²) ∈ convexHull ℝ Z) (hC : (!₂[m, 1] : ℝ²) ∈ convexHull ℝ Z) :
    ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r := by
  intro r hr hr2
  obtain ⟨hs, hc⟩ := sin_nonneg_cos_ne hr hr2
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hL0 : 0 < L := lt_trans (by positivity) hL
  have hLsq : 4 / 3 < L ^ 2 := by
    have := mul_lt_mul hL hL.le (by positivity) hL0.le
    have e : 2 / √3 * (2 / √3) = 4 / 3 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
    nlinarith
  rcases one_lt_triangle_width hLsq hL0 hs (cos_sq_add_sin_sq r) hc with h | h
  · rcases le_or_gt 0 (cos r) with hc0 | hc0
    · refine lt_of_lt_of_le ?_ (inner_sub_le_width hZ hB hA r)
      rw [inner_sub_left, pt_inner_u, pt_inner_u]
      rw [abs_of_nonneg hc0] at h; linarith
    · refine lt_of_lt_of_le ?_ (inner_sub_le_width hZ hA hB r)
      rw [inner_sub_left, pt_inner_u, pt_inner_u]
      rw [abs_of_neg hc0] at h; linarith
  · rcases le_or_gt 0 (cos r) with hc0 | hc0
    · refine lt_of_lt_of_le ?_ (inner_sub_le_width hZ hC hA r)
      rw [inner_sub_left, pt_inner_u, pt_inner_u]
      rw [abs_of_nonneg hc0] at h; linarith
    · refine lt_of_lt_of_le ?_ (inner_sub_le_width hZ hC hB r)
      rw [inner_sub_left, pt_inner_u, pt_inner_u]
      rw [abs_of_neg hc0] at h; linarith

/-- The diagonal estimate: in a direction `(c, s)` with `c > 0`, `s ≥ 0`, `c² + s² = 1`, a
displacement `(D, 1)` with `D > 1` projects to more than one. -/
theorem one_lt_diag {c s D : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hD : 1 < D) : 1 < D * c + s := by
  have hc1 : c ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have : c ^ 2 + s ^ 2 ≤ c + s := by nlinarith
  nlinarith

/-- **Lemma 3.4.1(a)** (Two diagonals). Let `Z ⊆ {0 ≤ p₂ ≤ 1}` be compact and contain points
`T^±` on `{p₂ = 1}` and `V^±` on `{p₂ = 0}` with `(V⁺ − T⁺)₁ > 1` and `(T⁻ − V⁻)₁ > 1`. Then
`w_r(Z) > 1` for every `r ∈ [0, π] ∖ {π/2}`. -/
theorem lem341a {Z : Set ℝ²} (hZ : IsCompact Z) (_hP : Z ⊆ Hstrip) {Tp Tm Vp Vm : ℝ²}
    (hTp : Tp ∈ Z) (hTm : Tm ∈ Z) (hVp : Vp ∈ Z) (hVm : Vm ∈ Z) (hTp1 : Tp 1 = 1)
    (hTm1 : Tm 1 = 1) (hVp1 : Vp 1 = 0) (hVm1 : Vm 1 = 0) (hp : 1 < Vp 0 - Tp 0)
    (hm : 1 < Tm 0 - Vm 0) :
    ∀ r ∈ Icc 0 π, r ≠ π / 2 → 1 < width Z r := by
  intro r hr hr2
  obtain ⟨hs, hc⟩ := sin_nonneg_cos_ne hr hr2
  have hcs := cos_sq_add_sin_sq r
  have mem : ∀ {p}, p ∈ Z → p ∈ convexHull ℝ Z := fun hp => subset_convexHull ℝ Z hp
  rcases lt_or_gt_of_ne hc with hc0 | hc0
  · -- `c < 0`: the displacement `T⁺ − V⁺ = (−D, 1)`
    refine lt_of_lt_of_le ?_ (inner_sub_le_width hZ (mem hTp) (mem hVp) r)
    rw [inner_sub_left, inner_eq, inner_eq]
    simp only [u_coord_zero, u_coord_one]
    rw [hTp1, hVp1]
    have := one_lt_diag (c := -cos r) (by linarith) hs (by nlinarith) hp
    nlinarith
  · -- `c > 0`: the displacement `T⁻ − V⁻ = (D, 1)`
    refine lt_of_lt_of_le ?_ (inner_sub_le_width hZ (mem hTm) (mem hVm) r)
    rw [inner_sub_left, inner_eq, inner_eq]
    simp only [u_coord_zero, u_coord_one]
    rw [hTm1, hVm1]
    have := one_lt_diag hc0 hs hcs hm
    nlinarith

end AngledSofa.Paper
