import SofaProof.Paper.Ch19L1945

/-!
# Lemma 19.4.3 for the `β`-tail: the inclusion into the tail region

`tailD'_sub_tailD` is the mirror of `tailB'_sub_tailB` of `Ch19L1945.lean` (**Lemma 19.4.3**,
"the mirror statement holds for `R_D`"): if `D_K` meets `Π_β` and the floor at the cut `b`
(and `X_β(b) ∈ K`), every `z ∈ K` with `z₂ > 0`, `B_z(b) > 0` and `B_z(t) < 0` for some
`t ∈ (0, b)` lies in `R_D = conv({X_β(b)} ∪ D_K) ∖ D_K`. The proof is the cone argument of
Lemma 19.2.2, now with the cone spanned by `v_β(b)` and `−e₁`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

theorem inner_u_be_coord' (t : ℝ) (c : ℝ²) :
    ⟪c, u (be t)⟫ = -(c 0 * sin t) + c 1 * cos t := by
  simp [inner_eq, u]

theorem wallBz_lineMap (θ : ℝ) (K : Set ℝ²) (x y : ℝ²) (s t : ℝ) :
    wallBz θ K (x + s • (y - x)) t = wallBz θ K x t + s * (wallBz θ K y t - wallBz θ K x t) := by
  unfold wallBz
  rw [show x + s • (y - x) - innerC θ K t = (x - innerC θ K t) + s • ((y - innerC θ K t) -
    (x - innerC θ K t)) by module, inner_add_left, inner_smul_left, inner_sub_left
    (y - innerC θ K t)]
  simp

/-- The cone spanned by `v_β(b)` and `−e₁` (the closed cone `⟪c, u_β(b)⟫ ≥ 0`, `c₂ ≥ 0`) has
nonnegative scalar product with `u_β(t)` for `0 ≤ t ≤ b` (mirror of the proof of
Lemma 19.2.2). -/
theorem cone_inner_nonneg_be {b t : ℝ} (hb : 0 < b) (hbπ : b < π) (ht0 : 0 ≤ t) (htb : t ≤ b)
    {c : ℝ²} (h1 : 0 ≤ ⟪c, u (be b)⟫) (h2 : 0 ≤ c 1) : 0 ≤ ⟪c, u (be t)⟫ := by
  rw [inner_u_be_coord'] at h1 ⊢
  have hd : 0 < sin b := sin_pos_of_pos_of_lt_pi hb hbπ
  have hσ : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
  have hδσ : 0 ≤ sin (b - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have e : sin b * (-(c 0 * sin t) + c 1 * cos t) =
      sin t * (-(c 0 * sin b) + c 1 * cos b) + c 1 * sin (b - t) := by
    rw [sin_sub]; ring
  have : 0 ≤ sin b * (-(c 0 * sin t) + c 1 * cos t) := by
    rw [e]; exact add_nonneg (mul_nonneg hσ h1) (mul_nonneg h2 hδσ)
  by_contra hc; push Not at hc; nlinarith

/-- `D_K + C ⊂ H^β(t)` for `0 ≤ t ≤ b`: a point of `K` in `D_K + C` lies in `D_K`. -/
theorem mem_DcutI_of_cone (hθ1 : π / 2 < θ) (hθπ : θ < π) {b : ℝ} (hb : 0 < b) (hbθ : b < θ)
    {w p : ℝ²} (hw : w ∈ DcutI b K) (hp : p ∈ K) (h1 : wallBz θ K w b ≤ wallBz θ K p b)
    (h2 : w 1 ≤ p 1) : p ∈ DcutI b K := by
  refine ⟨hp, mem_iInter₂.2 fun t ht => ?_⟩
  have hwt := (mem_hpD_iff hθ1 hθπ w t).1 (mem_iInter₂.1 hw.2 t ht)
  rw [mem_hpD_iff hθ1 hθπ]
  have hc := cone_inner_nonneg_be (c := p - w) hb (by linarith) ht.1 ht.2
    (by rw [inner_sub_left]; unfold wallBz at h1; rw [inner_sub_left, inner_sub_left] at h1
        linarith)
    (by simp only [PiLp.sub_apply]; linarith)
  unfold wallBz at hwt ⊢
  rw [inner_sub_left] at hc
  rw [inner_sub_left] at hwt ⊢
  linarith

/-- The wall coordinates `(B_p(b), p₂)` determine `p`. -/
theorem eq_of_wall_coords_be {b : ℝ} (hs : sin b ≠ 0) {p p' : ℝ²}
    (h1 : wallBz θ K p b = wallBz θ K p' b) (h2 : p 1 = p' 1) : p = p' := by
  unfold wallBz at h1
  simp only [inner_sub_left, inner_u_be_coord', h2] at h1
  have h0 : p 0 = p' 0 := by
    have : (p 0 - p' 0) * sin b = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h hs
  ext i; fin_cases i
  · exact h0
  · exact h2

theorem convex_DcutI (hK : IsCapI θ K) (b : ℝ) : Convex ℝ (DcutI b K) :=
  hK.convex.inter (convex_iInter₂ fun t _ => convex_ge_inner (u (be t)) _)

/-- **Lemma 19.4.3 for `R_D`, the inclusion into the tail region** (the mirror of
`tailB'_sub_tailB`). If `D_K` meets `Π_β` and the floor at the cut `b`, every point of `K`
above the floor with `B_z(b) > 0` and `B_z(t) < 0` for some `t ∈ (0, b)` lies in
`R_D = conv({X_β(b)} ∪ D_K) ∖ D_K`. -/
theorem tailD'_sub_tailD (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCapI θ K) {b : ℝ}
    (hb : 0 < b) (hbθ : b < θ) (hadm : AdmBe θ b K) : tailD' θ K b ⊆ tailD θ b K := by
  rintro z ⟨hzK, hz1, hBz, t, ht, hBt⟩
  have hs : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hnD : z ∉ DcutI b K := fun h => by
    have := (mem_hpD_iff hθ1 hθπ z t).1 (mem_iInter₂.1 h.2 t ⟨ht.1.le, ht.2.le⟩)
    linarith
  refine ⟨?_, hnD⟩
  obtain ⟨Y, hY, hYB⟩ := hadm.wall
  obtain ⟨Y0, hY0, hY01⟩ := hadm.floor
  set X := footBe θ K b
  have hXB : wallBz θ K X b = 0 := wallBz_footBe θ K b
  have hX1 : X 1 = 0 := footBe_one hs.ne'
  have hy : 0 ≤ Y 1 := by
    have := (mem_hpD_iff hθ1 hθπ Y 0).1 (mem_iInter₂.1 hY.2 0 ⟨le_rfl, hb.le⟩)
    rwa [wallBz_zero hK hθ1 hθπ] at this
  have hx : 0 ≤ wallBz θ K Y0 b := (mem_hpD_iff hθ1 hθπ Y0 b).1
    (mem_iInter₂.1 hY0.2 b ⟨hb.le, le_rfl⟩)
  set A := wallBz θ K z b
  set h := z 1
  -- the degenerate case: `X ∈ D_K`
  have hdeg : X ∉ DcutI b K := fun hXD => hnD (mem_DcutI_of_cone hθ1 hθπ hb hbθ hXD hzK
    (by rw [hXB]; exact hBz.le) (by rw [hX1]; exact hz1.le))
  have hypos : 0 < Y 1 := by
    rcases hy.lt_or_eq with h' | h'
    · exact h'
    · have hYX : Y = X := eq_of_wall_coords_be hs.ne' (by rw [hYB, hXB]) (by rw [← h', hX1])
      exact absurd (hYX ▸ hY) hdeg
  have hxpos : 0 < wallBz θ K Y0 b := by
    rcases hx.lt_or_eq with h' | h'
    · exact h'
    · have hYX : Y0 = X := eq_of_wall_coords_be hs.ne' (by rw [← h', hXB]) (by rw [hY01, hX1])
      exact absurd (hYX ▸ hY0) hdeg
  set x := wallBz θ K Y0 b
  set y := Y 1
  set l := 1 / (A / x + h / y)
  have hl : 0 < l := by positivity
  have hsum : l * A / x + l * h / y = 1 := by
    simp only [l]; field_simp
  set s := l * A / x
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by have : 0 ≤ l * h / y := by positivity
                         linarith
  set P := Y + s • (Y0 - Y)
  have hP : P ∈ DcutI b K := (convex_DcutI hK b).add_smul_sub_mem hY hY0 ⟨hs0, hs1⟩
  have hPB : wallBz θ K P b = l * A := by
    simp only [P]; rw [wallBz_lineMap, hYB]; simp only [s]; field_simp; ring
  have hP1 : P 1 = l * h := by
    simp only [P, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hY01]
    have : 1 - s = l * h / y := by linarith
    calc y + s * (0 - y) = y * (1 - s) := by ring
      _ = l * h := by rw [this]; field_simp
  have hPeq : P = X + l • (z - X) := by
    refine eq_of_wall_coords_be (θ := θ) (K := K) hs.ne' ?_ ?_
    · rw [hPB, show X + l • (z - X) = X + l • (z - X) from rfl, wallBz_lineMap, hXB]; ring
    · rw [hP1]; simp [hX1, h]
  rcases le_or_gt 1 l with hl1 | hl1
  · -- `z` lies on the segment from `X_β(b)` to `P`
    refine segment_subset_convexHull (mem_insert _ _) (mem_insert_of_mem _ hP) ?_
    refine ⟨1 - 1 / l, 1 / l, by
      have : 1 / l ≤ 1 := by rw [div_le_one hl]; exact hl1
      linarith, by positivity, by ring, ?_⟩
    rw [hPeq]
    have hl0 : l ≠ 0 := hl.ne'
    rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ hl0, one_smul]
    module
  · -- otherwise `z ∈ P + C ⊂ D_K`
    exfalso
    apply hnD
    refine mem_DcutI_of_cone hθ1 hθπ hb hbθ hP hzK ?_ ?_
    · rw [hPB]; nlinarith
    · rw [hP1]; nlinarith

end AngledSofa.Obtuse.PatternI
