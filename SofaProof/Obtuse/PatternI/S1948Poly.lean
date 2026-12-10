import SofaProof.Obtuse.PatternI.S1948Point

/-!
# Theorem 19.4.8: the polygonal pieces

The count of `S1948Count.lean` compares the tails with fans, the box half-planes
`box ∩ {A_z(t) > 0}` and `box ∩ {B_z(t) > 0}`, and the triangles `W(t) ∩ {p₂ > 0}` at the
adapted cuts `t = a, b`. This file computes the areas of the last three kinds of set by
horizontal slices, and proves the algebraic identity that relates them to the closing segments
of the corner path in the proof of Theorem 19.4.8.

At height `y`, the line `A_z(t) = 0` passes through `x = r_α(t, y)`, and the line
`B_z(t) = 0` passes through `x = l_β(t, y)`:
`r_α(t, y) = q₁ − (y − q₂) cot(θ − t)`, `l_β(t, y) = q₁ + (y − q₂) cot t`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Horizontal slices -/

/-- The coordinate swap `(x, y) ↦ (y, x)`. -/
def swapE : ℝ² ≃ₗᵢ[ℝ] ℝ² := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

theorem swapE_zero (z : ℝ²) : swapE z 0 = z 1 := by
  simp [swapE, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem swapE_one (z : ℝ²) : swapE z 1 = z 0 := by
  simp [swapE, LinearIsometryEquiv.piLpCongrLeft_apply]

theorem volume_slab {I : Set ℝ} (hI : MeasurableSet I) {lo hi : ℝ → ℝ} (hlo : Measurable lo)
    (hhi : Measurable hi) :
    volume (slab I lo hi) = ∫⁻ x in I, ENNReal.ofReal (hi x - lo x) := by
  have h := setLIntegral_slab hI hlo hhi (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [setLIntegral_const, one_mul, Real.volume_Ioo] at h
  exact h

/-- The region `{c < p₂ < d, f(p₂) < p₁ < g(p₂)}` between two graphs over the vertical axis. -/
def hslab (c d : ℝ) (f g : ℝ → ℝ) : Set ℝ² := {z | z 1 ∈ Ioo c d ∧ f (z 1) < z 0 ∧ z 0 < g (z 1)}

theorem hslab_eq (c d : ℝ) (f g : ℝ → ℝ) : hslab c d f g = swapE ⁻¹' slab (Ioo c d) f g := by
  ext z
  simp only [hslab, slab, mem_preimage, mem_setOf_eq, swapE_zero, swapE_one]

theorem volume_hslab {c d : ℝ} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    volume (hslab c d f g) = ∫⁻ y in Ioo c d, ENNReal.ofReal (g y - f y) := by
  rw [hslab_eq, swapE.measurePreserving.measure_preimage
    (measurableSet_slab measurableSet_Ioo hf hg).nullMeasurableSet,
    volume_slab measurableSet_Ioo hf hg]

theorem integral_affine (α β c d : ℝ) :
    ∫ y in c..d, (α + β * y) = α * (d - c) + β * (d ^ 2 - c ^ 2) / 2 := by
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_id.const_mul β), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

/-- The area between two graphs whose horizontal distance is affine in the height. -/
theorem volume_hslab_affine {c d α β : ℝ} {f g : ℝ → ℝ} (hcd : c ≤ d) (hf : Continuous f)
    (hg : Continuous g) (he : ∀ y, g y - f y = α + β * y)
    (hnn : ∀ y ∈ Ioo c d, 0 ≤ α + β * y) :
    volume (hslab c d f g) = ENNReal.ofReal (α * (d - c) + β * (d ^ 2 - c ^ 2) / 2) := by
  rw [volume_hslab hf.measurable hg.measurable]
  simp_rw [he]
  rw [lintegral_Ioo_ofReal hcd (by fun_prop) hnn, integral_affine]

/-! ## The wall lines at a fixed time -/

/-- `r_α(t, y)`: the abscissa of the line `A_z(t) = 0` at height `y`. -/
def rA (θ : ℝ) (K : Set ℝ²) (t y : ℝ) : ℝ :=
  innerC θ K t 0 - (y - cornerH θ K t) * (cos (θ - t) / sin (θ - t))

/-- `l_β(t, y)`: the abscissa of the line `B_z(t) = 0` at height `y`. -/
def lB (θ : ℝ) (K : Set ℝ²) (t y : ℝ) : ℝ :=
  innerC θ K t 0 + (y - cornerH θ K t) * (cos t / sin t)

theorem continuous_rA (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Continuous (rA θ K t) := by
  unfold rA; fun_prop

theorem continuous_lB (θ : ℝ) (K : Set ℝ²) (t : ℝ) : Continuous (lB θ K t) := by
  unfold lB; fun_prop

theorem wallAz_eq_rA {t : ℝ} (hs : sin (θ - t) ≠ 0) (z : ℝ²) :
    wallAz θ K z t = (z 0 - rA θ K t (z 1)) * sin (θ - t) := by
  rw [wallAz_coord]; unfold rA; field_simp; ring

theorem wallBz_eq_lB {t : ℝ} (hs : sin t ≠ 0) (z : ℝ²) :
    wallBz θ K z t = (lB θ K t (z 1) - z 0) * sin t := by
  rw [wallBz_coord]; unfold lB; field_simp; ring

theorem pos_wallAz_iff {t : ℝ} (hs : 0 < sin (θ - t)) (z : ℝ²) :
    0 < wallAz θ K z t ↔ rA θ K t (z 1) < z 0 := by
  rw [wallAz_eq_rA hs.ne', mul_pos_iff_of_pos_right hs, sub_pos]

theorem neg_wallAz_iff {t : ℝ} (hs : 0 < sin (θ - t)) (z : ℝ²) :
    wallAz θ K z t < 0 ↔ z 0 < rA θ K t (z 1) := by
  rw [wallAz_eq_rA hs.ne']
  constructor
  · intro h; by_contra h'; push_neg at h'; nlinarith
  · intro h; nlinarith

theorem pos_wallBz_iff {t : ℝ} (hs : 0 < sin t) (z : ℝ²) :
    0 < wallBz θ K z t ↔ z 0 < lB θ K t (z 1) := by
  rw [wallBz_eq_lB hs.ne', mul_pos_iff_of_pos_right hs, sub_pos]

theorem neg_wallBz_iff {t : ℝ} (hs : 0 < sin t) (z : ℝ²) :
    wallBz θ K z t < 0 ↔ lB θ K t (z 1) < z 0 := by
  rw [wallBz_eq_lB hs.ne']
  constructor
  · intro h; by_contra h'; push_neg at h'; nlinarith
  · intro h; nlinarith

/-! ## The areas -/

/-- `|box ∩ {A_z(t) > 0}| = Y X − Y (r_α(t, 0) + r_α(t, Y))/2`, when the line `A_z(t) = 0` crosses
the box through its floor and its top. -/
theorem volume_boxA {t X Y : ℝ} (hs : 0 < sin (θ - t)) (hY : 0 ≤ Y)
    (hX : ∀ y ∈ Icc 0 Y, -X ≤ rA θ K t y ∧ rA θ K t y ≤ X) :
    volume (boxS X Y ∩ halfA θ K t) =
      ENNReal.ofReal (Y * X - Y * (rA θ K t 0 + rA θ K t Y) / 2) := by
  have hset : boxS X Y ∩ halfA θ K t = hslab 0 Y (rA θ K t) (fun _ => X) := by
    ext z
    simp only [boxS, halfA, hslab, mem_inter_iff, mem_setOf_eq, mem_Ioo, pos_wallAz_iff hs]
    constructor
    · rintro ⟨⟨_, h2, h3, h4⟩, h5⟩; exact ⟨⟨h3, h4⟩, h5, h2⟩
    · rintro ⟨⟨h3, h4⟩, h5, h2⟩
      exact ⟨⟨by linarith [(hX (z 1) ⟨h3.le, h4.le⟩).1], h2, h3, h4⟩, h5⟩
  rw [hset, volume_hslab_affine (α := X - innerC θ K t 0 - cornerH θ K t * (cos (θ - t) / sin (θ - t)))
    (β := cos (θ - t) / sin (θ - t)) hY (continuous_rA θ K t) continuous_const]
  · congr 1; unfold rA; ring
  · intro y; unfold rA; ring
  · intro y hy
    have := (hX y ⟨hy.1.le, hy.2.le⟩).2
    unfold rA at this; linarith

/-- `|box ∩ {B_z(t) > 0}| = Y X + Y (l_β(t, 0) + l_β(t, Y))/2`. -/
theorem volume_boxB {t X Y : ℝ} (hs : 0 < sin t) (hY : 0 ≤ Y)
    (hX : ∀ y ∈ Icc 0 Y, -X ≤ lB θ K t y ∧ lB θ K t y ≤ X) :
    volume (boxS X Y ∩ halfB θ K t) =
      ENNReal.ofReal (Y * X + Y * (lB θ K t 0 + lB θ K t Y) / 2) := by
  have hset : boxS X Y ∩ halfB θ K t = hslab 0 Y (fun _ => -X) (lB θ K t) := by
    ext z
    simp only [boxS, halfB, hslab, mem_inter_iff, mem_setOf_eq, mem_Ioo, pos_wallBz_iff hs]
    constructor
    · rintro ⟨⟨h1, _, h3, h4⟩, h5⟩; exact ⟨⟨h3, h4⟩, h1, h5⟩
    · rintro ⟨⟨h3, h4⟩, h1, h5⟩
      exact ⟨⟨h1, by linarith [(hX (z 1) ⟨h3.le, h4.le⟩).2], h3, h4⟩, h5⟩
  rw [hset, volume_hslab_affine (α := X + innerC θ K t 0 - cornerH θ K t * (cos t / sin t))
    (β := cos t / sin t) hY continuous_const (continuous_lB θ K t)]
  · congr 1; unfold lB; ring
  · intro y; unfold lB; ring
  · intro y hy
    have := (hX y ⟨hy.1.le, hy.2.le⟩).1
    unfold lB at this; linarith

/-- `cot(θ − t) + cot t > 0` for `0 < t < θ < π`. -/
theorem cot_add_cot_pos {t : ℝ} (hs1 : 0 < sin (θ - t)) (hs2 : 0 < sin t) (hs : 0 < sin θ) :
    0 < cos (θ - t) / sin (θ - t) + cos t / sin t := by
  have e : cos (θ - t) / sin (θ - t) + cos t / sin t = sin θ / (sin (θ - t) * sin t) := by
    rw [sin_eq_add θ t]; field_simp
  rw [e]; positivity

/-- `|W(t) ∩ {p₂ > 0}| = q₂ (r_α(t, 0) − l_β(t, 0))/2`: the triangle cut from the wedge by
the floor. -/
theorem volume_triW {t : ℝ} (hθ1 : π / 2 < θ) (hθπ : θ < π) (hs1 : 0 < sin (θ - t))
    (hs2 : 0 < sin t) (hq : 0 ≤ cornerH θ K t) :
    volume (triW θ K t) =
      ENNReal.ofReal (cornerH θ K t * (rA θ K t 0 - lB θ K t 0) / 2) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hk := cot_add_cot_pos hs1 hs2 hs
  set k := cos (θ - t) / sin (θ - t) + cos t / sin t with hkdef
  have hset : triW θ K t = hslab 0 (cornerH θ K t) (lB θ K t) (rA θ K t) := by
    ext z
    simp only [triW, hslab, mem_inter_iff, mem_setOf_eq, mem_Ioo,
      mem_wedgeS_iff hθ1 hθπ K z t, neg_wallAz_iff hs1, neg_wallBz_iff (θ := θ) hs2]
    constructor
    · rintro ⟨⟨hA, hB⟩, h1⟩
      refine ⟨⟨h1, ?_⟩, hB, hA⟩
      have e1 := neg_wallAz_iff (K := K) hs1 z
      have e2 := neg_wallBz_iff (θ := θ) (K := K) hs2 z
      have h := sin_mul_sub_cornerH θ K z t
      have hA' := e1.2 hA
      have hB' := e2.2 hB
      nlinarith
    · rintro ⟨⟨h1, _⟩, hB, hA⟩
      exact ⟨⟨hA, hB⟩, h1⟩
  rw [hset, volume_hslab_affine (α := cornerH θ K t * k) (β := -k) hq (continuous_lB θ K t)
    (continuous_rA θ K t)]
  · congr 1; unfold rA lB; rw [hkdef]; ring
  · intro y; unfold rA lB; rw [hkdef]; ring
  · intro y hy; nlinarith [hy.2]

/-! ## The identity of the closing segments -/

/-- **The closing identity.** For corner points `q_a`, `q_b`, the floor feet
`X_α(a) = (r_α(a, 0), 0)`, `X_β(b) = (l_β(b, 0), 0)` and the points at height `Y` on the four
wall lines, `−2J(q_a, X_α(a)) − 2J(X_β(b), q_b)` equals the signed areas of the two closing
triangles at height `Y` plus the half-plane and triangle areas of the box. (A polynomial
identity; the four lines are encoded by their slopes `k_a`, `d_a`, `k_b`, `d_b`.) -/
theorem closing_identity (qa qb Xa Xb Pa Pb Qa Qb : ℝ²) (Y X ka da kb db : ℝ)
    (h1 : Xa 0 = qa 0 - (0 - qa 1) * ka) (h2 : Xa 1 = 0)
    (h3 : Pa 0 = qa 0 - (Y - qa 1) * ka) (h4 : Pa 1 = Y)
    (h5 : Pb 0 = qb 0 - (Y - qb 1) * kb) (h6 : Pb 1 = Y)
    (h7 : Xb 0 = qb 0 + (0 - qb 1) * db) (h8 : Xb 1 = 0)
    (h9 : Qa 0 = qa 0 + (Y - qa 1) * da) (h10 : Qa 1 = Y)
    (h11 : Qb 0 = qb 0 + (Y - qb 1) * db) (h12 : Qb 1 = Y) :
    -2 * Acute.segJ qa Xa - 2 * Acute.segJ Xb qb =
      (Acute.segJ Pa qa + Acute.segJ qb Pb + Acute.segJ Pb Pa) +
        (Acute.segJ Qa qa + Acute.segJ qb Qb + Acute.segJ Qb Qa) +
        (Y * X - Y * ((qb 0 - (0 - qb 1) * kb) + (qb 0 - (Y - qb 1) * kb)) / 2) -
        (Y * X - Y * ((qa 0 - (0 - qa 1) * ka) + (qa 0 - (Y - qa 1) * ka)) / 2) +
        (Y * X + Y * ((qa 0 + (0 - qa 1) * da) + (qa 0 + (Y - qa 1) * da)) / 2) -
        (Y * X + Y * ((qb 0 + (0 - qb 1) * db) + (qb 0 + (Y - qb 1) * db)) / 2) +
        qa 1 * ((qa 0 - (0 - qa 1) * ka) - (qa 0 + (0 - qa 1) * da)) / 2 +
        qb 1 * ((qb 0 - (0 - qb 1) * kb) - (qb 0 + (0 - qb 1) * db)) / 2 := by
  simp only [Acute.segJ, Acute.cross]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  ring

end AngledSofa.Obtuse.PatternI
