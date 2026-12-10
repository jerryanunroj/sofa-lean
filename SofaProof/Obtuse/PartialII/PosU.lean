import SofaProof.Obtuse.PartialII.Translate

/-!
# Chapter 18: Lemma 18.3.3(c), (d)

Comparisons of a corner position with the fixed line `Π⁻ = {n · z = a₀ − 1}`, `n = e₁(ϰ)`,
`a₀ = a_K(ϰ)`, used for the slide in the proof of Theorem 18.3.4.

## Main results

* `lem1833c`: **Lemma 18.3.3(c)**: if `q₂(t) ≤ −1/2` and `K ∖ W(t, q(t))` contains a point of
  `Π⁻`, then `n · q(t) ≤ a₀ − 1`.
* `lem1833d`: **Lemma 18.3.3(d)**: if `K ∩ {n · z ≥ a₀ − 1}` meets both lines `z₂ = ±1/2`, then
  the point of `Π⁻` at every height `|h| ≤ 1/2` lies in `K`.

Parts (a) and (b) are single-time forms of Lemma 17.3.2(b) and Lemma 17.3.4(c), (d) for the
rotating part of the motion.
-/

noncomputable section

namespace AngledSofa.Obtuse

open Real Set Sofa MeasureTheory AngledSofa.Acute
open scoped RealInnerProductSpace ENNReal

variable {θ κ : ℝ}

/-- `s z₂ = sin t (e₁(t) · z) − sin(γ − t) (e₂(t) · z)`. -/
theorem sin_mul_coord_one (θ t : ℝ) (z : ℝ²) :
    sin θ * z 1 = sin t * ⟪z, e1 θ t⟫ - sin (π - θ - t) * ⟪z, e2 t⟫ := by
  rw [inner_eq, inner_eq, e1_zero, e1_one, e2_zero, e2_one,
    show π - θ - t = π - (θ + t) by ring, sin_pi_sub]
  have : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub]; ring_nf
  rw [this]; ring

/-- `n = e₁(ϰ)` lies between `e₁(t)` and `(0, 1)`:
`sin(γ − t) n = sin ε e₁(t) + sin(ϰ − t) (0, 1)`. -/
theorem sin_mul_inner_e1_kappa (θ t κ : ℝ) (z : ℝ²) :
    sin (π - θ - t) * ⟪z, e1 θ κ⟫ = sin (π - θ - κ) * ⟪z, e1 θ t⟫ + sin (κ - t) * z 1 := by
  rw [inner_eq, inner_eq, e1_zero, e1_one, e1_zero, e1_one,
    show π - θ - t = π - (θ + t) by ring, sin_pi_sub,
    show π - θ - κ = π - (θ + κ) by ring, sin_pi_sub,
    show κ - t = (θ + κ) - (θ + t) by ring, sin_sub]
  ring

/-- **Lemma 18.3.3(c)**: let `0 < t < ϰ` and `q₂(t) ≤ −1/2`, and suppose `K ∖ W(t, q(t))`
contains a point `λ` of `Π⁻`. Then `n · q(t) ≤ a₀ − 1`: the corner lies on or below `Π⁻`. -/
theorem lem1833c (h0 : π / 2 < θ) (h1 : θ < π) (hκ1 : κ < π - θ) {K : Set ℝ²}
    (hH : K ⊆ Hc) {t : ℝ} (ht : t ∈ Ioo 0 κ) (hq : qII K θ t 1 ≤ -(1 / 2)) {l : ℝ²}
    (hl : l ∈ K \ WII θ t (qII K θ t)) (hlP : ⟪l, e1 θ κ⟫ = dataA K θ κ - 1) :
    ⟪qII K θ t, e1 θ κ⟫ ≤ dataA K θ κ - 1 := by
  set z := l - qII K θ t
  have hz1 : 0 ≤ z 1 := by
    have := (hH hl.1).1
    simp only [z, PiLp.sub_apply]
    linarith
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) h1
  have hst : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])
  have hsg : 0 < sin (π - θ - t) :=
    sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos])
  have hse : 0 ≤ sin (π - θ - κ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos, ht.1, ht.2])
  have hsk : 0 ≤ sin (κ - t) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [pi_pos, ht.1])
  -- `λ` avoids the open wedge, so `e₁(t) · z ≥ 0`
  have hW : ¬ (⟪z, e1 θ t⟫ < 0 ∧ ⟪z, e2 t⟫ < 0) := hl.2
  have he1 : 0 ≤ ⟪z, e1 θ t⟫ := by
    by_contra hneg
    rw [not_le] at hneg
    have he2 : 0 ≤ ⟪z, e2 t⟫ := by
      by_contra h2; rw [not_le] at h2; exact hW ⟨hneg, h2⟩
    have := sin_mul_coord_one θ t z
    nlinarith [mul_pos hst (neg_pos.2 hneg), mul_nonneg hsg.le he2, mul_nonneg hs.le hz1]
  have hn : 0 ≤ ⟪z, e1 θ κ⟫ := by
    have := sin_mul_inner_e1_kappa θ t κ z
    have : 0 ≤ sin (π - θ - t) * ⟪z, e1 θ κ⟫ := by
      rw [this]; exact add_nonneg (mul_nonneg hse he1) (mul_nonneg hsk hz1)
    exact nonneg_of_mul_nonneg_right (by linarith) hsg
  have : ⟪z, e1 θ κ⟫ = ⟪l, e1 θ κ⟫ - ⟪qII K θ t, e1 θ κ⟫ := inner_sub_left _ _ _
  linarith

/-- The point of `Π⁻ = {n · z = a₀ − 1}` at the height `h`. -/
def PiMinusAt (K : Set ℝ²) (θ κ h : ℝ) : ℝ² :=
  !₂[(dataA K θ κ - 1 + h * cos (θ + κ)) / sin (θ + κ), h]

theorem inner_PiMinusAt (K : Set ℝ²) (h : ℝ) (hs : sin (θ + κ) ≠ 0) :
    ⟪PiMinusAt K θ κ h, e1 θ κ⟫ = dataA K θ κ - 1 := by
  rw [inner_eq, e1_zero, e1_one]
  simp only [PiMinusAt]
  simp
  field_simp
  ring

/-- `P⁻` is the point of `Π⁻` at the height `−1/2`. -/
theorem PiMinusAt_neg_half (K : Set ℝ²) : PiMinusAt K θ κ (-(1 / 2)) = PminusK K θ κ := by
  simp only [PiMinusAt, PminusK]
  congr 2
  ring

/-- **Lemma 18.3.3(d)**: if `K ∩ {n · z ≥ a₀ − 1}` contains a point of each of the lines
`z₂ = ±1/2`, then for every `|h| ≤ 1/2` the point of `Π⁻` at the height `h` lies in `K`. -/
theorem lem1833d (h0 : π / 2 < θ) (h1 : θ < π) (hκ0 : 0 < κ) (hκ1 : κ < π - θ) {K : Set ℝ²}
    (hK : IsCapK θ κ K) {u : ℝ²} (hu : u ∈ K) (hun : dataA K θ κ - 1 ≤ ⟪u, e1 θ κ⟫)
    (hu1 : u 1 = 1 / 2) {l : ℝ²} (hl : l ∈ K) (hln : dataA K θ κ - 1 ≤ ⟪l, e1 θ κ⟫)
    (hl1 : l 1 = -(1 / 2)) {h : ℝ} (hh : h ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    PiMinusAt K θ κ h ∈ K := by
  have hθ : 0 ≤ θ := by linarith [pi_pos]
  have hs : 0 < sin (θ + κ) := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith)
  have hI := hK.isCapII h1 hθ hκ1.le
  set m : ℝ² := (h + 1 / 2) • u + (1 / 2 - h) • l
  have hm : m ∈ K := hK.convex hu hl (by linarith [hh.1]) (by linarith [hh.2]) (by ring)
  have hm1 : m 1 = h := by
    simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu1, hl1]; ring
  have hmn : dataA K θ κ - 1 ≤ ⟪m, e1 θ κ⟫ := by
    simp only [m, inner_add_left, real_inner_smul_left]
    nlinarith [hh.1, hh.2]
  set p := PiMinusAt K θ κ h
  have hp1 : p 1 = h := by simp [p, PiMinusAt]
  have hpn := inner_PiMinusAt K h hs.ne'
  have hr : 0 ≤ m 0 - p 0 := by
    have : ⟪m, e1 θ κ⟫ - ⟪p, e1 θ κ⟫ = (m 0 - p 0) * sin (θ + κ) := by
      rw [inner_eq, inner_eq, e1_zero, e1_one, hm1, hp1]; ring
    nlinarith
  have := hI.sub_mem hθ hm hr
  convert this using 1
  ext i; fin_cases i
  · simp
  · simp [hm1, hp1]

end AngledSofa.Obtuse
