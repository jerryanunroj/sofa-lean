import Mathlib

/-!
# The algebraic core of Lemma 14.3.3

Write `a = -cos θ`, `s = sin θ`, `r₀ = 1 / (2 - a)`, `ϱA = P + Q`, `ϱC = P - Q` with
`P = r₀ + m cos φ`, `Q = m χ sin φ`, `0 ≤ φ ≤ X`. With `w = sin²(θ+t) + sin² t` and
`s sin y = sin² t - sin²(θ+t)`, the integrand of `(sin θ · T)'` in the proof of
Lemma 14.3.3 is `s² (P² - Q²) w - a P w + a Q s sin y`. Given the Sturm comparison
`sin φ · w ≤ s sin y sin X` and `a ≤ 2 r*` with `r* = s² m χ sin X`, this lemma shows that
the integrand is positive.
-/

namespace AngledSofa.Obtuse.PatternI

/-- The algebraic core of the proof of Lemma 14.3.3. -/
theorem lem1433_alg {a s r₀ χ m u₀ v sX sφ sy w : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hs : 0 < s) (hs2 : s ^ 2 = 1 - a ^ 2)
    (hr₀ : r₀ * (2 - a) = 1) (hχ : 0 < χ) (hχ2 : χ ^ 2 * (2 + a) = 2 - a) (hm : 0 < m)
    (hu₀ : 0 ≤ u₀) (huv : u₀ ≤ v) (hsX : sX ^ 2 = 1 - u₀ ^ 2) (hsφ : sφ ^ 2 = 1 - v ^ 2)
    (hsφ0 : 0 ≤ sφ) (hρ0 : 0 < r₀ + m * (u₀ - χ * sX))
    (hend : s ^ 2 * (r₀ + m * (u₀ + χ * sX)) = (1 + 2 * a) / 2)
    (hK : a ≤ 2 * (s ^ 2 * m * χ * sX)) (hw : 0 < w) (hst : sφ * w ≤ s * sy * sX) :
    0 < s ^ 2 * ((r₀ + m * v) ^ 2 - (m * χ * sφ) ^ 2) * w - a * (r₀ + m * v) * w +
      a * (m * χ * sφ) * (s * sy) := by
  have hs2p : 0 < s ^ 2 := by positivity
  have hmχ : 0 ≤ s ^ 2 * m * χ := by positivity
  have hr0 : 0 ≤ s ^ 2 * (m * χ * sφ) := by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = s ^ 2 * m * χ * sX := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = s ^ 2 * (r₀ + m * v) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = s ^ 2 * (m * χ * sφ) := ⟨_, rfl⟩
  obtain ⟨pγ, hpγ⟩ : ∃ pγ, pγ = s ^ 2 * (r₀ + m * u₀) := ⟨_, rfl⟩
  rw [← hR] at hK
  rw [← hr] at hr0
  have hRpos : 0 < R := by linarith
  -- (i) the Sturm comparison, scaled
  have h1 : r * w ≤ s * sy * R := by
    have := mul_le_mul_of_nonneg_left hst hmχ
    rw [hr, hR]; linarith
  -- (ii) the scaled integrand
  obtain ⟨J, hJ⟩ : ∃ J, J = s ^ 2 * ((r₀ + m * v) ^ 2 - (m * χ * sφ) ^ 2) * w -
      a * (r₀ + m * v) * w + a * (m * χ * sφ) * (s * sy) := ⟨_, rfl⟩
  rw [← hJ]
  have h2 : s ^ 2 * J = (p ^ 2 - r ^ 2) * w - a * p * w + a * r * (s * sy) := by
    rw [hJ, hp, hr]; ring
  -- (iii) multiply by `R` and use (i)
  obtain ⟨G, hG⟩ : ∃ G, G = R * (p ^ 2 - a * p) + (a - R) * r ^ 2 := ⟨_, rfl⟩
  have h3 : w * G ≤ R * (s ^ 2 * J) := by
    have : a * r * (r * w) ≤ a * r * (s * sy * R) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : R * (s ^ 2 * J) - w * G = a * r * (s * sy * R) - a * r * (r * w) := by
      rw [h2, hG]; ring
    linarith
  -- (iv) `G` at `v` is at least `G` at `u₀`
  have hr2 : r ^ 2 = s ^ 4 * m ^ 2 * χ ^ 2 * (1 - v ^ 2) := by
    rw [hr, ← hsφ]; ring
  have hR2 : R ^ 2 = s ^ 4 * m ^ 2 * χ ^ 2 * (1 - u₀ ^ 2) := by
    rw [hR, ← hsX]; ring
  have hpγ_eq : pγ = (1 + 2 * a) / 4 + s ^ 2 * (r₀ + m * (u₀ - χ * sX)) / 2 := by
    rw [hpγ]; linear_combination hend / 2
  have hpγ_ge : (1 + 2 * a) / 4 ≤ pγ := by
    rw [hpγ_eq]; have := mul_pos hs2p hρ0; linarith
  have hvu : 0 ≤ v + u₀ := by linarith
  have hχm : 0 ≤ s ^ 2 * m * χ ^ 2 * (v + u₀) := by positivity
  have hbr : 0 ≤ 2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a -
      s ^ 2 * m * χ ^ 2 * (v + u₀) := by
    have h2a : 0 < 2 + a := by linarith
    have key : (2 + a) * (2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a -
        s ^ 2 * m * χ ^ 2 * (v + u₀)) =
        2 * s ^ 2 * r₀ * (2 + a) + 2 * a * (s ^ 2 * m * (v + u₀)) - a * (2 + a) := by
      linear_combination (-(s ^ 2 * m * (v + u₀))) * hχ2
    have hmv : s ^ 2 * m * u₀ ≤ s ^ 2 * m * v :=
      mul_le_mul_of_nonneg_left huv (by positivity)
    have hpg : (1 + 2 * a) / 4 ≤ s ^ 2 * r₀ + s ^ 2 * m * u₀ := by
      rw [hpγ] at hpγ_ge; linarith
    have hA := mul_le_mul_of_nonneg_left hpg ha0.le
    have hB := mul_le_mul_of_nonneg_left hmv ha0.le
    have E1 : (2 + a) * (2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a -
        s ^ 2 * m * χ ^ 2 * (v + u₀)) = 2 * (1 - a ^ 2) + 4 * a * (s ^ 2 * r₀) +
          2 * a * (s ^ 2 * m * (v + u₀)) - a * (2 + a) := by
      linear_combination key + 2 * s ^ 2 * hr₀ + 2 * hs2
    have hD : 0 < (1 - a) * (2 + a) := mul_pos (by linarith) h2a
    have : 0 ≤ (2 + a) * (2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a -
        s ^ 2 * m * χ ^ 2 * (v + u₀)) := by
      rw [E1]; linarith
    exact le_of_mul_le_mul_left (by rw [mul_zero]; exact this) h2a
  have hE : 0 ≤ R * (2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a) -
      (a - R) * (s ^ 2 * m * χ ^ 2 * (v + u₀)) := by
    have hle : (a - R) * (s ^ 2 * m * χ ^ 2 * (v + u₀)) ≤
        R * (s ^ 2 * m * χ ^ 2 * (v + u₀)) :=
      mul_le_mul_of_nonneg_right (by linarith) hχm
    have := mul_nonneg hRpos.le hbr
    linarith
  have hGdiff : G - (R * (pγ ^ 2 - a * pγ) + (a - R) * R ^ 2) = (v - u₀) * (s ^ 2 * m) *
      (R * (2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a) -
        (a - R) * (s ^ 2 * m * χ ^ 2 * (v + u₀))) := by
    rw [hG, hr2, hR2, hp, hpγ]; ring
  have hG0 : R * (pγ ^ 2 - a * pγ) + (a - R) * R ^ 2 =
      R * ((pγ - R) * (pγ + R - a)) := by ring
  have hpR1 : pγ - R = s ^ 2 * (r₀ + m * (u₀ - χ * sX)) := by rw [hpγ, hR]; ring
  have hpR2 : pγ + R - a = 1 / 2 := by
    have : pγ + R = s ^ 2 * (r₀ + m * (u₀ + χ * sX)) := by rw [hpγ, hR]; ring
    rw [this, hend]; ring
  have hGpos : 0 < G := by
    have h0 : 0 < R * (pγ ^ 2 - a * pγ) + (a - R) * R ^ 2 := by
      rw [hG0, hpR1, hpR2]; have := mul_pos hs2p hρ0; positivity
    have : 0 ≤ (v - u₀) * (s ^ 2 * m) *
      (R * (2 * s ^ 2 * r₀ + s ^ 2 * m * (v + u₀) - a) -
        (a - R) * (s ^ 2 * m * χ ^ 2 * (v + u₀))) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)) hE
    linarith
  have : 0 < R * (s ^ 2 * J) := lt_of_lt_of_le (mul_pos hw hGpos) h3
  have : 0 < s ^ 2 * J := pos_of_mul_pos_right this hRpos.le
  exact pos_of_mul_pos_right this hs2p.le

end AngledSofa.Obtuse.PatternI
