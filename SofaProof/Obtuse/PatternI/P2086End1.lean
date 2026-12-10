import SofaProof.Obtuse.PatternI.P2086Num

/-!
# Section 20.8: the closing numerical comparison of Proposition 20.8.6

The proof of Proposition 20.8.6 ends with a comparison between the energy bound at the last
zero and the lower bound (19.13) for the outgoing arm. Here all of its numerical steps are
collected as algebraic inequalities in `h = |c|`, `s`, the initial height `c̄ = h/s²`, the
height `x` at the last zero, and `ε = e^{−h·(core time)}`:

* the descent factor `Eb h c̄ x = (1 + h(c̄ − 1))(1 + hx)/(1 + h(x − 1))` bounds
  `e^{(h/s)·(time of an end)}`; at `x = c̄` it is the uninterrupted value `1 + hc̄ = 1/s²`;
* `P(ε) = 2(1 − ε)/(4h − 1 + ε)` is `w/(1 − w/2)` for `w = (1 − ε)/(2h)`;
* `final_contra`: the energy bound `g(g + 2) ≤ x(x − 1)` is incompatible with `g ≥ P(ε)` for
  `ε ≤ s⁶ Eb²`.

This replaces the derivative comparisons `P' ≤ 1/2 ≤ p'` of the printed proof by the
corresponding chord inequalities.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.P2086

open Real

/-- The descent factor `(1 + h(c − 1))(1 + hx)/(1 + h(x − 1))`. -/
def Eb (h c x : ℝ) : ℝ := (1 + h * (c - 1)) * (1 + h * x) / (1 + h * (x - 1))

/-- `P(ε) = 2(1 − ε)/(4h − 1 + ε)`. -/
def Pf (h ε : ℝ) : ℝ := 2 * (1 - ε) / (4 * h - 1 + ε)

lemma Pf_anti {h ε₁ ε₂ : ℝ} (hh : 0 < h) (h1 : 0 < 4 * h - 1 + ε₁) (hε : ε₁ ≤ ε₂) :
    Pf h ε₂ ≤ Pf h ε₁ := by
  have h2 : 0 < 4 * h - 1 + ε₂ := by linarith
  rw [Pf, Pf, div_le_div_iff₀ h2 h1]
  nlinarith

lemma Eb_anti {h c x y : ℝ} (hh : 0 < h) (hc : 1 ≤ c) (hx : 1 ≤ x) (hxy : x ≤ y) :
    Eb h c y ≤ Eb h c x := by
  have hx' : 0 < 1 + h * (x - 1) := by nlinarith
  have hy' : 0 < 1 + h * (y - 1) := by nlinarith
  have hA : 0 ≤ 1 + h * (c - 1) := by nlinarith
  rw [Eb, Eb, div_le_div_iff₀ hy' hx']
  have : (1 + h * y) * (1 + h * (x - 1)) ≤ (1 + h * x) * (1 + h * (y - 1)) := by
    nlinarith [mul_nonneg (mul_nonneg hh.le hh.le) (sub_nonneg.2 hxy)]
  nlinarith [mul_le_mul_of_nonneg_left this hA]

lemma Eb_self (h c : ℝ) (hc : 0 < 1 + h * (c - 1)) : Eb h c c = 1 + h * c := by
  rw [Eb]; field_simp

namespace NumHyp

variable {h s : ℝ} (N : NumHyp h s)
include N

lemma one_add_hcb : 1 + h * (h / s ^ 2) = 1 / s ^ 2 := by
  have hs : s ≠ 0 := N.s_pos.ne'
  rw [eq_div_iff (by positivity), add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (by positivity)]
  nlinarith [N.sh]

/-- `h > 1/2` once `c̄ > 1`. -/
lemma h_gt_of_cb (hc : 1 < h / s ^ 2) : 0.6 < h := by
  have hs2 : 0 < s ^ 2 := by have := N.s_pos; positivity
  have : s ^ 2 < h := by rwa [lt_div_iff₀ hs2, one_mul] at hc
  nlinarith [N.sh, N.h_pos]

/-- `s² Eb(x) − 1 = h²s²(c̄ − x)/(1 + h(x − 1))`, hence `(s² Eb − 1)/h ≤ (c̄ − x)/2`. -/
lemma R_bound {x : ℝ} (hx : 1 ≤ x) (hxc : x ≤ h / s ^ 2) :
    1 ≤ s ^ 2 * Eb h (h / s ^ 2) x ∧ (s ^ 2 * Eb h (h / s ^ 2) x - 1) / h ≤ (h / s ^ 2 - x) / 2 := by
  have hh := N.h_pos
  have hs := N.s_pos
  have hs2 : 0 < s ^ 2 := by positivity
  have hx' : 0 < 1 + h * (x - 1) := by nlinarith
  have e : s ^ 2 * Eb h (h / s ^ 2) x - 1 = h ^ 2 * s ^ 2 * (h / s ^ 2 - x) / (1 + h * (x - 1)) := by
    rw [Eb]; field_simp; ring_nf; nlinarith [N.sh]
  have hz : 0 ≤ h / s ^ 2 - x := by linarith
  have h2hs : 2 * h * s ^ 2 ≤ 1 := by nlinarith [N.sh, sq_nonneg (h - s), N.s_lt_one]
  constructor
  · have : 0 ≤ h ^ 2 * s ^ 2 * (h / s ^ 2 - x) / (1 + h * (x - 1)) := by positivity
    linarith
  · rw [e, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ h * (h / s ^ 2 - x) * (1 + h * (x - 1) - 2 * h * s ^ 2) :=
      mul_nonneg (mul_nonneg hh.le hz) (by nlinarith)
    nlinarith

/-- The chord inequality replacing `P' ≤ 1/2`: `P(s²) − P(s²R²) ≤ (R − 1)/h` for `R ≥ 1`. -/
lemma P_drop (hh2 : 0.6 < h) {R : ℝ} (hR : 1 ≤ R) :
    Pf h (s ^ 2) - (R - 1) / h ≤ Pf h (s ^ 2 * R ^ 2) := by
  have hh := N.h_pos
  have hhl := N.h_lt
  set a := s ^ 2 with ha
  have ha1 : a = 1 - h ^ 2 := by rw [ha]; linarith [N.sh]
  have ha0 : 0 < a := by have := N.s_pos; positivity
  set k := 4 * h - 1 with hk
  have hk0 : 0 < k := by linarith
  have hD1 : 0 < k + a := by linarith
  have hD2 : 0 < k + a * R ^ 2 := by positivity
  have key : 8 * h ^ 2 * a * (R + 1) ≤ (k + a) * (k + a * R ^ 2) := by
    have f1 : 16 * h ^ 2 * a ≤ (k + a) ^ 2 := by
      have : (k + a) ^ 2 - 16 * h ^ 2 * a = (a - 1) * (a - (4 * h - 1) ^ 2) := by
        rw [hk]; ring
      have h1 : a - 1 ≤ 0 := by nlinarith
      have h2 : a - (4 * h - 1) ^ 2 ≤ 0 := by nlinarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
    have f2 : 8 * h ^ 2 ≤ 2 * (k + a) := by rw [ha1, hk]; nlinarith
    have : 0 ≤ a * (R - 1) * ((k + a) * (R + 1) - 8 * h ^ 2) :=
      mul_nonneg (mul_nonneg ha0.le (by linarith)) (by nlinarith)
    nlinarith
  have e : Pf h a - Pf h (a * R ^ 2) = 8 * h * a * (R ^ 2 - 1) / ((k + a) * (k + a * R ^ 2)) := by
    have n1 : 4 * h - 1 + a ≠ 0 := by rw [← hk]; exact hD1.ne'
    have n2 : 4 * h - 1 + a * R ^ 2 ≠ 0 := by rw [← hk]; exact hD2.ne'
    rw [Pf, Pf, hk]; field_simp; ring
  have : 8 * h * a * (R ^ 2 - 1) / ((k + a) * (k + a * R ^ 2)) ≤ (R - 1) / h := by
    rw [div_le_div_iff₀ (by positivity) hh]
    have := mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ R - 1)
    nlinarith
  linarith

lemma Pf_J : Pf h (s ^ 2) = 2 * h / (4 - h) := by
  have hh := N.h_pos
  have : (4 : ℝ) - h ≠ 0 := by linarith [N.h_lt]
  have h2 : 4 * h - 1 + s ^ 2 = h * (4 - h) := by nlinarith [N.sh]
  rw [Pf, h2]
  have h3 : 1 - s ^ 2 = h ^ 2 := by nlinarith [N.sh]
  rw [h3]; field_simp

/-- The two endpoint comparisons of the printed proof: `c̄(c̄ − 1) < 16h/(4 − h)²` and
`(c̄ − 1)/2 < 2h/(4 − h)`. -/
lemma endpoint_ineqs (hh2 : 0.6 < h) :
    (h / s ^ 2) ^ 2 - h / s ^ 2 + 1 < ((4 + h) / (4 - h)) ^ 2 ∧
      (h / s ^ 2 - 1) / 2 < 2 * h / (4 - h) := by
  have hh := N.h_pos
  have hhl := N.h_lt
  have hs2 : s ^ 2 = 1 - h ^ 2 := by linarith [N.sh]
  have hs0 : 0 < 1 - h ^ 2 := by nlinarith
  rw [hs2]
  have h4 : 0 < 4 - h := by linarith
  constructor
  · have e : ((h / (1 - h ^ 2)) ^ 2 - h / (1 - h ^ 2) + 1) =
        (h ^ 2 - h * (1 - h ^ 2) + (1 - h ^ 2) ^ 2) / (1 - h ^ 2) ^ 2 := by
      field_simp
    rw [e, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 := hh2; have h2 := hhl
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2),
      mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 h1),
      mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 h2), sq_nonneg (h - 0.7)]
  · rw [div_lt_div_iff₀ (by norm_num) h4]
    have : h / (1 - h ^ 2) - 1 = (h - 1 + h ^ 2) / (1 - h ^ 2) := by field_simp; ring
    rw [this, div_mul_eq_mul_div, div_lt_iff₀ hs0]
    nlinarith [mul_pos hh hh, mul_pos (mul_pos hh hh) hh]

/-- **The closing comparison** of the proof of Proposition 20.8.6: the energy bound at the last
zero contradicts the lower bound (19.13) on the outgoing arm. -/
theorem final_contra {x g ε : ℝ} (hc1 : 1 < h / s ^ 2) (hx1 : 1 < x) (hxc : x ≤ h / s ^ 2)
    (hE : g * (g + 2) ≤ x * (x - 1)) (hε1 : s ^ 2 ≤ ε)
    (hε2 : ε ≤ s ^ 6 * Eb h (h / s ^ 2) x ^ 2) (hP : Pf h ε ≤ g) : False := by
  have hh := N.h_pos
  have hh2 := N.h_gt_of_cb hc1
  obtain ⟨hR1, hR2⟩ := N.R_bound hx1.le hxc
  set R := s ^ 2 * Eb h (h / s ^ 2) x with hR
  have hs2 : 0 < s ^ 2 := by have := N.s_pos; positivity
  have hεR : ε ≤ s ^ 2 * R ^ 2 := by rw [hR]; nlinarith
  have hP1 : Pf h (s ^ 2 * R ^ 2) ≤ Pf h ε := Pf_anti hh (by nlinarith) hεR
  have hP2 := N.P_drop hh2 hR1
  rw [N.Pf_J] at hP2
  obtain ⟨e1, e2⟩ := N.endpoint_ineqs hh2
  set c := h / s ^ 2 with hc
  set K := (4 + h) / (4 - h) with hK
  have hK1 : K = 1 + 2 * h / (4 - h) := by
    rw [hK]; field_simp [show (4 : ℝ) - h ≠ 0 by linarith [N.h_lt]]; ring
  set β := 2 * h / (4 - h) - (c - x) / 2 with hβ
  have hgβ : β ≤ g := by linarith
  -- concavity in `z = c − x`
  set z := c - x with hz
  have hz0 : 0 ≤ z := by linarith
  have hz1 : z < c - 1 := by linarith
  have hb : x ^ 2 - x + 1 < (β + 1) ^ 2 := by
    have hβ1 : β + 1 = K - z / 2 := by rw [hβ, hK1]; ring
    rw [hβ1]
    have hx : x = c - z := by linarith
    rw [hx]
    have f0 : 0 < K ^ 2 - (c ^ 2 - c + 1) := by linarith
    have f1 : 0 < (K - (c - 1) / 2) ^ 2 - 1 := by
      have : 1 < K - (c - 1) / 2 := by rw [hK1]; linarith
      nlinarith
    have iden : ((K - z / 2) ^ 2 - ((c - z) ^ 2 - (c - z) + 1)) * (c - 1) =
        (c - 1 - z) * (K ^ 2 - (c ^ 2 - c + 1)) + z * ((K - (c - 1) / 2) ^ 2 - 1) +
          3 / 4 * z * (c - 1 - z) * (c - 1) := by ring
    have hpos : 0 < ((K - z / 2) ^ 2 - ((c - z) ^ 2 - (c - z) + 1)) * (c - 1) := by
      rw [iden]
      have t1 : 0 < (c - 1 - z) * (K ^ 2 - (c ^ 2 - c + 1)) := mul_pos (by linarith) f0
      have t2 : 0 ≤ z * ((K - (c - 1) / 2) ^ 2 - 1) := mul_nonneg hz0 f1.le
      have t3 : 0 ≤ 3 / 4 * z * (c - 1 - z) * (c - 1) := by
        have : 0 ≤ c - 1 - z := by linarith
        have : 0 ≤ c - 1 := by linarith
        positivity
      linarith
    have := (pos_iff_pos_of_mul_pos hpos).2 (by linarith : (0 : ℝ) < c - 1)
    linarith
  have hβ0 : 0 < β + 1 := by
    have : 1 < K - z / 2 := by rw [hK1]; linarith
    have hβ1 : β + 1 = K - z / 2 := by rw [hβ, hK1]; ring
    linarith
  have : (β + 1) ^ 2 ≤ (g + 1) ^ 2 := by nlinarith
  nlinarith

end NumHyp

end AngledSofa.Obtuse.PatternI.P2086
