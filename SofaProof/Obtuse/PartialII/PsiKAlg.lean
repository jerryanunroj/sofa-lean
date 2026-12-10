import Mathlib

/-!
# Theorem 17.7.3 for a partial turn: endpoint algebra of the stationary curve

Polynomial identities behind the two-mode stationary curve of Section 17.7 ("The stationary
curve with prescribed endpoints"): the endpoint conditions `2 D₁ P = 3 d₋ cos t*`,
`2 D₂ P₂ = −3 d₊ sin t*` (`alg_YK1`, `alg_YK2`), its area (`alg_val`) and the identity
`N₁ = s ϱ_A(0) · χ N₂` (`alg_N1`). Here `sh = sin(ε/2)`, `ch = cos(ε/2)`, so `cos ε = ch² − sh²`,
`sin ε = 2 sh ch`; inverses are separate variables. The cofactors were computed by reduction
modulo the inverse relations, `sin² + cos² = 1` and `χ² (2 − c) = 2 + c`.
-/

namespace AngledSofa.Obtuse

namespace PartialQ

/-- The first endpoint condition `y_e(ϰ)₁ = x₁ cos ε`. -/
theorem alg_YK1 {s c sh ch Fp Gp Hp Hm D1 D2 iD1 iD2 x0 x1 P P2 fk gk f0 g0 ce ck : ℝ}
    (hfk : fk = P * Fp + P2 * Hm)
    (hgk : gk = P * Gp + P2 * Hp)
    (hf0 : f0 = -P * Gp + P2 * Hp)
    (hg0 : g0 = -P * Fp + P2 * Hm)
    (hP : P = 3 * (x1 - x0) * ch * iD1 / 2)
    (hP2 : P2 = -(3 * (x1 + x0) * sh * iD2) / 2)
    (hce : ce = (ch^2 - sh^2))
    (hck : ck = -c * (ch^2 - sh^2) + s * (2 * sh * ch))
    (hiD1 : iD1 * D1 = 1)
    (hiD2 : iD2 * D2 = 1)
    (hD1 : D1 = Fp * ch + Gp * (-c * ch + s * sh))
    (hD2 : D2 = Hp * (s * ch + c * sh) - Hm * sh)
    (hhc : ch^2 + sh^2 = 1) :
    x0 + ((-fk * -ce + gk * ck) - (-f0 * c + g0)) / 3 = x1 * ce := by
  subst hfk hgk hf0 hg0 hP hP2 hce hck
  have n_iD1 : D1 ≠ 0 := by rintro h; rw [h, mul_zero] at hiD1; exact zero_ne_one hiD1
  have n_iD2 : D2 ≠ 0 := by rintro h; rw [h, mul_zero] at hiD2; exact zero_ne_one hiD2
  have hD : (D1) ^ 1 * (D2) ^ 1 ≠ 0 :=
    (mul_ne_zero (pow_ne_zero 1 n_iD1) (pow_ne_zero 1 n_iD2))
  apply mul_right_cancel₀ hD
  linear_combination ((-1 / 2 : ℝ) * D2 * Fp * ch ^ 3 * x0 + (1 / 2 : ℝ) * D2 * Fp * ch ^ 3 * x1 + (1 / 2 : ℝ) * D2 * Fp * ch * sh ^ 2 * x0 + (-1 / 2 : ℝ) * D2 * Fp * ch * sh ^ 2 * x1 + (-1 / 2 : ℝ) * D2 * Fp * ch * x0 + (1 / 2 : ℝ) * D2 * Fp * ch * x1 + (1 / 2 : ℝ) * D2 * Gp * c * ch ^ 3 * x0 + (-1 / 2 : ℝ) * D2 * Gp * c * ch ^ 3 * x1 + (-1 / 2 : ℝ) * D2 * Gp * c * ch * sh ^ 2 * x0 + (1 / 2 : ℝ) * D2 * Gp * c * ch * sh ^ 2 * x1 + (1 / 2 : ℝ) * D2 * Gp * c * ch * x0 + (-1 / 2 : ℝ) * D2 * Gp * c * ch * x1 + (-1 : ℝ) * D2 * Gp * ch ^ 2 * s * sh * x0 + (1 : ℝ) * D2 * Gp * ch ^ 2 * s * sh * x1) * hiD1 + ((-1 / 2 : ℝ) * D1 * Hm * ch ^ 2 * sh * x0 + (-1 / 2 : ℝ) * D1 * Hm * ch ^ 2 * sh * x1 + (1 / 2 : ℝ) * D1 * Hm * sh ^ 3 * x0 + (1 / 2 : ℝ) * D1 * Hm * sh ^ 3 * x1 + (1 / 2 : ℝ) * D1 * Hm * sh * x0 + (1 / 2 : ℝ) * D1 * Hm * sh * x1 + (1 / 2 : ℝ) * D1 * Hp * c * ch ^ 2 * sh * x0 + (1 / 2 : ℝ) * D1 * Hp * c * ch ^ 2 * sh * x1 + (-1 / 2 : ℝ) * D1 * Hp * c * sh ^ 3 * x0 + (-1 / 2 : ℝ) * D1 * Hp * c * sh ^ 3 * x1 + (-1 / 2 : ℝ) * D1 * Hp * c * sh * x0 + (-1 / 2 : ℝ) * D1 * Hp * c * sh * x1 + (-1 : ℝ) * D1 * Hp * ch * s * sh ^ 2 * x0 + (-1 : ℝ) * D1 * Hp * ch * s * sh ^ 2 * x1) * hiD2 + ((-1 : ℝ) * D2 * ch ^ 2 * x1 + (1 : ℝ) * D2 * sh ^ 2 * x1 + (1 : ℝ) * D2 * x0 + (-1 / 2 : ℝ) * Hm * ch ^ 2 * sh * x0 + (-1 / 2 : ℝ) * Hm * ch ^ 2 * sh * x1 + (1 / 2 : ℝ) * Hm * sh ^ 3 * x0 + (1 / 2 : ℝ) * Hm * sh ^ 3 * x1 + (1 / 2 : ℝ) * Hm * sh * x0 + (1 / 2 : ℝ) * Hm * sh * x1 + (1 / 2 : ℝ) * Hp * c * ch ^ 2 * sh * x0 + (1 / 2 : ℝ) * Hp * c * ch ^ 2 * sh * x1 + (-1 / 2 : ℝ) * Hp * c * sh ^ 3 * x0 + (-1 / 2 : ℝ) * Hp * c * sh ^ 3 * x1 + (-1 / 2 : ℝ) * Hp * c * sh * x0 + (-1 / 2 : ℝ) * Hp * c * sh * x1 + (-1 : ℝ) * Hp * ch * s * sh ^ 2 * x0 + (-1 : ℝ) * Hp * ch * s * sh ^ 2 * x1) * hD1 + ((-1 / 2 : ℝ) * Fp * ch ^ 3 * x0 + (-1 / 2 : ℝ) * Fp * ch ^ 3 * x1 + (1 / 2 : ℝ) * Fp * ch * sh ^ 2 * x0 + (1 / 2 : ℝ) * Fp * ch * sh ^ 2 * x1 + (1 / 2 : ℝ) * Fp * ch * x0 + (1 / 2 : ℝ) * Fp * ch * x1 + (1 / 2 : ℝ) * Gp * c * ch ^ 3 * x0 + (1 / 2 : ℝ) * Gp * c * ch ^ 3 * x1 + (-1 / 2 : ℝ) * Gp * c * ch * sh ^ 2 * x0 + (-1 / 2 : ℝ) * Gp * c * ch * sh ^ 2 * x1 + (-1 / 2 : ℝ) * Gp * c * ch * x0 + (-1 / 2 : ℝ) * Gp * c * ch * x1 + (-1 : ℝ) * Gp * ch ^ 2 * s * sh * x0 + (1 : ℝ) * Gp * s * sh ^ 3 * x1 + (1 : ℝ) * Gp * s * sh * x0) * hD2 + ((-1 / 2 : ℝ) * Fp * Hp * ch ^ 2 * s * x0 + (-1 / 2 : ℝ) * Fp * Hp * ch ^ 2 * s * x1 + (1 / 2 : ℝ) * Gp * Hm * s * sh ^ 2 * x0 + (-1 / 2 : ℝ) * Gp * Hm * s * sh ^ 2 * x1 + (1 / 2 : ℝ) * Gp * Hp * c * ch ^ 2 * s * x0 + (1 / 2 : ℝ) * Gp * Hp * c * ch ^ 2 * s * x1 + (-1 / 2 : ℝ) * Gp * Hp * c * s * sh ^ 2 * x0 + (1 / 2 : ℝ) * Gp * Hp * c * s * sh ^ 2 * x1 + (-1 : ℝ) * Gp * Hp * ch * s ^ 2 * sh * x0) * hhc

/-- The second endpoint condition `y_e(ϰ)₂ = −x₁ sin ε`. -/
theorem alg_YK2 {s c sh ch Fp Gp Hp Hm D1 D2 iD1 iD2 x0 x1 P P2 fk gk f0 se sk : ℝ}
    (hfk : fk = P * Fp + P2 * Hm)
    (hgk : gk = P * Gp + P2 * Hp)
    (hf0 : f0 = -P * Gp + P2 * Hp)
    (hP : P = 3 * (x1 - x0) * ch * iD1 / 2)
    (hP2 : P2 = -(3 * (x1 + x0) * sh * iD2) / 2)
    (hse : se = (2 * sh * ch))
    (hsk : sk = s * (ch^2 - sh^2) + c * (2 * sh * ch))
    (hiD1 : iD1 * D1 = 1)
    (hiD2 : iD2 * D2 = 1)
    (hD1 : D1 = Fp * ch + Gp * (-c * ch + s * sh))
    (hD2 : D2 = Hp * (s * ch + c * sh) - Hm * sh)
    (hhc : ch^2 + sh^2 = 1) :
    -((fk * se - gk * sk) - f0 * s) / 3 = -(x1 * se) := by
  subst hfk hgk hf0 hP hP2 hse hsk
  have n_iD1 : D1 ≠ 0 := by rintro h; rw [h, mul_zero] at hiD1; exact zero_ne_one hiD1
  have n_iD2 : D2 ≠ 0 := by rintro h; rw [h, mul_zero] at hiD2; exact zero_ne_one hiD2
  have hD : (D1) ^ 1 * (D2) ^ 1 ≠ 0 :=
    (mul_ne_zero (pow_ne_zero 1 n_iD1) (pow_ne_zero 1 n_iD2))
  apply mul_right_cancel₀ hD
  linear_combination ((1 : ℝ) * D2 * Fp * ch ^ 2 * sh * x0 + (-1 : ℝ) * D2 * Fp * ch ^ 2 * sh * x1 + (-1 : ℝ) * D2 * Gp * c * ch ^ 2 * sh * x0 + (1 : ℝ) * D2 * Gp * c * ch ^ 2 * sh * x1 + (-1 / 2 : ℝ) * D2 * Gp * ch ^ 3 * s * x0 + (1 / 2 : ℝ) * D2 * Gp * ch ^ 3 * s * x1 + (1 / 2 : ℝ) * D2 * Gp * ch * s * sh ^ 2 * x0 + (-1 / 2 : ℝ) * D2 * Gp * ch * s * sh ^ 2 * x1 + (1 / 2 : ℝ) * D2 * Gp * ch * s * x0 + (-1 / 2 : ℝ) * D2 * Gp * ch * s * x1) * hiD1 + ((1 : ℝ) * D1 * Hm * ch * sh ^ 2 * x0 + (1 : ℝ) * D1 * Hm * ch * sh ^ 2 * x1 + (-1 : ℝ) * D1 * Hp * c * ch * sh ^ 2 * x0 + (-1 : ℝ) * D1 * Hp * c * ch * sh ^ 2 * x1 + (-1 / 2 : ℝ) * D1 * Hp * ch ^ 2 * s * sh * x0 + (-1 / 2 : ℝ) * D1 * Hp * ch ^ 2 * s * sh * x1 + (1 / 2 : ℝ) * D1 * Hp * s * sh ^ 3 * x0 + (1 / 2 : ℝ) * D1 * Hp * s * sh ^ 3 * x1 + (-1 / 2 : ℝ) * D1 * Hp * s * sh * x0 + (-1 / 2 : ℝ) * D1 * Hp * s * sh * x1) * hiD2 + ((2 : ℝ) * D2 * ch * sh * x1 + (1 : ℝ) * Hm * ch * sh ^ 2 * x0 + (1 : ℝ) * Hm * ch * sh ^ 2 * x1 + (-1 : ℝ) * Hp * c * ch * sh ^ 2 * x0 + (-1 : ℝ) * Hp * c * ch * sh ^ 2 * x1 + (-1 / 2 : ℝ) * Hp * ch ^ 2 * s * sh * x0 + (-1 / 2 : ℝ) * Hp * ch ^ 2 * s * sh * x1 + (1 / 2 : ℝ) * Hp * s * sh ^ 3 * x0 + (1 / 2 : ℝ) * Hp * s * sh ^ 3 * x1 + (-1 / 2 : ℝ) * Hp * s * sh * x0 + (-1 / 2 : ℝ) * Hp * s * sh * x1) * hD1 + ((1 : ℝ) * Fp * ch ^ 2 * sh * x0 + (1 : ℝ) * Fp * ch ^ 2 * sh * x1 + (-1 : ℝ) * Gp * c * ch ^ 2 * sh * x0 + (-1 : ℝ) * Gp * c * ch ^ 2 * sh * x1 + (-1 / 2 : ℝ) * Gp * ch ^ 3 * s * x0 + (1 / 2 : ℝ) * Gp * ch ^ 3 * s * x1 + (1 / 2 : ℝ) * Gp * ch * s * sh ^ 2 * x0 + (3 / 2 : ℝ) * Gp * ch * s * sh ^ 2 * x1 + (1 / 2 : ℝ) * Gp * ch * s * x0 + (-1 / 2 : ℝ) * Gp * ch * s * x1) * hD2 + ((1 / 2 : ℝ) * Fp * Hp * ch * s * sh * x0 + (1 / 2 : ℝ) * Fp * Hp * ch * s * sh * x1 + (1 / 2 : ℝ) * Gp * Hm * ch * s * sh * x0 + (-1 / 2 : ℝ) * Gp * Hm * ch * s * sh * x1 + (-1 : ℝ) * Gp * Hp * c * ch * s * sh * x0 + (-1 / 2 : ℝ) * Gp * Hp * ch ^ 2 * s ^ 2 * x0 + (1 / 2 : ℝ) * Gp * Hp * ch ^ 2 * s ^ 2 * x1 + (1 / 2 : ℝ) * Gp * Hp * s ^ 2 * sh ^ 2 * x0 + (1 / 2 : ℝ) * Gp * Hp * s ^ 2 * sh ^ 2 * x1) * hhc

/-- The area of the stationary curve: `−½ [y_e · p]₀^ϰ − 𝒯(x₀, x₁)`. -/
theorem alg_val {s c sh ch cg sg icg isg Gp Hp D1 D2 iD1 iD2 x0 x1 P P2 fk gk f0 ce se sk ck : ℝ}
    (hgk : gk = P * Gp + P2 * Hp)
    (hf0 : f0 = -P * Gp + P2 * Hp)
    (hP : P = 3 * (x1 - x0) * ch * iD1 / 2)
    (hP2 : P2 = -(3 * (x1 + x0) * sh * iD2) / 2)
    (hce : ce = (ch^2 - sh^2))
    (hse : se = (2 * sh * ch))
    (hsk : sk = s * (ch^2 - sh^2) + c * (2 * sh * ch))
    (hck : ck = -c * (ch^2 - sh^2) + s * (2 * sh * ch))
    (hiD1 : iD1 * D1 = 1)
    (hiD2 : iD2 * D2 = 1)
    (hicg : icg * cg = 1)
    (hisg : isg * sg = 1)
    (hhc : ch^2 + sh^2 = 1) :
    -(1 / 2) * ((x1 * ce) * (fk * se - gk * sk) + (-(x1 * se)) * (fk * ce + gk * ck)) + (1 / 2) * (x0 * (f0 * s)) - s / 4 * (ch * icg * ((x1 * ce * ce - -(x1 * se) * se) - x0) ^ 2 - sh * isg * ((x1 * ce * ce - -(x1 * se) * se) + x0) ^ 2) = -(s / 4) * (ch * (D1 - 3 * Gp * cg) * iD1 * icg * (x1 - x0) ^ 2 + sh * (3 * Hp * sg - D2) * iD2 * isg * (x1 + x0) ^ 2) := by
  subst hgk hf0 hP hP2 hce hse hsk hck
  have n_iD1 : D1 ≠ 0 := by rintro h; rw [h, mul_zero] at hiD1; exact zero_ne_one hiD1
  have n_iD2 : D2 ≠ 0 := by rintro h; rw [h, mul_zero] at hiD2; exact zero_ne_one hiD2
  have n_icg : cg ≠ 0 := by rintro h; rw [h, mul_zero] at hicg; exact zero_ne_one hicg
  have n_isg : sg ≠ 0 := by rintro h; rw [h, mul_zero] at hisg; exact zero_ne_one hisg
  have hD : (D1) ^ 1 * (D2) ^ 1 * (cg) ^ 1 * (sg) ^ 1 ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 n_iD1) (pow_ne_zero 1 n_iD2)) (pow_ne_zero 1 n_icg)) (pow_ne_zero 1 n_isg))
  apply mul_right_cancel₀ hD
  linear_combination ((1 / 4 : ℝ) * D1 * D2 * cg * ch * icg * s * sg * x0 ^ 2 + (-1 / 2 : ℝ) * D1 * D2 * cg * ch * icg * s * sg * x0 * x1 + (1 / 4 : ℝ) * D1 * D2 * cg * ch * icg * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg ^ 2 * ch * icg * s * sg * x0 ^ 2 + (3 / 2 : ℝ) * D2 * Gp * cg ^ 2 * ch * icg * s * sg * x0 * x1 + (-3 / 4 : ℝ) * D2 * Gp * cg ^ 2 * ch * icg * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch ^ 5 * s * sg * x0 * x1 + (3 / 4 : ℝ) * D2 * Gp * cg * ch ^ 5 * s * sg * x1 ^ 2 + (-3 / 2 : ℝ) * D2 * Gp * cg * ch ^ 3 * s * sg * sh ^ 2 * x0 * x1 + (3 / 2 : ℝ) * D2 * Gp * cg * ch ^ 3 * s * sg * sh ^ 2 * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * sh ^ 4 * x0 * x1 + (3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * sh ^ 4 * x1 ^ 2 + (3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * x0 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * x0 * x1) * hiD1 + ((-1 / 4 : ℝ) * D1 * D2 * cg * isg * s * sg * sh * x0 ^ 2 + (-1 / 2 : ℝ) * D1 * D2 * cg * isg * s * sg * sh * x0 * x1 + (-1 / 4 : ℝ) * D1 * D2 * cg * isg * s * sg * sh * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * ch ^ 4 * s * sg * sh * x0 * x1 + (-3 / 4 : ℝ) * D1 * Hp * cg * ch ^ 4 * s * sg * sh * x1 ^ 2 + (-3 / 2 : ℝ) * D1 * Hp * cg * ch ^ 2 * s * sg * sh ^ 3 * x0 * x1 + (-3 / 2 : ℝ) * D1 * Hp * cg * ch ^ 2 * s * sg * sh ^ 3 * x1 ^ 2 + (3 / 4 : ℝ) * D1 * Hp * cg * isg * s * sg ^ 2 * sh * x0 ^ 2 + (3 / 2 : ℝ) * D1 * Hp * cg * isg * s * sg ^ 2 * sh * x0 * x1 + (3 / 4 : ℝ) * D1 * Hp * cg * isg * s * sg ^ 2 * sh * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh ^ 5 * x0 * x1 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh ^ 5 * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh * x0 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh * x0 * x1) * hiD2 + ((-1 / 4 : ℝ) * D1 * D2 * ch ^ 9 * s * sg * x1 ^ 2 + (-1 : ℝ) * D1 * D2 * ch ^ 7 * s * sg * sh ^ 2 * x1 ^ 2 + (-3 / 2 : ℝ) * D1 * D2 * ch ^ 5 * s * sg * sh ^ 4 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * ch ^ 5 * s * sg * x0 * x1 + (-1 : ℝ) * D1 * D2 * ch ^ 3 * s * sg * sh ^ 6 * x1 ^ 2 + (1 : ℝ) * D1 * D2 * ch ^ 3 * s * sg * sh ^ 2 * x0 * x1 + (-1 / 4 : ℝ) * D1 * D2 * ch * s * sg * sh ^ 8 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * ch * s * sg * sh ^ 4 * x0 * x1 + (-1 / 2 : ℝ) * D1 * D2 * ch * s * sg * x0 * x1 + (1 / 4 : ℝ) * D1 * D2 * ch * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * x0 ^ 2 + (3 / 2 : ℝ) * D2 * Gp * cg * ch * s * sg * x0 * x1 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * x1 ^ 2) * hicg + ((1 / 4 : ℝ) * D1 * D2 * cg * ch ^ 8 * s * sh * x1 ^ 2 + (1 : ℝ) * D1 * D2 * cg * ch ^ 6 * s * sh ^ 3 * x1 ^ 2 + (3 / 2 : ℝ) * D1 * D2 * cg * ch ^ 4 * s * sh ^ 5 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * cg * ch ^ 4 * s * sh * x0 * x1 + (1 : ℝ) * D1 * D2 * cg * ch ^ 2 * s * sh ^ 7 * x1 ^ 2 + (1 : ℝ) * D1 * D2 * cg * ch ^ 2 * s * sh ^ 3 * x0 * x1 + (1 / 4 : ℝ) * D1 * D2 * cg * s * sh ^ 9 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * cg * s * sh ^ 5 * x0 * x1 + (-1 / 2 : ℝ) * D1 * D2 * cg * s * sh * x0 * x1 + (-1 / 4 : ℝ) * D1 * D2 * cg * s * sh * x1 ^ 2 + (3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh * x0 ^ 2 + (3 / 2 : ℝ) * D1 * Hp * cg * s * sg * sh * x0 * x1 + (3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh * x1 ^ 2) * hisg + ((1 / 4 : ℝ) * D1 * D2 * cg * ch ^ 6 * s * sh * x1 ^ 2 + (3 / 4 : ℝ) * D1 * D2 * cg * ch ^ 4 * s * sh ^ 3 * x1 ^ 2 + (1 / 4 : ℝ) * D1 * D2 * cg * ch ^ 4 * s * sh * x1 ^ 2 + (3 / 4 : ℝ) * D1 * D2 * cg * ch ^ 2 * s * sh ^ 5 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * cg * ch ^ 2 * s * sh ^ 3 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * cg * ch ^ 2 * s * sh * x0 * x1 + (1 / 4 : ℝ) * D1 * D2 * cg * ch ^ 2 * s * sh * x1 ^ 2 + (1 / 4 : ℝ) * D1 * D2 * cg * s * sh ^ 7 * x1 ^ 2 + (1 / 4 : ℝ) * D1 * D2 * cg * s * sh ^ 5 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * cg * s * sh ^ 3 * x0 * x1 + (1 / 4 : ℝ) * D1 * D2 * cg * s * sh ^ 3 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * cg * s * sh * x0 * x1 + (1 / 4 : ℝ) * D1 * D2 * cg * s * sh * x1 ^ 2 + (-1 / 4 : ℝ) * D1 * D2 * ch ^ 7 * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * D2 * ch ^ 5 * s * sg * sh ^ 2 * x1 ^ 2 + (-1 / 4 : ℝ) * D1 * D2 * ch ^ 5 * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * D2 * ch ^ 3 * s * sg * sh ^ 4 * x1 ^ 2 + (-1 / 2 : ℝ) * D1 * D2 * ch ^ 3 * s * sg * sh ^ 2 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * ch ^ 3 * s * sg * x0 * x1 + (-1 / 4 : ℝ) * D1 * D2 * ch ^ 3 * s * sg * x1 ^ 2 + (-1 / 4 : ℝ) * D1 * D2 * ch * s * sg * sh ^ 6 * x1 ^ 2 + (-1 / 4 : ℝ) * D1 * D2 * ch * s * sg * sh ^ 4 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * ch * s * sg * sh ^ 2 * x0 * x1 + (-1 / 4 : ℝ) * D1 * D2 * ch * s * sg * sh ^ 2 * x1 ^ 2 + (1 / 2 : ℝ) * D1 * D2 * ch * s * sg * x0 * x1 + (-1 / 4 : ℝ) * D1 * D2 * ch * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * ch ^ 2 * s * sg * sh * x0 * x1 + (-3 / 4 : ℝ) * D1 * Hp * cg * ch ^ 2 * s * sg * sh * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh ^ 3 * x0 * x1 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh ^ 3 * x1 ^ 2 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh * x0 * x1 + (-3 / 4 : ℝ) * D1 * Hp * cg * s * sg * sh * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch ^ 3 * s * sg * x0 * x1 + (3 / 4 : ℝ) * D2 * Gp * cg * ch ^ 3 * s * sg * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * sh ^ 2 * x0 * x1 + (3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * sh ^ 2 * x1 ^ 2 + (-3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * x0 * x1 + (3 / 4 : ℝ) * D2 * Gp * cg * ch * s * sg * x1 ^ 2) * hhc

/-- `N₁ = s ϱ_A(0) · χ N₂` (the projected end radius of a partial turn). -/
theorem alg_N1 {s c sh ch cg sg chi ich cX sX Pp Pm Fp Gp N D1 r0 m rA iSN : ℝ}
    (hrA : rA = r0 + m * Pm)
    (hm : m = 3 * r0 * cg * iSN)
    (hD1 : D1 = Fp * ch + Gp * cg)
    (hFp : Fp = cX + sX * ich)
    (hGp : Gp = -cX + sX * ich)
    (hr0 : r0 * (2 + c) = 1)
    (hiSN : iSN * (s * N) = 1)
    (hich : ich * chi = 1)
    (hN : N = 2 * Pp * sg + Pm * sh)
    (hPp : Pp = cX + chi * sX)
    (hPm : Pm = cX - chi * sX)
    (hcg : cg = -c * ch + s * sh)
    (hsg : sg = s * ch + c * sh)
    (hsc : c^2 + s^2 = 1)
    (hhc : ch^2 + sh^2 = 1)
    (hchi : chi^2 * (2 - c) = 2 + c) :
    s * rA * N = D1 - 3 * Gp * cg := by
  subst hrA hm hD1 hFp hGp
  have n_r0 : (2 + c) ≠ 0 := by rintro h; rw [h, mul_zero] at hr0; exact zero_ne_one hr0
  have n_iSN : (s * N) ≠ 0 := by rintro h; rw [h, mul_zero] at hiSN; exact zero_ne_one hiSN
  have n_ich : chi ≠ 0 := by rintro h; rw [h, mul_zero] at hich; exact zero_ne_one hich
  have hD : ((2 + c)) ^ 1 * ((s * N)) ^ 1 * (chi) ^ 1 ≠ 0 :=
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 1 n_r0) (pow_ne_zero 1 n_iSN)) (pow_ne_zero 1 n_ich))
  apply mul_right_cancel₀ hD
  linear_combination ((3 : ℝ) * N ^ 2 * Pm * cg * chi * iSN * s ^ 2 + (1 : ℝ) * N ^ 2 * chi * s ^ 2) * hr0 + ((3 : ℝ) * N * Pm * cg * chi * s) * hiSN + ((2 : ℝ) * N * c * cg * s * sX + (-1 : ℝ) * N * c * ch * s * sX + (4 : ℝ) * N * cg * s * sX + (-2 : ℝ) * N * ch * s * sX) * hich + ((1 : ℝ) * N * chi * s ^ 2 + (3 : ℝ) * Pm * cg * chi * s + (1 : ℝ) * Pm * chi * s ^ 2 * sh + (2 : ℝ) * Pp * chi * s ^ 2 * sg + (-2 : ℝ) * c * cX * cg * chi * s + (-1 : ℝ) * c * cX * ch * chi * s + (2 : ℝ) * c * cg * s * sX + (-1 : ℝ) * c * ch * s * sX + (-4 : ℝ) * cX * cg * chi * s + (-2 : ℝ) * cX * ch * chi * s + (4 : ℝ) * cg * s * sX + (-2 : ℝ) * ch * s * sX) * hN + ((6 : ℝ) * Pm * cg * chi * s * sg + (4 : ℝ) * Pm * chi * s ^ 2 * sg * sh + (4 : ℝ) * Pp * chi * s ^ 2 * sg ^ 2 + (-4 : ℝ) * c * cX * cg * chi * s * sg + (-2 : ℝ) * c * cX * ch * chi * s * sg + (4 : ℝ) * c * cg * s * sX * sg + (-2 : ℝ) * c * ch * s * sX * sg + (-8 : ℝ) * cX * cg * chi * s * sg + (-4 : ℝ) * cX * ch * chi * s * sg + (4 : ℝ) * cX * chi * s ^ 2 * sg ^ 2 + (8 : ℝ) * cg * s * sX * sg + (-4 : ℝ) * ch * s * sX * sg + (4 : ℝ) * chi ^ 2 * s ^ 2 * sX * sg ^ 2) * hPp + ((3 : ℝ) * Pm * cg * chi * s * sh + (1 : ℝ) * Pm * chi * s ^ 2 * sh ^ 2 + (-2 : ℝ) * c * cX * cg * chi * s * sh + (-1 : ℝ) * c * cX * ch * chi * s * sh + (2 : ℝ) * c * cg * s * sX * sh + (-1 : ℝ) * c * ch * s * sX * sh + (6 : ℝ) * cX * cg * chi * s * sg + (-1 : ℝ) * cX * cg * chi * s * sh + (-2 : ℝ) * cX * ch * chi * s * sh + (4 : ℝ) * cX * chi * s ^ 2 * sg * sh + (1 : ℝ) * cX * chi * s ^ 2 * sh ^ 2 + (6 : ℝ) * cg * chi ^ 2 * s * sX * sg + (-3 : ℝ) * cg * chi ^ 2 * s * sX * sh + (4 : ℝ) * cg * s * sX * sh + (-2 : ℝ) * ch * s * sX * sh + (4 : ℝ) * chi ^ 2 * s ^ 2 * sX * sg * sh + (-1 : ℝ) * chi ^ 2 * s ^ 2 * sX * sh ^ 2) * hPm + ((-4 : ℝ) * c * cX ^ 2 * chi * s * sg + (-2 : ℝ) * c * cX ^ 2 * chi * s * sh + (-4 : ℝ) * c * cX * chi ^ 2 * s * sX * sg + (2 : ℝ) * c * cX * chi ^ 2 * s * sX * sh + (4 : ℝ) * c * cX * s * sX * sg + (2 : ℝ) * c * cX * s * sX * sh + (4 : ℝ) * c * chi * s * sX ^ 2 * sg + (-2 : ℝ) * c * chi * s * sX ^ 2 * sh + (-2 : ℝ) * cX ^ 2 * chi * s * sg + (-1 : ℝ) * cX ^ 2 * chi * s * sh + (-8 : ℝ) * cX * chi ^ 2 * s * sX * sg + (-2 : ℝ) * cX * chi ^ 2 * s * sX * sh + (8 : ℝ) * cX * s * sX * sg + (4 : ℝ) * cX * s * sX * sh + (-6 : ℝ) * chi ^ 3 * s * sX ^ 2 * sg + (3 : ℝ) * chi ^ 3 * s * sX ^ 2 * sh + (8 : ℝ) * chi * s * sX ^ 2 * sg + (-4 : ℝ) * chi * s * sX ^ 2 * sh) * hcg + ((4 : ℝ) * c ^ 2 * cX ^ 2 * ch * chi * s + (4 : ℝ) * c ^ 2 * cX * ch * chi ^ 2 * s * sX + (-4 : ℝ) * c ^ 2 * cX * ch * s * sX + (-4 : ℝ) * c ^ 2 * ch * chi * s * sX ^ 2 + (6 : ℝ) * c * cX * ch * chi ^ 2 * s * sX + (-10 : ℝ) * c * cX * ch * s * sX + (4 : ℝ) * c * cX * chi ^ 2 * s ^ 2 * sX * sh + (4 : ℝ) * c * cX * s ^ 2 * sX * sh + (6 : ℝ) * c * ch * chi ^ 3 * s * sX ^ 2 + (-10 : ℝ) * c * ch * chi * s * sX ^ 2 + (4 : ℝ) * c * chi ^ 3 * s ^ 2 * sX ^ 2 * sh + (4 : ℝ) * c * chi * s ^ 2 * sX ^ 2 * sh + (4 : ℝ) * cX ^ 2 * ch * chi * s ^ 3 + (-4 : ℝ) * cX ^ 2 * ch * chi * s + (4 : ℝ) * cX ^ 2 * chi * s ^ 2 * sg + (2 : ℝ) * cX ^ 2 * chi * s ^ 2 * sh + (8 : ℝ) * cX * ch * chi ^ 2 * s ^ 3 * sX + (-4 : ℝ) * cX * ch * chi ^ 2 * s * sX + (-4 : ℝ) * cX * ch * s * sX + (8 : ℝ) * cX * chi ^ 2 * s ^ 2 * sX * sg + (-8 : ℝ) * cX * chi ^ 2 * s ^ 2 * sX * sh + (8 : ℝ) * cX * s ^ 2 * sX * sh + (4 : ℝ) * ch * chi ^ 3 * s ^ 3 * sX ^ 2 + (-4 : ℝ) * ch * chi * s * sX ^ 2 + (4 : ℝ) * chi ^ 3 * s ^ 2 * sX ^ 2 * sg + (-10 : ℝ) * chi ^ 3 * s ^ 2 * sX ^ 2 * sh + (8 : ℝ) * chi * s ^ 2 * sX ^ 2 * sh) * hsg + ((-4 : ℝ) * c ^ 2 * cX * ch ^ 2 * chi ^ 2 * sX + (-4 : ℝ) * c ^ 2 * cX * ch ^ 2 * sX + (4 : ℝ) * c ^ 2 * cX * chi ^ 2 * sX * sh ^ 2 + (4 : ℝ) * c ^ 2 * cX * sX * sh ^ 2 + (-4 : ℝ) * c ^ 2 * ch ^ 2 * chi ^ 3 * sX ^ 2 + (-4 : ℝ) * c ^ 2 * ch ^ 2 * chi * sX ^ 2 + (4 : ℝ) * c ^ 2 * chi ^ 3 * sX ^ 2 * sh ^ 2 + (4 : ℝ) * c ^ 2 * chi * sX ^ 2 * sh ^ 2 + (4 : ℝ) * c * cX ^ 2 * ch * chi * s * sh + (6 : ℝ) * c * cX * ch ^ 2 * chi ^ 2 * sX + (-10 : ℝ) * c * cX * ch ^ 2 * sX + (12 : ℝ) * c * cX * ch * chi ^ 2 * s * sX * sh + (4 : ℝ) * c * cX * ch * s * sX * sh + (-6 : ℝ) * c * cX * chi ^ 2 * sX * sh ^ 2 + (10 : ℝ) * c * cX * sX * sh ^ 2 + (6 : ℝ) * c * ch ^ 2 * chi ^ 3 * sX ^ 2 + (-10 : ℝ) * c * ch ^ 2 * chi * sX ^ 2 + (8 : ℝ) * c * ch * chi ^ 3 * s * sX ^ 2 * sh + (4 : ℝ) * c * ch * chi * s * sX ^ 2 * sh + (-10 : ℝ) * c * chi ^ 3 * sX ^ 2 * sh ^ 2 + (6 : ℝ) * c * chi * sX ^ 2 * sh ^ 2 + (4 : ℝ) * cX ^ 2 * ch ^ 2 * chi * s ^ 2 + (2 : ℝ) * cX ^ 2 * ch * chi * s * sh + (8 : ℝ) * cX * ch ^ 2 * chi ^ 2 * s ^ 2 * sX + (4 : ℝ) * cX * ch ^ 2 * chi ^ 2 * sX + (-4 : ℝ) * cX * ch ^ 2 * sX + (-8 : ℝ) * cX * ch * chi ^ 2 * s * sX * sh + (8 : ℝ) * cX * ch * s * sX * sh + (-4 : ℝ) * cX * chi ^ 2 * sX * sh ^ 2 + (4 : ℝ) * cX * sX * sh ^ 2 + (4 : ℝ) * ch ^ 2 * chi ^ 3 * s ^ 2 * sX ^ 2 + (4 : ℝ) * ch ^ 2 * chi ^ 3 * sX ^ 2 + (-4 : ℝ) * ch ^ 2 * chi * sX ^ 2 + (-10 : ℝ) * ch * chi ^ 3 * s * sX ^ 2 * sh + (8 : ℝ) * ch * chi * s * sX ^ 2 * sh + (4 : ℝ) * chi ^ 3 * sX ^ 2 * sh ^ 2 + (-4 : ℝ) * chi * sX ^ 2 * sh ^ 2) * hsc + ((-4 : ℝ) * c ^ 4 * cX * chi ^ 2 * sX + (-4 : ℝ) * c ^ 4 * cX * sX + (-4 : ℝ) * c ^ 4 * chi ^ 3 * sX ^ 2 + (-4 : ℝ) * c ^ 4 * chi * sX ^ 2 + (6 : ℝ) * c ^ 3 * cX * chi ^ 2 * sX + (-10 : ℝ) * c ^ 3 * cX * sX + (10 : ℝ) * c ^ 3 * chi ^ 3 * sX ^ 2 + (-6 : ℝ) * c ^ 3 * chi * sX ^ 2 + (8 : ℝ) * c ^ 2 * cX * chi ^ 2 * sX + (8 : ℝ) * c ^ 2 * chi * sX ^ 2 + (-6 : ℝ) * c * cX * chi ^ 2 * sX + (10 : ℝ) * c * cX * sX + (-10 : ℝ) * c * chi ^ 3 * sX ^ 2 + (6 : ℝ) * c * chi * sX ^ 2 + (-4 : ℝ) * cX * chi ^ 2 * sX + (4 : ℝ) * cX * sX + (4 : ℝ) * chi ^ 3 * sX ^ 2 + (-4 : ℝ) * chi * sX ^ 2) * hhc + ((-8 : ℝ) * c ^ 3 * cX * ch ^ 2 * sX + (4 : ℝ) * c ^ 3 * cX * sX + (-8 : ℝ) * c ^ 3 * ch ^ 2 * chi * sX ^ 2 + (4 : ℝ) * c ^ 3 * chi * sX ^ 2 + (-4 : ℝ) * c ^ 2 * cX * ch ^ 2 * sX + (8 : ℝ) * c ^ 2 * cX * ch * s * sX * sh + (2 : ℝ) * c ^ 2 * cX * sX + (8 : ℝ) * c ^ 2 * ch * chi * s * sX ^ 2 * sh + (-2 : ℝ) * c ^ 2 * chi * sX ^ 2 + (8 : ℝ) * c * cX * ch ^ 2 * sX + (4 : ℝ) * c * cX * ch * s * sX * sh + (-4 : ℝ) * c * cX * sX + (8 : ℝ) * c * ch ^ 2 * chi * sX ^ 2 + (-4 : ℝ) * c * chi * sX ^ 2 + (4 : ℝ) * cX * ch ^ 2 * sX + (-3 : ℝ) * cX * ch * s * sX * sh + (-2 : ℝ) * cX * sX + (-5 : ℝ) * ch * chi * s * sX ^ 2 * sh + (2 : ℝ) * chi * sX ^ 2) * hchi

end PartialQ

end AngledSofa.Obtuse
