import Mathlib

/-!
# Theorem 18.5.2: endpoint algebra

Small polynomial identities used to evaluate the endpoint values of the potential of
`Thm1852Core` (the frame coordinates of `q*` and `η` at `t = 0` and `t = ϰ`, the data `a(0)`,
`b(ϰ)` and the tip `V`). Here `sh = sin(ε/2)`, `ch = cos(ε/2)`, so `cos ε = ch² − sh²` and
`sin ε = 2 sh ch`; the cofactors were computed by reduction modulo the inverse relations and
`sin² + cos² = 1`.
-/

namespace AngledSofa.Obtuse

namespace PartialQ

/-- `e₁(ϰ) · q*(ϰ)`. -/
theorem alg_Uk {S1 C1 qx qy sh ch ich ell : ℝ}
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2))
    (hqx : qx = -(sh * ich) - ell * (ch^2 - sh^2))
    (hqy : qy = -(1 / 2) + ell * (2 * sh * ch))
    (hich : ich * ch = 1)
    (hhc : ch^2 + sh^2 = 1) :
    S1 * qx - C1 * qy = (ch^2 - sh^2) / 2 - 1 := by
  subst hS1 hC1 hqx hqy
  have n_ich : ch ≠ 0 := by rintro h; rw [h, mul_zero] at hich; exact zero_ne_one hich
  have hD : ch ≠ 0 := by simp [n_ich]
  apply mul_right_cancel₀ hD
  linear_combination ((-2 : ℝ) * ch * sh ^ 2) * hich + ((-1 : ℝ) * ch) * hhc

/-- `v₁(ϰ) · q*(ϰ)`. -/
theorem alg_Wk {S1 C1 qx qy sh ch ich ell : ℝ}
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2))
    (hqx : qx = -(sh * ich) - ell * (ch^2 - sh^2))
    (hqy : qy = -(1 / 2) + ell * (2 * sh * ch))
    (hich : ich * ch = 1)
    (hhc : ch^2 + sh^2 = 1) :
    C1 * qx + S1 * qy = ell - sh^3 * ich := by
  subst hS1 hC1 hqx hqy
  have n_ich : ch ≠ 0 := by rintro h; rw [h, mul_zero] at hich; exact zero_ne_one hich
  have hD : ch ≠ 0 := by simp [n_ich]
  apply mul_right_cancel₀ hD
  linear_combination ((1 : ℝ) * ch ^ 2 * sh) * hich + ((1 : ℝ) * ch ^ 3 * ell + (1 : ℝ) * ch * ell * sh ^ 2 + (1 : ℝ) * ch * ell) * hhc

/-- The normalization `a(ϰ) = ½ cos ε` puts `η(ϰ)` on the slide: `e₁(ϰ) · η(ϰ) = 0`. -/
theorem alg_Nk {S1 C1 S C qx qy n1 n2 k a s c iv sh ch ich ell : ℝ}
    (ha : a = S1 * (qx + k * (S1 + S) + n1) - C1 * (qy + k * (-C1 - C) + n2))
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2))
    (hS : S = s * (ch^2 - sh^2) + c * (2 * sh * ch))
    (hC : C = -(c * (ch^2 - sh^2) - s * (2 * sh * ch)))
    (hqx : qx = -(sh * ich) - ell * (ch^2 - sh^2))
    (hqy : qy = -(1 / 2) + ell * (2 * sh * ch))
    (hk : k = (1 - c) * iv^2)
    (hnorm : a = 1 / 2 * (ch^2 - sh^2))
    (hiv : iv * s = 1)
    (hich : ich * ch = 1)
    (hsc : c^2 + s^2 = 1)
    (hhc : ch^2 + sh^2 = 1) :
    S1 * n1 - C1 * n2 = 0 := by
  subst ha hS1 hC1 hS hC hqx hqy hk
  have n_iv : s ≠ 0 := by rintro h; rw [h, mul_zero] at hiv; exact zero_ne_one hiv
  have n_ich : ch ≠ 0 := by rintro h; rw [h, mul_zero] at hich; exact zero_ne_one hich
  have hD : ch*s^2 ≠ 0 := by simp [n_iv, n_ich]
  apply mul_right_cancel₀ hD
  linear_combination ((1 : ℝ) * c ^ 2 * ch ^ 5 * iv * s + (1 : ℝ) * c ^ 2 * ch ^ 5 + (2 : ℝ) * c ^ 2 * ch ^ 3 * iv * s * sh ^ 2 + (2 : ℝ) * c ^ 2 * ch ^ 3 * sh ^ 2 + (1 : ℝ) * c ^ 2 * ch * iv * s * sh ^ 4 + (1 : ℝ) * c ^ 2 * ch * sh ^ 4 + (-1 : ℝ) * ch ^ 5 * iv * s + (-1 : ℝ) * ch ^ 5 + (-2 : ℝ) * ch ^ 3 * iv * s * sh ^ 2 + (-2 : ℝ) * ch ^ 3 * sh ^ 2 + (-1 : ℝ) * ch * iv * s * sh ^ 4 + (-1 : ℝ) * ch * sh ^ 4) * hiv + ((2 : ℝ) * ch * s ^ 2 * sh ^ 2) * hich + ((1 : ℝ) * ch ^ 5 + (2 : ℝ) * ch ^ 3 * sh ^ 2 + (1 : ℝ) * ch * sh ^ 4) * hsc + ((-1 : ℝ) * ch ^ 3 * s ^ 2 + (-1 : ℝ) * ch * s ^ 2 * sh ^ 2) * hhc + ((1 : ℝ) * ch * s ^ 2) * hnorm

/-- `v₁(ϰ) · η(ϰ) = −x₁`. -/
theorem alg_Mk {S1 C1 n1 n2 x1 sh ch : ℝ}
    (hx1 : x1 = n1 * (ch^2 - sh^2) - n2 * (2 * sh * ch))
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2)) :
    C1 * n1 + S1 * n2 = -x1 := by
  subst hx1 hS1 hC1
  ring

/-- `Q₁(ϰ)`. -/
theorem alg_Qxk {S1 C1 qx n1 n2 x1 sh ch ich ell : ℝ}
    (hx1 : x1 = n1 * (ch^2 - sh^2) - n2 * (2 * sh * ch))
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2))
    (hqx : qx = -(sh * ich) - ell * (ch^2 - sh^2))
    (hN : S1 * n1 - C1 * n2 = 0)
    (hhc : ch^2 + sh^2 = 1) :
    qx + n1 = -(sh * ich) - ell * (ch^2 - sh^2) + x1 * (ch^2 - sh^2) := by
  subst hx1 hS1 hC1 hqx
  linear_combination ((-1 : ℝ) * ch ^ 2 * n1 + (-1 : ℝ) * n1 * sh ^ 2 + (-1 : ℝ) * n1) * hhc + ((2 : ℝ) * ch * sh) * hN

/-- `Q₂(ϰ)`. -/
theorem alg_Qyk {S1 C1 qy n1 n2 x1 sh ch ell : ℝ}
    (hx1 : x1 = n1 * (ch^2 - sh^2) - n2 * (2 * sh * ch))
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2))
    (hqy : qy = -(1 / 2) + ell * (2 * sh * ch))
    (hN : S1 * n1 - C1 * n2 = 0)
    (hhc : ch^2 + sh^2 = 1) :
    qy + n2 = -(1 / 2) + ell * (2 * sh * ch) - x1 * (2 * sh * ch) := by
  subst hx1 hS1 hC1 hqy
  linear_combination ((-1 : ℝ) * ch ^ 2 * n2 + (-1 : ℝ) * n2 * sh ^ 2 + (-1 : ℝ) * n2) * hhc + ((1 : ℝ) * ch ^ 2 + (-1 : ℝ) * sh ^ 2) * hN

/-- `a(0)`. -/
theorem alg_a0 {k a s c iv ell x0 : ℝ}
    (ha : a = s * (-ell + k * (s + 0) + x0) - c * (1 / 2 + k * (-c - 1) + 0))
    (hk : k = (1 - c) * iv^2)
    (hiv : iv * s = 1)
    (hsc : c^2 + s^2 = 1) :
    a = 1 - s * ell - c / 2 + s * x0 := by
  subst ha hk
  have n_iv : s ≠ 0 := by rintro h; rw [h, mul_zero] at hiv; exact zero_ne_one hiv
  have hD : s^2 ≠ 0 := by simp [n_iv]
  apply mul_right_cancel₀ hD
  linear_combination ((-1 : ℝ) * c ^ 3 * iv * s + (-1 : ℝ) * c ^ 3 + (-1 : ℝ) * c * iv * s ^ 3 + (1 : ℝ) * c * iv * s + (-1 : ℝ) * c * s ^ 2 + (1 : ℝ) * c + (1 : ℝ) * iv * s ^ 3 + (1 : ℝ) * s ^ 2) * hiv + ((-1 : ℝ) * c) * hsc

/-- `b(ϰ) = c a(ϰ) − s v₁(ϰ) · y(ϰ)`. -/
theorem alg_bk {S1 C1 S C qx qy n1 n2 k a b s c iv sh ch ich ell x1 : ℝ}
    (hb : b = S * (qx + k * (S1 + S) + n1) - C * (qy + k * (-C1 - C) + n2))
    (ha : a = S1 * (qx + k * (S1 + S) + n1) - C1 * (qy + k * (-C1 - C) + n2))
    (hx1 : x1 = n1 * (ch^2 - sh^2) - n2 * (2 * sh * ch))
    (hS1 : S1 = 2 * sh * ch)
    (hC1 : C1 = -(ch^2 - sh^2))
    (hS : S = s * (ch^2 - sh^2) + c * (2 * sh * ch))
    (hC : C = -(c * (ch^2 - sh^2) - s * (2 * sh * ch)))
    (hqx : qx = -(sh * ich) - ell * (ch^2 - sh^2))
    (hqy : qy = -(1 / 2) + ell * (2 * sh * ch))
    (hk : k = (1 - c) * iv^2)
    (hnorm : a = 1 / 2 * (ch^2 - sh^2))
    (hiv : iv * s = 1)
    (hich : ich * ch = 1)
    (hhc : ch^2 + sh^2 = 1) :
    b = c * (ch^2 - sh^2) / 2 - s * ((ell - sh^3 * ich) - (1 - c) * iv^2 * s - x1) := by
  subst hb ha hx1 hS1 hC1 hS hC hqx hqy hk
  have n_iv : s ≠ 0 := by rintro h; rw [h, mul_zero] at hiv; exact zero_ne_one hiv
  have n_ich : ch ≠ 0 := by rintro h; rw [h, mul_zero] at hich; exact zero_ne_one hich
  have hD : ch*s^2 ≠ 0 := by simp [n_iv, n_ich]
  apply mul_right_cancel₀ hD
  linear_combination ((-1 : ℝ) * c * ch ^ 5 * iv * s ^ 3 + (-1 : ℝ) * c * ch ^ 5 * s ^ 2 + (-2 : ℝ) * c * ch ^ 3 * iv * s ^ 3 * sh ^ 2 + (-2 : ℝ) * c * ch ^ 3 * s ^ 2 * sh ^ 2 + (-1 : ℝ) * c * ch * iv * s ^ 3 * sh ^ 4 + (1 : ℝ) * c * ch * iv * s ^ 3 + (-1 : ℝ) * c * ch * s ^ 2 * sh ^ 4 + (1 : ℝ) * c * ch * s ^ 2 + (1 : ℝ) * ch ^ 5 * iv * s ^ 3 + (1 : ℝ) * ch ^ 5 * s ^ 2 + (2 : ℝ) * ch ^ 3 * iv * s ^ 3 * sh ^ 2 + (2 : ℝ) * ch ^ 3 * s ^ 2 * sh ^ 2 + (1 : ℝ) * ch * iv * s ^ 3 * sh ^ 4 + (-1 : ℝ) * ch * iv * s ^ 3 + (1 : ℝ) * ch * s ^ 2 * sh ^ 4 + (-1 : ℝ) * ch * s ^ 2) * hiv + ((-1 : ℝ) * ch ^ 2 * s ^ 3 * sh) * hich + ((-1 : ℝ) * c * ch ^ 3 * s ^ 2 + (-1 : ℝ) * c * ch * s ^ 2 * sh ^ 2 + (-1 : ℝ) * c * ch * s ^ 2 + (-1 : ℝ) * ch ^ 3 * ell * s ^ 3 + (1 : ℝ) * ch ^ 3 * s ^ 2 + (-1 : ℝ) * ch * ell * s ^ 3 * sh ^ 2 + (-1 : ℝ) * ch * ell * s ^ 3 + (1 : ℝ) * ch * s ^ 2 * sh ^ 2 + (1 : ℝ) * ch * s ^ 2) * hhc + ((1 : ℝ) * c * ch * s ^ 2) * hnorm

/-- The tip in the frame of `e₂(ϰ)`. -/
theorem alg_b2 {V0 V1 s c sh ch sg cg Sk Ck a0 b1 b2 : ℝ}
    (hb2 : b2 = V0 * Ck + V1 * Sk)
    (ha0 : a0 = V0 * s - V1 * c)
    (hb1 : b1 = V0 * c + V1 * s)
    (hSk : Sk = s * (ch^2 - sh^2) + c * (2 * sh * ch))
    (hCk : Ck = -(c * (ch^2 - sh^2) - s * (2 * sh * ch)))
    (hsg : sg = s * ch + c * sh)
    (hcg : cg = s * sh - c * ch)
    (hsc : c^2 + s^2 = 1) :
    b2 = a0 * (2 * sg * cg) + b1 * (sg^2 - cg^2) := by
  subst hb2 ha0 hb1 hSk hCk hsg hcg
  linear_combination ((1 : ℝ) * V0 * c * ch ^ 2 + (-1 : ℝ) * V0 * c * sh ^ 2 + (-2 : ℝ) * V0 * ch * s * sh + (-2 : ℝ) * V1 * c * ch * sh + (-1 : ℝ) * V1 * ch ^ 2 * s + (1 : ℝ) * V1 * s * sh ^ 2) * hsc

/-- The tip in the frame of `e₁(0)`. -/
theorem alg_b1 {V0 V1 s c sh ch sg cg isg icg Sk Ck a0 bk b1 : ℝ}
    (hb1 : b1 = V0 * c + V1 * s)
    (ha0 : a0 = V0 * s - V1 * c)
    (hbk : bk = V0 * Sk - V1 * Ck)
    (hSk : Sk = s * (ch^2 - sh^2) + c * (2 * sh * ch))
    (hCk : Ck = -(c * (ch^2 - sh^2) - s * (2 * sh * ch)))
    (hisg : isg * sg = 1)
    (hicg : icg * cg = 1)
    (hsg : sg = s * ch + c * sh)
    (hcg : cg = s * sh - c * ch)
    (hsc : c^2 + s^2 = 1) :
    b1 = (a0 * (sg^2 - cg^2) - bk) * isg * icg / 2 := by
  subst hb1 ha0 hbk hSk hCk
  have n_isg : sg ≠ 0 := by rintro h; rw [h, mul_zero] at hisg; exact zero_ne_one hisg
  have n_icg : cg ≠ 0 := by rintro h; rw [h, mul_zero] at hicg; exact zero_ne_one hicg
  have hD : cg*sg ≠ 0 := by simp [n_isg, n_icg]
  apply mul_right_cancel₀ hD
  linear_combination ((1 : ℝ) * V0 * c * cg * ch * icg * sh + (1 / 2 : ℝ) * V0 * cg ^ 3 * icg * s + (1 / 2 : ℝ) * V0 * cg * ch ^ 2 * icg * s + (-1 / 2 : ℝ) * V0 * cg * icg * s * sg ^ 2 + (-1 / 2 : ℝ) * V0 * cg * icg * s * sh ^ 2 + (-1 / 2 : ℝ) * V1 * c * cg ^ 3 * icg + (1 / 2 : ℝ) * V1 * c * cg * ch ^ 2 * icg + (1 / 2 : ℝ) * V1 * c * cg * icg * sg ^ 2 + (-1 / 2 : ℝ) * V1 * c * cg * icg * sh ^ 2 + (-1 : ℝ) * V1 * cg * ch * icg * s * sh) * hisg + ((1 : ℝ) * V0 * c * ch * sh + (1 / 2 : ℝ) * V0 * cg ^ 2 * s + (1 / 2 : ℝ) * V0 * ch ^ 2 * s + (-1 / 2 : ℝ) * V0 * s * sg ^ 2 + (-1 / 2 : ℝ) * V0 * s * sh ^ 2 + (-1 / 2 : ℝ) * V1 * c * cg ^ 2 + (1 / 2 : ℝ) * V1 * c * ch ^ 2 + (1 / 2 : ℝ) * V1 * c * sg ^ 2 + (-1 / 2 : ℝ) * V1 * c * sh ^ 2 + (-1 : ℝ) * V1 * ch * s * sh) * hicg + ((1 : ℝ) * V0 * c * cg + (-1 / 2 : ℝ) * V0 * c * s * sh + (-1 / 2 : ℝ) * V0 * ch * s ^ 2 + (-1 / 2 : ℝ) * V0 * s * sg + (1 / 2 : ℝ) * V1 * c ^ 2 * sh + (1 / 2 : ℝ) * V1 * c * ch * s + (1 / 2 : ℝ) * V1 * c * sg + (1 : ℝ) * V1 * cg * s) * hsg + ((1 : ℝ) * V0 * c ^ 2 * sh + (1 / 2 : ℝ) * V0 * c * ch * s + (1 / 2 : ℝ) * V0 * cg * s + (1 / 2 : ℝ) * V0 * s ^ 2 * sh + (1 / 2 : ℝ) * V1 * c ^ 2 * ch + (-1 / 2 : ℝ) * V1 * c * cg + (1 / 2 : ℝ) * V1 * c * s * sh + (1 : ℝ) * V1 * ch * s ^ 2) * hcg + ((-1 : ℝ) * V0 * c * ch * sh + (-1 / 2 : ℝ) * V0 * ch ^ 2 * s + (1 / 2 : ℝ) * V0 * s * sh ^ 2 + (-1 / 2 : ℝ) * V1 * c * ch ^ 2 + (1 / 2 : ℝ) * V1 * c * sh ^ 2 + (1 : ℝ) * V1 * ch * s * sh) * hsc

end PartialQ

end AngledSofa.Obtuse
