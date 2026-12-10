import Mathlib

/-!
# The numerical core of Lemma 16.4.1

The proof of `S_L > 0` (Lemma 16.4.1) ends with an explicit inequality between functions of the
angle and the length. Here we state it with `a = -cos θ ∈ [0, 7/20)`, `s = sin θ`,
`t = a/s = -cot θ` and the length `L`, through the bounds

* `r₂ = (L/2)/(s(1 - L²/6) - L²/(6s))` on `u_L/g_*`,
* `q₂ = (L/2 + r₂ L²/(12 s))/(1 - L²/6)` on `(1 - V)/g_*`,
* `ρ = r₂ + q₂/(2s)`, `κ_B = 1 + M r₂/(2s)` with `M = L + t² L³/3`, and
* `A₀ = (14/55)(1 - t L)(L/2 - 5L³/96)/s`,

and prove `G₀ = A₀ - (1 - a)(T - L) κ_B + s(1 - ρ) > 0` and
`B_r = 1/2 - (1/2 - a) ρ - (1 - 4a²)/(4s²) · s (T - L) ≥ 0` for `T = π/4 + t/2`, on the range
`0 < L ≤ T - 4a/(11 s)` (`numeric_core`). The proof splits the range into rectangles and bounds
each function on each rectangle by its values at corners (each function is monotone in each
variable); the corner values are checked by `norm_num`.

The file depends only on Mathlib.
-/

noncomputable section

namespace AngledSofa.PivotNum

open Real

def Dr (L s : ℝ) : ℝ := s * (1 - L ^ 2 / 6) - L ^ 2 / (6 * s)
def r2B (L s : ℝ) : ℝ := (L / 2) / Dr L s
def q2B (L s : ℝ) : ℝ := (L / 2 + r2B L s * L ^ 2 / (12 * s)) / (1 - L ^ 2 / 6)
def rhoB (L s : ℝ) : ℝ := r2B L s + q2B L s / (2 * s)
def MB (L t : ℝ) : ℝ := L + t ^ 2 * L ^ 3 / 3
def kBB (L s t : ℝ) : ℝ := 1 + MB L t * r2B L s / (2 * s)
def A0B (L s t : ℝ) : ℝ := 14 / 55 * (1 - t * L) * (L / 2 - 5 * L ^ 3 / 96) / s
def TB (t : ℝ) : ℝ := π / 4 + t / 2
def G0B (a L s t : ℝ) : ℝ := A0B L s t - (1 - a) * (TB t - L) * kBB L s t + s * (1 - rhoB L s)
def BrB (a L s t : ℝ) : ℝ :=
  1 / 2 - (1 / 2 - a) * rhoB L s - (1 - 4 * a ^ 2) / (4 * s ^ 2) * s * (TB t - L)

/-- The lower bound for `G₀` on a rectangle. -/
def GLo (a0 a1 L0 L1 sl su : ℝ) : ℝ :=
  14 / 55 * (1 - a1 / sl * L1) * (L0 / 2 - 5 * L0 ^ 3 / 96) / su -
    (1 - a0) * (3.1416 / 4 + a1 / sl / 2 - L0) * kBB L1 sl (a1 / sl) + sl * (1 - rhoB L1 sl)

/-- The lower bound for `B_r` on a rectangle. -/
def BLo (a0 a1 L0 L1 sl su : ℝ) : ℝ :=
  1 / 2 - (1 / 2 - a0) * rhoB L1 sl - (1 - 4 * a0 ^ 2) / (4 * sl ^ 2) * su *
    (3.1416 / 4 + a1 / sl / 2 - L0)

section Mono

variable {L L1 s sl : ℝ}

theorem Dr_le (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (_hs1 : s ≤ 1) (hL1 : L1 ≤ 1) :
    Dr L1 sl ≤ Dr L s := by
  unfold Dr
  have hs0 : 0 < s := lt_of_lt_of_le hsl hs
  have h1 : L ^ 2 ≤ L1 ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hL2 : L1 ^ 2 ≤ 1 := by nlinarith
  have h2 : L ^ 2 / (6 * s) ≤ L ^ 2 / (6 * sl) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have h3 : L ^ 2 / (6 * sl) ≤ L1 ^ 2 / (6 * sl) := div_le_div_of_nonneg_right h1 (by positivity)
  have h4 : 0 ≤ (s - sl) * (1 - L ^ 2 / 6) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ sl * (L1 ^ 2 - L ^ 2) := mul_nonneg hsl.le (by linarith)
  nlinarith

theorem r2B_le (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : r2B L s ≤ r2B L1 sl :=
  div_le_div₀ (by linarith) (by linarith) hD (Dr_le hL0 hL hsl hs hs1 hL1)

theorem r2B_nonneg (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : 0 ≤ r2B L s :=
  div_nonneg (by linarith) (hD.le.trans (Dr_le hL0 hL hsl hs hs1 hL1))

theorem q2B_le (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : q2B L s ≤ q2B L1 sl := by
  have hs0 : 0 < s := lt_of_lt_of_le hsl hs
  have hr := r2B_le hL0 hL hsl hs hs1 hL1 hD
  have hr0 := r2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  have h1 : L ^ 2 ≤ L1 ^ 2 := pow_le_pow_left₀ hL0 hL 2
  have hL1sq : L1 ^ 2 ≤ 1 := by nlinarith
  have hr1 : 0 ≤ r2B L1 sl := hr0.trans hr
  have hn : 0 ≤ r2B L1 sl * L1 ^ 2 / (12 * sl) := div_nonneg (mul_nonneg hr1 (sq_nonneg _)) (by positivity)
  refine div_le_div₀ (by linarith) ?_ (by nlinarith) (by nlinarith)
  have e1 : r2B L s * L ^ 2 / (12 * s) ≤ r2B L1 sl * L1 ^ 2 / (12 * sl) := by
    have : r2B L s * L ^ 2 ≤ r2B L1 sl * L1 ^ 2 := mul_le_mul hr h1 (sq_nonneg _) hr1
    exact div_le_div₀ (mul_nonneg hr1 (sq_nonneg _)) this (by positivity) (by linarith)
  linarith

theorem q2B_nonneg (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : 0 ≤ q2B L s := by
  have hs0 : 0 < s := lt_of_lt_of_le hsl hs
  have hr0 := r2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  have : L ^ 2 ≤ 1 := by nlinarith
  unfold q2B
  exact div_nonneg (by positivity) (by nlinarith)

theorem rhoB_le (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : rhoB L s ≤ rhoB L1 sl := by
  have hq := q2B_le hL0 hL hsl hs hs1 hL1 hD
  have hq0 := q2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  have : q2B L s / (2 * s) ≤ q2B L1 sl / (2 * sl) :=
    div_le_div₀ (hq0.trans hq) hq (by positivity) (by linarith)
  unfold rhoB
  linarith [r2B_le hL0 hL hsl hs hs1 hL1 hD]

theorem rhoB_nonneg (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : 0 ≤ rhoB L s := by
  have hs0 : 0 < s := lt_of_lt_of_le hsl hs
  have := q2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  have := r2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  unfold rhoB
  positivity

theorem kBB_le {t th : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) (ht0 : 0 ≤ t) (ht : t ≤ th) :
    kBB L s t ≤ kBB L1 sl th := by
  have hs0 : 0 < s := lt_of_lt_of_le hsl hs
  have hr := r2B_le hL0 hL hsl hs hs1 hL1 hD
  have hr0 := r2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  have hM : MB L t ≤ MB L1 th := by
    unfold MB
    have : t ^ 2 ≤ th ^ 2 := pow_le_pow_left₀ ht0 ht 2
    have : L ^ 3 ≤ L1 ^ 3 := pow_le_pow_left₀ hL0 hL 3
    have : t ^ 2 * L ^ 3 ≤ th ^ 2 * L1 ^ 3 := mul_le_mul (by assumption) this (by positivity)
      (by positivity)
    linarith
  have hM0 : 0 ≤ MB L t := by unfold MB; positivity
  have : MB L t * r2B L s / (2 * s) ≤ MB L1 th * r2B L1 sl / (2 * sl) :=
    div_le_div₀ (mul_nonneg (hM0.trans hM) (hr0.trans hr)) (mul_le_mul hM hr hr0 (hM0.trans hM))
      (by positivity) (by linarith)
  unfold kBB
  linarith

theorem kBB_nonneg {t : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ L1) (hsl : 0 < sl) (hs : sl ≤ s) (hs1 : s ≤ 1)
    (hL1 : L1 ≤ 1) (hD : 0 < Dr L1 sl) : 0 ≤ kBB L s t := by
  have hs0 : 0 < s := lt_of_lt_of_le hsl hs
  have := r2B_nonneg hL0 hL hsl hs hs1 hL1 hD
  unfold kBB MB
  positivity

end Mono

/-- **A rectangle on which `G₀ > 0` and `B_r ≥ 0`.** -/
theorem cell_pos {a0 a1 L0 L1 sl su : ℝ} (ha0 : 0 ≤ a0) (ha1 : a1 ≤ 7 / 20) (hL0 : 0 ≤ L0)
    (hL1 : L1 ≤ 1) (hsl0 : 0 < sl) (hsl : sl ^ 2 ≤ 1 - a1 ^ 2) (hsu0 : 0 < su)
    (hsu : 1 - a0 ^ 2 ≤ su ^ 2) (hD : 0 < Dr L1 sl) (htl : a1 / sl * L1 ≤ 1)
    (hL03 : 5 * L0 ^ 2 ≤ 48) (hrho : rhoB L1 sl ≤ 1) (hG : 0 < GLo a0 a1 L0 L1 sl su)
    (hB : 0 ≤ BLo a0 a1 L0 L1 sl su) {a L s : ℝ} (ha : a0 ≤ a) (ha' : a ≤ a1) (hL : L0 ≤ L)
    (hL' : L ≤ L1) (hs0 : 0 < s) (hs : s ^ 2 = 1 - a ^ 2) (hT : L ≤ TB (a / s)) :
    0 < G0B a L s (a / s) ∧ 0 ≤ BrB a L s (a / s) ∧ 0 < Dr L s ∧ rhoB L s ≤ 1 := by
  have hLnn : 0 ≤ L := hL0.trans hL
  have ha00 : 0 ≤ a := ha0.trans ha
  -- `sl ≤ s ≤ su`, `s ≤ 1`
  have hsls : sl ≤ s := by
    have : sl ^ 2 ≤ s ^ 2 := by rw [hs]; nlinarith
    exact (pow_le_pow_iff_left₀ hsl0.le hs0.le (by norm_num)).mp this
  have hssu : s ≤ su := by
    have : s ^ 2 ≤ su ^ 2 := by rw [hs]; nlinarith
    exact (pow_le_pow_iff_left₀ hs0.le hsu0.le (by norm_num)).mp this
  have hs1 : s ≤ 1 := by nlinarith
  have ht0 : 0 ≤ a / s := div_nonneg ha00 hs0.le
  have ht : a / s ≤ a1 / sl := div_le_div₀ (by linarith) ha' hsl0 hsls
  have hρ := rhoB_le hLnn hL' hsl0 hsls hs1 hL1 hD
  have hρ0 := rhoB_nonneg hLnn hL' hsl0 hsls hs1 hL1 hD
  have hk := kBB_le hLnn hL' hsl0 hsls hs1 hL1 hD ht0 ht
  have hk0 := kBB_nonneg (t := a / s) hLnn hL' hsl0 hsls hs1 hL1 hD
  have hTh : TB (a / s) - L ≤ 3.1416 / 4 + a1 / sl / 2 - L0 := by
    unfold TB; linarith [Real.pi_lt_d4]
  have hT0 : 0 ≤ TB (a / s) - L := by linarith
  refine ⟨?_, ?_, hD.trans_le (Dr_le hLnn hL' hsl0 hsls hs1 hL1), hρ.trans hrho⟩
  · -- `A₀ ≥ A₀(lo)`
    have hA : 14 / 55 * (1 - a1 / sl * L1) * (L0 / 2 - 5 * L0 ^ 3 / 96) / su ≤ A0B L s (a / s) := by
      unfold A0B
      have h1 : 0 ≤ 1 - a1 / sl * L1 := by linarith
      have h1' : 1 - a1 / sl * L1 ≤ 1 - a / s * L := by
        have : a / s * L ≤ a1 / sl * L1 :=
          mul_le_mul ht hL' hLnn (div_nonneg (by linarith) hsl0.le)
        linarith
      have h2 : 0 ≤ L0 / 2 - 5 * L0 ^ 3 / 96 := by
        have : 0 ≤ L0 * (48 - 5 * L0 ^ 2) := mul_nonneg hL0 (by linarith)
        linarith
      have h2' : L0 / 2 - 5 * L0 ^ 3 / 96 ≤ L / 2 - 5 * L ^ 3 / 96 := by
        have e : L ^ 2 + L * L0 + L0 ^ 2 ≤ 3 := by nlinarith
        have : 0 ≤ (L - L0) * (48 - 5 * (L ^ 2 + L * L0 + L0 ^ 2)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have h1'' : 0 ≤ 1 - a / s * L := le_trans h1 h1'
      have h3 : 14 / 55 * (1 - a1 / sl * L1) * (L0 / 2 - 5 * L0 ^ 3 / 96) ≤
          14 / 55 * (1 - a / s * L) * (L / 2 - 5 * L ^ 3 / 96) := by
        have := mul_le_mul h1' h2' h2 h1''
        linarith
      have h4 : 0 ≤ 14 / 55 * (1 - a1 / sl * L1) * (L0 / 2 - 5 * L0 ^ 3 / 96) :=
        mul_nonneg (mul_nonneg (by norm_num) h1) h2
      exact div_le_div₀ (h4.trans h3) h3 hs0 hssu
    have hK : (1 - a) * (TB (a / s) - L) * kBB L s (a / s) ≤
        (1 - a0) * (3.1416 / 4 + a1 / sl / 2 - L0) * kBB L1 sl (a1 / sl) := by
      have e1 : (1 - a) * (TB (a / s) - L) ≤ (1 - a0) * (3.1416 / 4 + a1 / sl / 2 - L0) :=
        mul_le_mul (by linarith) hTh hT0 (by linarith)
      exact mul_le_mul e1 hk hk0 (mul_nonneg (by linarith) (hT0.trans hTh))
    have hS : sl * (1 - rhoB L1 sl) ≤ s * (1 - rhoB L s) :=
      mul_le_mul hsls (by linarith) (by linarith) hs0.le
    unfold G0B
    unfold GLo at hG
    linarith
  · have h1 : (1 / 2 - a) * rhoB L s ≤ (1 / 2 - a0) * rhoB L1 sl :=
      mul_le_mul (by linarith) hρ hρ0 (by linarith)
    have h2 : (1 - 4 * a ^ 2) / (4 * s ^ 2) * s * (TB (a / s) - L) ≤
        (1 - 4 * a0 ^ 2) / (4 * sl ^ 2) * su * (3.1416 / 4 + a1 / sl / 2 - L0) := by
      have q1 : a ^ 2 ≤ (7 / 20) ^ 2 := pow_le_pow_left₀ ha00 (by linarith) 2
      have q2 : a0 ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ ha0 ha 2
      have q3 : sl ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hsl0.le hsls 2
      have e1 : (1 - 4 * a ^ 2) / (4 * s ^ 2) ≤ (1 - 4 * a0 ^ 2) / (4 * sl ^ 2) :=
        div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
      have e0 : 0 ≤ (1 - 4 * a ^ 2) / (4 * s ^ 2) := div_nonneg (by linarith) (by positivity)
      have e2 := mul_le_mul e1 hssu hs0.le (e0.trans e1)
      exact mul_le_mul e2 hTh hT0 (mul_nonneg (e0.trans e1) hsu0.le)
    unfold BrB
    unfold BLo at hB
    linarith

/-- **An empty rectangle**: no `L ≥ L0` satisfies `L ≤ T - 4a/(11 s)`. -/
theorem cell_empty {a0 a1 L0 sl su : ℝ} (ha0 : 0 ≤ a0) (hsl0 : 0 < sl) (hsl : sl ^ 2 ≤ 1 - a1 ^ 2)
    (hsu0 : 0 < su) (hsu : 1 - a0 ^ 2 ≤ su ^ 2)
    (hE : 3.1416 / 4 + a1 / sl / 2 - 4 * a0 / (11 * su) < L0) {a L s : ℝ} (ha : a0 ≤ a)
    (ha' : a ≤ a1) (hL : L0 ≤ L) (hs0 : 0 < s) (hs : s ^ 2 = 1 - a ^ 2)
    (hT : L ≤ TB (a / s) - 4 * a / (11 * s)) : False := by
  have ha00 : 0 ≤ a := ha0.trans ha
  have hsls : sl ≤ s := by
    have : sl ^ 2 ≤ s ^ 2 := by rw [hs]; nlinarith
    exact (pow_le_pow_iff_left₀ hsl0.le hs0.le (by norm_num)).mp this
  have hssu : s ≤ su := by
    have : s ^ 2 ≤ su ^ 2 := by rw [hs]; nlinarith
    exact (pow_le_pow_iff_left₀ hs0.le hsu0.le (by norm_num)).mp this
  have ht : a / s ≤ a1 / sl := div_le_div₀ (by linarith) ha' hsl0 hsls
  have h4 : 4 * a0 / (11 * su) ≤ 4 * a / (11 * s) :=
    div_le_div₀ (by linarith) (by linarith) (by positivity) (by linarith)
  unfold TB at hT
  linarith [Real.pi_lt_d4]


/-- The conclusion of the numerical core at one point `(a, L)`. -/
def Good (a L : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ^ 2 = 1 - a ^ 2 → L ≤ TB (a / s) - 4 * a / (11 * s) →
    0 < G0B a L s (a / s) ∧ 0 ≤ BrB a L s (a / s) ∧ 0 < Dr L s ∧ rhoB L s ≤ 1

/-- `Good` on a closed rectangle. -/
def GoodBox (a0 a1 L0 L1 : ℝ) : Prop :=
  ∀ a L : ℝ, a0 ≤ a → a ≤ a1 → L0 ≤ L → L ≤ L1 → Good a L

theorem split4 {a0 a1 L0 L1 : ℝ} (am Lm : ℝ) (h1 : GoodBox a0 am L0 Lm) (h2 : GoodBox a0 am Lm L1)
    (h3 : GoodBox am a1 L0 Lm) (h4 : GoodBox am a1 Lm L1) : GoodBox a0 a1 L0 L1 := by
  intro a L ha ha' hL hL'
  rcases le_total a am with h | h <;> rcases le_total L Lm with h' | h'
  · exact h1 a L ha h hL h'
  · exact h2 a L ha h h' hL'
  · exact h3 a L h ha' hL h'
  · exact h4 a L h ha' h' hL'

theorem box_pos {a0 a1 L0 L1 sl su : ℝ}
    (h : 0 ≤ a0 ∧ a1 ≤ 7 / 20 ∧ 0 ≤ L0 ∧ L1 ≤ 1 ∧ 0 < sl ∧ sl ^ 2 ≤ 1 - a1 ^ 2 ∧ 0 < su ∧
      1 - a0 ^ 2 ≤ su ^ 2 ∧ 0 < Dr L1 sl ∧ a1 / sl * L1 ≤ 1 ∧ 5 * L0 ^ 2 ≤ 48 ∧
      rhoB L1 sl ≤ 1 ∧ 0 < GLo a0 a1 L0 L1 sl su ∧ 0 ≤ BLo a0 a1 L0 L1 sl su) :
    GoodBox a0 a1 L0 L1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  intro a L ha ha' hL hL' s hs0 hs hT
  have hsa : 0 ≤ 4 * a / (11 * s) := div_nonneg (by linarith) (by positivity)
  exact cell_pos h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ha ha' hL hL' hs0 hs (by linarith)

theorem box_empty {a0 a1 L0 L1 sl su : ℝ}
    (h : 0 ≤ a0 ∧ 0 < sl ∧ sl ^ 2 ≤ 1 - a1 ^ 2 ∧ 0 < su ∧ 1 - a0 ^ 2 ≤ su ^ 2 ∧
      3.1416 / 4 + a1 / sl / 2 - 4 * a0 / (11 * su) < L0) :
    GoodBox a0 a1 L0 L1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  intro a L ha ha' hL _ s hs0 hs hT
  exact (cell_empty h1 h2 h3 h4 h5 h6 ha ha' hL hs0 hs hT).elim

theorem leaf0 : GoodBox (0 : ℝ) (7 / 160 : ℝ) (0 : ℝ) (1 / 8 : ℝ) :=
  box_pos (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf1 : GoodBox (0 : ℝ) (7 / 160 : ℝ) (1 / 8 : ℝ) (1 / 4 : ℝ) :=
  box_pos (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf2 : GoodBox (7 / 160 : ℝ) (7 / 80 : ℝ) (0 : ℝ) (1 / 8 : ℝ) :=
  box_pos (sl := (9961 / 10000 : ℝ)) (su := (9991 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf3 : GoodBox (7 / 160 : ℝ) (7 / 80 : ℝ) (1 / 8 : ℝ) (1 / 4 : ℝ) :=
  box_pos (sl := (9961 / 10000 : ℝ)) (su := (9991 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf4 : GoodBox (0 : ℝ) (7 / 80 : ℝ) (1 / 4 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (9961 / 10000 : ℝ)) (su := (1 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf5 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (0 : ℝ) (1 / 8 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf6 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (1 / 8 : ℝ) (1 / 4 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf7 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (0 : ℝ) (1 / 8 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf8 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (1 / 8 : ℝ) (1 / 4 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf9 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (1 / 4 : ℝ) (3 / 8 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf10 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (3 / 8 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf11 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (1 / 4 : ℝ) (3 / 8 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf12 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (3 / 8 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf13 : GoodBox (0 : ℝ) (7 / 160 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf14 : GoodBox (0 : ℝ) (7 / 160 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf15 : GoodBox (7 / 160 : ℝ) (7 / 80 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (9961 / 10000 : ℝ)) (su := (9991 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf16 : GoodBox (7 / 160 : ℝ) (7 / 80 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (9961 / 10000 : ℝ)) (su := (9991 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf17 : GoodBox (0 : ℝ) (7 / 160 : ℝ) (3 / 4 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf18 : GoodBox (0 : ℝ) (7 / 160 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num)

theorem leaf19 : GoodBox (7 / 160 : ℝ) (7 / 80 : ℝ) (3 / 4 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (9961 / 10000 : ℝ)) (su := (9991 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf20 : GoodBox (7 / 160 : ℝ) (7 / 80 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (9961 / 10000 : ℝ)) (su := (9991 / 10000 : ℝ)) (by norm_num)

theorem leaf21 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf22 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf23 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf24 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf25 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (3 / 4 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf26 : GoodBox (7 / 80 : ℝ) (21 / 160 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (9913 / 10000 : ℝ)) (su := (4981 / 5000 : ℝ)) (by norm_num)

theorem leaf27 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (3 / 4 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf28 : GoodBox (21 / 160 : ℝ) (7 / 40 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (1969 / 2000 : ℝ)) (su := (4957 / 5000 : ℝ)) (by norm_num)

theorem leaf29 : GoodBox (7 / 40 : ℝ) (21 / 80 : ℝ) (0 : ℝ) (1 / 4 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf30 : GoodBox (7 / 40 : ℝ) (7 / 32 : ℝ) (1 / 4 : ℝ) (3 / 8 : ℝ) :=
  box_pos (sl := (9757 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf31 : GoodBox (7 / 40 : ℝ) (7 / 32 : ℝ) (3 / 8 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (9757 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf32 : GoodBox (7 / 32 : ℝ) (21 / 80 : ℝ) (1 / 4 : ℝ) (3 / 8 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf33 : GoodBox (7 / 32 : ℝ) (21 / 80 : ℝ) (3 / 8 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf34 : GoodBox (21 / 80 : ℝ) (7 / 20 : ℝ) (0 : ℝ) (1 / 4 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf35 : GoodBox (21 / 80 : ℝ) (49 / 160 : ℝ) (1 / 4 : ℝ) (3 / 8 : ℝ) :=
  box_pos (sl := (9519 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf36 : GoodBox (21 / 80 : ℝ) (49 / 160 : ℝ) (3 / 8 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (9519 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf37 : GoodBox (49 / 160 : ℝ) (7 / 20 : ℝ) (1 / 4 : ℝ) (3 / 8 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf38 : GoodBox (49 / 160 : ℝ) (7 / 20 : ℝ) (3 / 8 : ℝ) (1 / 2 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf39 : GoodBox (7 / 40 : ℝ) (7 / 32 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (9757 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf40 : GoodBox (7 / 40 : ℝ) (7 / 32 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (9757 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf41 : GoodBox (7 / 32 : ℝ) (21 / 80 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf42 : GoodBox (7 / 32 : ℝ) (21 / 80 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf43 : GoodBox (7 / 40 : ℝ) (7 / 32 : ℝ) (3 / 4 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (9757 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf44 : GoodBox (7 / 40 : ℝ) (7 / 32 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (9757 / 10000 : ℝ)) (su := (4923 / 5000 : ℝ)) (by norm_num)

theorem leaf45 : GoodBox (7 / 32 : ℝ) (77 / 320 : ℝ) (3 / 4 : ℝ) (13 / 16 : ℝ) :=
  box_pos (sl := (4853 / 5000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf46 : GoodBox (7 / 32 : ℝ) (77 / 320 : ℝ) (13 / 16 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (4853 / 5000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf47 : GoodBox (77 / 320 : ℝ) (21 / 80 : ℝ) (3 / 4 : ℝ) (13 / 16 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (9707 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf48 : GoodBox (77 / 320 : ℝ) (21 / 80 : ℝ) (13 / 16 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (9649 / 10000 : ℝ)) (su := (9707 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf49 : GoodBox (7 / 32 : ℝ) (21 / 80 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (9649 / 10000 : ℝ)) (su := (4879 / 5000 : ℝ)) (by norm_num)

theorem leaf50 : GoodBox (21 / 80 : ℝ) (49 / 160 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (9519 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf51 : GoodBox (21 / 80 : ℝ) (49 / 160 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (9519 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf52 : GoodBox (49 / 160 : ℝ) (7 / 20 : ℝ) (1 / 2 : ℝ) (5 / 8 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf53 : GoodBox (49 / 160 : ℝ) (7 / 20 : ℝ) (5 / 8 : ℝ) (3 / 4 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf54 : GoodBox (21 / 80 : ℝ) (91 / 320 : ℝ) (3 / 4 : ℝ) (13 / 16 : ℝ) :=
  box_pos (sl := (9587 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf55 : GoodBox (21 / 80 : ℝ) (91 / 320 : ℝ) (13 / 16 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (9587 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf56 : GoodBox (91 / 320 : ℝ) (49 / 160 : ℝ) (3 / 4 : ℝ) (13 / 16 : ℝ) :=
  box_pos (sl := (9519 / 10000 : ℝ)) (su := (2397 / 2500 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf57 : GoodBox (91 / 320 : ℝ) (49 / 160 : ℝ) (13 / 16 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (9519 / 10000 : ℝ)) (su := (2397 / 2500 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf58 : GoodBox (21 / 80 : ℝ) (49 / 160 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (9519 / 10000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num)

theorem leaf59 : GoodBox (49 / 160 : ℝ) (21 / 64 : ℝ) (3 / 4 : ℝ) (13 / 16 : ℝ) :=
  box_pos (sl := (4723 / 5000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf60 : GoodBox (49 / 160 : ℝ) (21 / 64 : ℝ) (13 / 16 : ℝ) (7 / 8 : ℝ) :=
  box_pos (sl := (4723 / 5000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf61 : GoodBox (21 / 64 : ℝ) (7 / 20 : ℝ) (3 / 4 : ℝ) (13 / 16 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (9447 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf62 : GoodBox (21 / 64 : ℝ) (217 / 640 : ℝ) (13 / 16 : ℝ) (27 / 32 : ℝ) :=
  box_pos (sl := (9407 / 10000 : ℝ)) (su := (9447 / 10000 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf63 : GoodBox (21 / 64 : ℝ) (217 / 640 : ℝ) (27 / 32 : ℝ) (7 / 8 : ℝ) :=
  box_empty (sl := (9407 / 10000 : ℝ)) (su := (9447 / 10000 : ℝ)) (by norm_num)

theorem leaf64 : GoodBox (217 / 640 : ℝ) (7 / 20 : ℝ) (13 / 16 : ℝ) (27 / 32 : ℝ) :=
  box_pos (sl := (9367 / 10000 : ℝ)) (su := (588 / 625 : ℝ)) (by norm_num [GLo, BLo, kBB, MB, rhoB, q2B, r2B, Dr])

theorem leaf65 : GoodBox (217 / 640 : ℝ) (7 / 20 : ℝ) (27 / 32 : ℝ) (7 / 8 : ℝ) :=
  box_empty (sl := (9367 / 10000 : ℝ)) (su := (588 / 625 : ℝ)) (by norm_num)

theorem leaf66 : GoodBox (49 / 160 : ℝ) (7 / 20 : ℝ) (7 / 8 : ℝ) (1 : ℝ) :=
  box_empty (sl := (9367 / 10000 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num)

theorem goodBox_main : GoodBox 0 (7 / 20) 0 1 :=
  (split4 (7 / 40 : ℝ) (1 / 2 : ℝ)
    (split4 (7 / 80 : ℝ) (1 / 4 : ℝ)
      (split4 (7 / 160 : ℝ) (1 / 8 : ℝ)
        leaf0
        leaf1
        leaf2
        leaf3)
      leaf4
      (split4 (21 / 160 : ℝ) (1 / 8 : ℝ)
        leaf5
        leaf6
        leaf7
        leaf8)
      (split4 (21 / 160 : ℝ) (3 / 8 : ℝ)
        leaf9
        leaf10
        leaf11
        leaf12))
    (split4 (7 / 80 : ℝ) (3 / 4 : ℝ)
      (split4 (7 / 160 : ℝ) (5 / 8 : ℝ)
        leaf13
        leaf14
        leaf15
        leaf16)
      (split4 (7 / 160 : ℝ) (7 / 8 : ℝ)
        leaf17
        leaf18
        leaf19
        leaf20)
      (split4 (21 / 160 : ℝ) (5 / 8 : ℝ)
        leaf21
        leaf22
        leaf23
        leaf24)
      (split4 (21 / 160 : ℝ) (7 / 8 : ℝ)
        leaf25
        leaf26
        leaf27
        leaf28))
    (split4 (21 / 80 : ℝ) (1 / 4 : ℝ)
      leaf29
      (split4 (7 / 32 : ℝ) (3 / 8 : ℝ)
        leaf30
        leaf31
        leaf32
        leaf33)
      leaf34
      (split4 (49 / 160 : ℝ) (3 / 8 : ℝ)
        leaf35
        leaf36
        leaf37
        leaf38))
    (split4 (21 / 80 : ℝ) (3 / 4 : ℝ)
      (split4 (7 / 32 : ℝ) (5 / 8 : ℝ)
        leaf39
        leaf40
        leaf41
        leaf42)
      (split4 (7 / 32 : ℝ) (7 / 8 : ℝ)
        leaf43
        leaf44
        (split4 (77 / 320 : ℝ) (13 / 16 : ℝ)
          leaf45
          leaf46
          leaf47
          leaf48)
        leaf49)
      (split4 (49 / 160 : ℝ) (5 / 8 : ℝ)
        leaf50
        leaf51
        leaf52
        leaf53)
      (split4 (49 / 160 : ℝ) (7 / 8 : ℝ)
        (split4 (91 / 320 : ℝ) (13 / 16 : ℝ)
          leaf54
          leaf55
          leaf56
          leaf57)
        leaf58
        (split4 (21 / 64 : ℝ) (13 / 16 : ℝ)
          leaf59
          leaf60
          leaf61
          (split4 (217 / 640 : ℝ) (27 / 32 : ℝ)
            leaf62
            leaf63
            leaf64
            leaf65))
        leaf66)))


/-- **The numerical core of Lemma 16.4.1.** For `a ∈ [0, 7/20]`, `s = √(1 - a²)`, `t = a/s` and
`0 ≤ L ≤ π/4 + t/2 - 4a/(11 s)`, we have `G₀ > 0` and `B_r ≥ 0`, together with the side
conditions `s(1 - L²/6) - L²/(6s) > 0` and `ρ ≤ 1` used on the way. -/
theorem numeric_core {a L s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 7 / 20) (hL0 : 0 ≤ L) (hs0 : 0 < s)
    (hs : s ^ 2 = 1 - a ^ 2) (hT : L ≤ TB (a / s) - 4 * a / (11 * s)) :
    0 < G0B a L s (a / s) ∧ 0 ≤ BrB a L s (a / s) ∧ 0 < Dr L s ∧ rhoB L s ≤ 1 := by
  have has : a ≤ s := by
    have : a ^ 2 ≤ s ^ 2 := by rw [hs]; nlinarith
    exact (pow_le_pow_iff_left₀ ha0 hs0.le (by norm_num)).mp this
  have ht : a / s ≤ 1 := (div_le_one hs0).mpr has
  have hL1 : L ≤ 1 := by
    have e : TB (a / s) - 4 * a / (11 * s) = π / 4 + 3 / 22 * (a / s) := by
      unfold TB; field_simp; ring
    rw [e] at hT
    linarith [Real.pi_lt_d4]
  exact goodBox_main a L ha0 ha1 hL0 hL1 s hs0 hs hT

end AngledSofa.PivotNum
