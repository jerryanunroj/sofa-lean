import SofaProof.ObtuseFive.PivotCrossNum

/-!
# Lemma 16.4.1, the numeric core

With `t = a/s`, `e = 1/2 - a` and the bounds of `ObtuseFive.lin_bounds`, the proof of
Lemma 16.4.1 reduces `λ S_L / g∗ > 0` to the positivity of

`mChain = A ℓ - Ē σ + 2 h β`,

where (all lower or upper bounds of the paper's quantities)

* `σ = a/(2s) + s/12 ≥ sin Φ`;
* `A = s(1 - σ²) - σL/(2s)`, a lower bound for `sin(θ - Φ) - sin Φ · e^{-tL}E(L)/(2s)`;
* `ℓ = (1 - tL)(L/2 - 5L³/96)/s`, the lower bound `u_L ≥ ℓ g∗` of (16.15);
* `Ē = 1/(1 + tL) ≥ e^{-tL}`;
* `ρ = (1 + 2e)/(1 + 2eL(1 - tL)) ≥ (1 + 2eV)/(1 + 2eU)`;
* `β = 1 - ρ(Ē r₂ + q₂/(2s))`, a lower bound for the bracket of `S_L` divided by `g∗`;
* `h = s/(1 + 3e) ≤ h_V`.

`mcore`: for `s² + a² = 1`, `0 ≤ a < 7/20`, `0 < L` and `L < 0.7854 + 0.3 t` (which follows
from `L + Φ ≤ θ/2`), `A ≥ 0`, `1 - tL ≥ 0`, `β ≥ 0` and `mChain > 0`. The proof splits the
`(a, L)` rectangle into 26 cells (`mcell`, `mempty`); on each the bounds are monotone and the
corner values are checked with `norm_num`.
-/

noncomputable section

namespace AngledSofa.Paper.L1641

open Real AngledSofa.PivotNum

/-- `σ = a/(2s) + s/12`. -/
def mSig (a s : ℝ) : ℝ := a / (2 * s) + s / 12
/-- `A = s(1 - σ²) - σL/(2s)`. -/
def mAq (a s L : ℝ) : ℝ := s * (1 - mSig a s ^ 2) - mSig a s * L / (2 * s)
/-- `ℓ = (1 - tL)(L/2 - 5L³/96)/s`. -/
def mEll (a s L : ℝ) : ℝ := (1 - a / s * L) * (L / 2 - 5 * L ^ 3 / 96) / s
/-- `Ē = 1/(1 + tL)`. -/
def mEh (a s L : ℝ) : ℝ := 1 / (1 + a / s * L)
/-- `ρ = (1 + 2e)/(1 + 2eL(1 - tL))`. -/
def mRho (a s L : ℝ) : ℝ :=
  (1 + 2 * (1 / 2 - a)) / (1 + 2 * (1 / 2 - a) * (L * (1 - a / s * L)))
/-- `β = 1 - ρ(Ē r₂ + q₂/(2s))`. -/
def mBeta (a s L : ℝ) : ℝ := 1 - mRho a s L * (mEh a s L * r2B L s + q2B L s / (2 * s))
/-- `h = s/(1 + 3e)`. -/
def mHV (a s : ℝ) : ℝ := s / (1 + 3 * (1 / 2 - a))
/-- `A ℓ - Ē σ + 2 h β`. -/
def mChain (a s L : ℝ) : ℝ :=
  mAq a s L * mEll a s L - mEh a s L * mSig a s + 2 * mHV a s * mBeta a s L

/-- The corner values of one cell `[a0, a1] × [L0, L1]`, with `sl ≤ s ≤ su`. -/
def cSig (a1 sl su : ℝ) : ℝ := a1 / (2 * sl) + su / 12
def cAl (a1 L1 sl su : ℝ) : ℝ := sl * (1 - cSig a1 sl su ^ 2) - cSig a1 sl su * L1 / (2 * sl)
def cEll (a1 L0 L1 sl su : ℝ) : ℝ := (1 - a1 / sl * L1) * (L0 / 2 - 5 * L0 ^ 3 / 96) / su
def cEh (a0 L0 su : ℝ) : ℝ := 1 / (1 + a0 / su * L0)
def cRho (a0 a1 L0 L1 sl : ℝ) : ℝ :=
  (1 + 2 * (1 / 2 - a0)) / (1 + 2 * (1 / 2 - a0) * (L0 * (1 - a1 / sl * L1)))
def cBeta (a0 a1 L0 L1 sl su : ℝ) : ℝ :=
  1 - cRho a0 a1 L0 L1 sl * (cEh a0 L0 su * r2B L1 sl + q2B L1 sl / (2 * sl))
def cHV (a0 sl : ℝ) : ℝ := sl / (1 + 3 * (1 / 2 - a0))
def cVal (a0 a1 L0 L1 sl su : ℝ) : ℝ :=
  cAl a1 L1 sl su * cEll a1 L0 L1 sl su - cEh a0 L0 su * cSig a1 sl su +
    2 * cHV a0 sl * cBeta a0 a1 L0 L1 sl su

/-- The numeric conditions on one cell. -/
def CellOK (a0 a1 L0 L1 sl su : ℝ) : Prop :=
  0 < sl ∧ sl ^ 2 ≤ 1 - a1 ^ 2 ∧ 1 - a0 ^ 2 ≤ su ^ 2 ∧ 0 < su ∧ 0 ≤ a0 ∧ a1 < 1 / 2 ∧
    0 ≤ L0 ∧ L1 ≤ 1 ∧ 0 ≤ 1 - cSig a1 sl su ^ 2 ∧ 0 ≤ cAl a1 L1 sl su ∧
    0 ≤ 1 - a1 / sl * L1 ∧ 0 < Dr L1 sl ∧ 0 ≤ cBeta a0 a1 L0 L1 sl su ∧
    0 < cVal a0 a1 L0 L1 sl su

theorem poly_mono {L0 L : ℝ} (h0 : 0 ≤ L0) (h : L0 ≤ L) (h1 : L ≤ 1) :
    L0 / 2 - 5 * L0 ^ 3 / 96 ≤ L / 2 - 5 * L ^ 3 / 96 := by
  have e : (L / 2 - 5 * L ^ 3 / 96) - (L0 / 2 - 5 * L0 ^ 3 / 96) =
      (L - L0) * (1 / 2 - 5 * (L ^ 2 + L * L0 + L0 ^ 2) / 96) := by ring
  have : 0 ≤ (L - L0) * (1 / 2 - 5 * (L ^ 2 + L * L0 + L0 ^ 2) / 96) :=
    mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem poly_nonneg {L : ℝ} (h0 : 0 ≤ L) (h1 : L ≤ 1) : 0 ≤ L / 2 - 5 * L ^ 3 / 96 := by
  have := poly_mono le_rfl h0 h1
  simpa using this

theorem rho_mono {p q W W0 : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hW0 : 0 ≤ W0) (hW : W0 ≤ W)
    (hW1 : W ≤ 1) : (1 + 2 * p) / (1 + 2 * p * W) ≤ (1 + 2 * q) / (1 + 2 * q * W0) := by
  have hq : 0 ≤ q := hp.trans hpq
  have hd1 : 0 < 1 + 2 * p * W := by have := mul_nonneg hp (hW0.trans hW); linarith
  have hd2 : 0 < 1 + 2 * q * W := by have := mul_nonneg hq (hW0.trans hW); linarith
  have hd3 : 0 < 1 + 2 * q * W0 := by have := mul_nonneg hq hW0; linarith
  have s1 : (1 + 2 * p) / (1 + 2 * p * W) ≤ (1 + 2 * q) / (1 + 2 * q * W) := by
    rw [div_le_div_iff₀ hd1 hd2]
    have e : (1 + 2 * q) * (1 + 2 * p * W) - (1 + 2 * p) * (1 + 2 * q * W) =
        2 * (q - p) * (1 - W) := by ring
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (q - p)) (by linarith : 0 ≤ 1 - W)
    linarith
  have s2 : (1 + 2 * q) / (1 + 2 * q * W) ≤ (1 + 2 * q) / (1 + 2 * q * W0) :=
    div_le_div_of_nonneg_left (by linarith) hd3
      (by have := mul_le_mul_of_nonneg_left hW hq; linarith)
  exact s1.trans s2

/-- The bounds on `s` and `t` in a cell. -/
theorem cell_st {a0 a1 sl su a s : ℝ} (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ 1 - a1 ^ 2)
    (hsu2 : 1 - a0 ^ 2 ≤ su ^ 2) (hsu : 0 < su) (ha0 : 0 ≤ a0) (ha : a0 ≤ a) (ha' : a ≤ a1)
    (hsa : s ^ 2 + a ^ 2 = 1) (hs : 0 < s) :
    sl ≤ s ∧ s ≤ su ∧ s ≤ 1 ∧ a / s ≤ a1 / sl ∧ a0 / su ≤ a / s := by
  have ha0' : 0 ≤ a := ha0.trans ha
  have hss : sl ≤ s := by
    by_contra h; push Not at h; nlinarith
  have hsu' : s ≤ su := by
    by_contra h; push Not at h; nlinarith
  exact ⟨hss, hsu', by nlinarith, div_le_div₀ (ha0'.trans ha') ha' hsl hss,
    div_le_div₀ ha0' ha hs hsu'⟩

/-- `A` and `σ` in a cell. -/
theorem cell_A {a1 L1 sl su a s L : ℝ} (hsl : 0 < sl) (hσ1 : 0 ≤ 1 - cSig a1 sl su ^ 2)
    (ha0 : 0 ≤ a) (ha' : a ≤ a1) (hLn : 0 ≤ L) (hL' : L ≤ L1) (hs : 0 < s) (hss : sl ≤ s)
    (hsu' : s ≤ su) :
    0 ≤ mSig a s ∧ mSig a s ≤ cSig a1 sl su ∧ cAl a1 L1 sl su ≤ mAq a s L := by
  have hσ : mSig a s ≤ cSig a1 sl su := by
    unfold mSig cSig
    have := div_le_div₀ (ha0.trans ha') ha' (by positivity : (0 : ℝ) < 2 * sl)
      (by linarith : 2 * sl ≤ 2 * s)
    linarith
  have hσ0 : 0 ≤ mSig a s := by unfold mSig; positivity
  have hσ2 : mSig a s ^ 2 ≤ cSig a1 sl su ^ 2 := pow_le_pow_left₀ hσ0 hσ 2
  refine ⟨hσ0, hσ, ?_⟩
  unfold mAq cAl
  have h1 : sl * (1 - cSig a1 sl su ^ 2) ≤ s * (1 - mSig a s ^ 2) :=
    mul_le_mul hss (by linarith) hσ1 hs.le
  have h2 : mSig a s * L ≤ cSig a1 sl su * L1 := mul_le_mul hσ hL' hLn (hσ0.trans hσ)
  have h3 : mSig a s * L / (2 * s) ≤ cSig a1 sl su * L1 / (2 * sl) :=
    div_le_div₀ ((mul_nonneg hσ0 hLn).trans h2) h2 (by positivity) (by linarith)
  linarith

/-- `ℓ` and `Ē` in a cell. -/
theorem cell_ell {a0 a1 L0 L1 sl su a s L : ℝ} (hsu : 0 < su) (hL0 : 0 ≤ L0) (hL : L0 ≤ L)
    (hL' : L ≤ L1) (hL1 : L1 ≤ 1) (ht1L : 0 ≤ 1 - a1 / sl * L1) (hs : 0 < s) (hsu' : s ≤ su)
    (ht : 0 ≤ a / s) (ht0n : 0 ≤ a0 / su) (ht1 : a / s ≤ a1 / sl) (ht0 : a0 / su ≤ a / s) :
    0 ≤ 1 - a / s * L ∧ cEll a1 L0 L1 sl su ≤ mEll a s L ∧ 0 ≤ cEll a1 L0 L1 sl su ∧
      0 ≤ mEh a s L ∧ mEh a s L ≤ cEh a0 L0 su := by
  have hLn : 0 ≤ L := hL0.trans hL
  have ht1n : 0 ≤ a1 / sl := ht.trans ht1
  have htL : a / s * L ≤ a1 / sl * L1 := mul_le_mul ht1 hL' hLn ht1n
  have h1tL : 0 ≤ 1 - a / s * L := by linarith
  have hp := poly_mono hL0 hL (hL'.trans hL1)
  have hp0 := poly_nonneg hL0 (hL.trans (hL'.trans hL1))
  refine ⟨h1tL, ?_, ?_, by unfold mEh; positivity, ?_⟩
  · unfold mEll cEll
    have h1 : (1 - a1 / sl * L1) * (L0 / 2 - 5 * L0 ^ 3 / 96) ≤
        (1 - a / s * L) * (L / 2 - 5 * L ^ 3 / 96) := mul_le_mul (by linarith) hp hp0 h1tL
    exact div_le_div₀ (mul_nonneg h1tL (hp0.trans hp)) h1 hs hsu'
  · unfold cEll; exact div_nonneg (mul_nonneg ht1L hp0) hsu.le
  · unfold mEh cEh
    have := mul_le_mul ht0 hL hL0 ht
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `β` in a cell. -/
theorem cell_beta {a0 a1 L0 L1 sl su a s L : ℝ} (hsl : 0 < sl) (ha : a0 ≤ a)
    (ha1 : a1 < 1 / 2) (ha' : a ≤ a1) (hL0 : 0 ≤ L0) (hL : L0 ≤ L) (hL' : L ≤ L1)
    (hL1 : L1 ≤ 1) (ht1L : 0 ≤ 1 - a1 / sl * L1) (hD : 0 < Dr L1 sl) (hs : 0 < s)
    (hss : sl ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ a / s) (ht1 : a / s ≤ a1 / sl)
    (hEh0 : 0 ≤ mEh a s L) (hEh : mEh a s L ≤ cEh a0 L0 su) :
    cBeta a0 a1 L0 L1 sl su ≤ mBeta a s L := by
  have hLn : 0 ≤ L := hL0.trans hL
  have ht1n : 0 ≤ a1 / sl := ht.trans ht1
  have htL : a / s * L ≤ a1 / sl * L1 := mul_le_mul ht1 hL' hLn ht1n
  have hW : L0 * (1 - a1 / sl * L1) ≤ L * (1 - a / s * L) := mul_le_mul hL (by linarith) ht1L hLn
  have hW0 : 0 ≤ L0 * (1 - a1 / sl * L1) := mul_nonneg hL0 ht1L
  have hW1 : L * (1 - a / s * L) ≤ 1 := by
    have := mul_nonneg ht (mul_nonneg hLn hLn)
    nlinarith
  have hRho : mRho a s L ≤ cRho a0 a1 L0 L1 sl := by
    unfold mRho cRho
    exact rho_mono (by linarith) (by linarith) hW0 hW hW1
  have hRho0 : 0 ≤ mRho a s L := by
    unfold mRho
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - a) (hW0.trans hW)
    exact div_nonneg (by linarith) (by linarith)
  have hr := r2B_le hLn hL' hsl hss hs1 hL1 hD
  have hr0 := r2B_nonneg hLn hL' hsl hss hs1 hL1 hD
  have hq := q2B_le hLn hL' hsl hss hs1 hL1 hD
  have hq0 := q2B_nonneg hLn hL' hsl hss hs1 hL1 hD
  unfold mBeta cBeta
  have h1 : mEh a s L * r2B L s ≤ cEh a0 L0 su * r2B L1 sl :=
    mul_le_mul hEh hr hr0 (hEh0.trans hEh)
  have h2 : q2B L s / (2 * s) ≤ q2B L1 sl / (2 * sl) :=
    div_le_div₀ (hq0.trans hq) hq (by positivity) (by linarith)
  have h3 : 0 ≤ mEh a s L * r2B L s + q2B L s / (2 * s) := by positivity
  have := mul_le_mul hRho (by linarith : mEh a s L * r2B L s + q2B L s / (2 * s) ≤
    cEh a0 L0 su * r2B L1 sl + q2B L1 sl / (2 * sl)) h3 (hRho0.trans hRho)
  linarith

/-- **One cell.** -/
theorem mcell {a0 a1 L0 L1 sl su a s L : ℝ} (hc : CellOK a0 a1 L0 L1 sl su)
    (ha : a0 ≤ a) (ha' : a ≤ a1) (hL : L0 ≤ L) (hL' : L ≤ L1) (hsa : s ^ 2 + a ^ 2 = 1)
    (hs : 0 < s) :
    0 ≤ mAq a s L ∧ 0 ≤ 1 - a / s * L ∧ 0 ≤ mBeta a s L ∧ 0 < mChain a s L := by
  obtain ⟨hsl, hsl2, hsu2, hsu, ha0, ha1, hL0, hL1, hσ1, hAl, ht1L, hD, hβ, hval⟩ := hc
  have ha0' : 0 ≤ a := ha0.trans ha
  have hLn : 0 ≤ L := hL0.trans hL
  obtain ⟨hss, hsu', hs1, ht1, ht0⟩ := cell_st hsl hsl2 hsu2 hsu ha0 ha ha' hsa hs
  have ht : 0 ≤ a / s := div_nonneg ha0' hs.le
  have ht0n : 0 ≤ a0 / su := div_nonneg ha0 hsu.le
  obtain ⟨hσ0, hσ, hA⟩ := cell_A (L := L) (L1 := L1) hsl hσ1 ha0' ha' hLn hL' hs hss hsu'
  obtain ⟨h1tL, hEll, hEll0, hEh0, hEh⟩ :=
    cell_ell hsu hL0 hL hL' hL1 ht1L hs hsu' ht ht0n ht1 ht0
  have hBeta := cell_beta hsl ha ha1 ha' hL0 hL hL' hL1 ht1L hD hs hss hs1 ht ht1 hEh0 hEh
  have hHV : cHV a0 sl ≤ mHV a s := by
    unfold mHV cHV
    exact div_le_div₀ hs.le hss (by linarith) (by linarith)
  have hHV0 : 0 ≤ cHV a0 sl := by unfold cHV; exact div_nonneg hsl.le (by linarith)
  refine ⟨hAl.trans hA, h1tL, hβ.trans hBeta, ?_⟩
  unfold mChain
  unfold cVal at hval
  have k1 : cAl a1 L1 sl su * cEll a1 L0 L1 sl su ≤ mAq a s L * mEll a s L :=
    mul_le_mul hA hEll hEll0 (hAl.trans hA)
  have k2 : mEh a s L * mSig a s ≤ cEh a0 L0 su * cSig a1 sl su :=
    mul_le_mul hEh hσ hσ0 (hEh0.trans hEh)
  have k3 : cHV a0 sl * cBeta a0 a1 L0 L1 sl su ≤ mHV a s * mBeta a s L :=
    mul_le_mul hHV hBeta hβ (hHV0.trans hHV)
  linarith

/-- **A cell beyond the length bound.** -/
theorem mempty {a1 L0 sl a s L : ℝ} (hsl : 0 < sl) (hsl2 : sl ^ 2 ≤ 1 - a1 ^ 2) (ha0 : 0 ≤ a)
    (ha' : a ≤ a1) (hL : L0 ≤ L) (hsa : s ^ 2 + a ^ 2 = 1) (hs : 0 < s)
    (hE : 7854 / 10000 + 3 / 10 * (a1 / sl) ≤ L0) :
    ¬ L < 7854 / 10000 + 3 / 10 * (a / s) := by
  have hss : sl ≤ s := by
    by_contra h; push Not at h; nlinarith
  have ht1 : a / s ≤ a1 / sl := div_le_div₀ (ha0.trans ha') ha' hsl hss
  intro h
  linarith

/-- **The numeric core of Lemma 16.4.1.** -/
theorem mcore {a s L : ℝ} (hsa : s ^ 2 + a ^ 2 = 1) (hs : 0 < s) (ha0 : 0 ≤ a) (ha1' : a < 7 / 20)
    (hL0' : 0 < L) (hLM : L < 7854 / 10000 + 3 / 10 * (a / s)) :
    0 ≤ mAq a s L ∧ 0 ≤ 1 - a / s * L ∧ 0 ≤ mBeta a s L ∧ 0 < mChain a s L := by
  have ha1 : a ≤ (7 / 20 : ℝ) := ha1'.le
  have hL0 : (0 : ℝ) ≤ L := hL0'.le
  rcases le_total L (1 / 2 : ℝ) with h1 | h1
  · rcases le_total a (7 / 40 : ℝ) with h2 | h2
    · rcases le_total L (1 / 4 : ℝ) with h3 | h3
      · exact mcell (a0 := (0 : ℝ)) (a1 := (7 / 40 : ℝ)) (L0 := (0 : ℝ)) (L1 := (1 / 4 : ℝ)) (sl := (123 / 125 : ℝ)) (su := (1 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) ha0 h2 hL0 h3 hsa hs
      · exact mcell (a0 := (0 : ℝ)) (a1 := (7 / 40 : ℝ)) (L0 := (1 / 4 : ℝ)) (L1 := (1 / 2 : ℝ)) (sl := (123 / 125 : ℝ)) (su := (1 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) ha0 h2 h3 h1 hsa hs
    · rcases le_total L (1 / 4 : ℝ) with h4 | h4
      · exact mcell (a0 := (7 / 40 : ℝ)) (a1 := (7 / 20 : ℝ)) (L0 := (0 : ℝ)) (L1 := (1 / 4 : ℝ)) (sl := (117 / 125 : ℝ)) (su := (197 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h2 ha1 hL0 h4 hsa hs
      · exact mcell (a0 := (7 / 40 : ℝ)) (a1 := (7 / 20 : ℝ)) (L0 := (1 / 4 : ℝ)) (L1 := (1 / 2 : ℝ)) (sl := (117 / 125 : ℝ)) (su := (197 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h2 ha1 h4 h1 hsa hs
  · rcases le_total a (7 / 40 : ℝ) with h5 | h5
    · rcases le_total L (3 / 4 : ℝ) with h6 | h6
      · exact mcell (a0 := (0 : ℝ)) (a1 := (7 / 40 : ℝ)) (L0 := (1 / 2 : ℝ)) (L1 := (3 / 4 : ℝ)) (sl := (123 / 125 : ℝ)) (su := (1 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) ha0 h5 h1 h6 hsa hs
      · rcases le_total a (7 / 80 : ℝ) with h7 | h7
        · rcases le_total L (7 / 8 : ℝ) with h8 | h8
          · rcases le_total a (7 / 160 : ℝ) with h9 | h9
            · rcases le_total L (13 / 16 : ℝ) with h10 | h10
              · exact mcell (a0 := (0 : ℝ)) (a1 := (7 / 160 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (13 / 16 : ℝ)) (sl := (999 / 1000 : ℝ)) (su := (1 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) ha0 h9 h6 h10 hsa hs
              · exact absurd hLM (mempty (a1 := (7 / 160 : ℝ)) (L0 := (13 / 16 : ℝ)) (sl := (999 / 1000 : ℝ)) (by norm_num) (by norm_num) ha0 h9 h10 hsa hs (by norm_num))
            · exact mcell (a0 := (7 / 160 : ℝ)) (a1 := (7 / 80 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (7 / 8 : ℝ)) (sl := (249 / 250 : ℝ)) (su := (1 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h9 h7 h6 h8 hsa hs
          · exact absurd hLM (mempty (a1 := (7 / 80 : ℝ)) (L0 := (7 / 8 : ℝ)) (sl := (249 / 250 : ℝ)) (by norm_num) (by norm_num) ha0 h7 h8 hsa hs (by norm_num))
        · rcases le_total L (7 / 8 : ℝ) with h11 | h11
          · rcases le_total a (21 / 160 : ℝ) with h12 | h12
            · exact mcell (a0 := (7 / 80 : ℝ)) (a1 := (21 / 160 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (7 / 8 : ℝ)) (sl := (991 / 1000 : ℝ)) (su := (997 / 1000 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h7 h12 h6 h11 hsa hs
            · exact mcell (a0 := (21 / 160 : ℝ)) (a1 := (7 / 40 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (7 / 8 : ℝ)) (sl := (123 / 125 : ℝ)) (su := (124 / 125 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h12 h5 h6 h11 hsa hs
          · exact absurd hLM (mempty (a1 := (7 / 40 : ℝ)) (L0 := (7 / 8 : ℝ)) (sl := (123 / 125 : ℝ)) (by norm_num) (by norm_num) ha0 h5 h11 hsa hs (by norm_num))
    · rcases le_total L (3 / 4 : ℝ) with h13 | h13
      · rcases le_total a (21 / 80 : ℝ) with h14 | h14
        · exact mcell (a0 := (7 / 40 : ℝ)) (a1 := (21 / 80 : ℝ)) (L0 := (1 / 2 : ℝ)) (L1 := (3 / 4 : ℝ)) (sl := (241 / 250 : ℝ)) (su := (197 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h5 h14 h1 h13 hsa hs
        · exact mcell (a0 := (21 / 80 : ℝ)) (a1 := (7 / 20 : ℝ)) (L0 := (1 / 2 : ℝ)) (L1 := (3 / 4 : ℝ)) (sl := (117 / 125 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h14 ha1 h1 h13 hsa hs
      · rcases le_total a (21 / 80 : ℝ) with h15 | h15
        · rcases le_total L (7 / 8 : ℝ) with h16 | h16
          · exact mcell (a0 := (7 / 40 : ℝ)) (a1 := (21 / 80 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (7 / 8 : ℝ)) (sl := (241 / 250 : ℝ)) (su := (197 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h5 h15 h13 h16 hsa hs
          · exact absurd hLM (mempty (a1 := (21 / 80 : ℝ)) (L0 := (7 / 8 : ℝ)) (sl := (241 / 250 : ℝ)) (by norm_num) (by norm_num) ha0 h15 h16 hsa hs (by norm_num))
        · rcases le_total L (7 / 8 : ℝ) with h17 | h17
          · rcases le_total a (49 / 160 : ℝ) with h18 | h18
            · exact mcell (a0 := (21 / 80 : ℝ)) (a1 := (49 / 160 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (7 / 8 : ℝ)) (sl := (951 / 1000 : ℝ)) (su := (193 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h15 h18 h13 h17 hsa hs
            · exact mcell (a0 := (49 / 160 : ℝ)) (a1 := (7 / 20 : ℝ)) (L0 := (3 / 4 : ℝ)) (L1 := (7 / 8 : ℝ)) (sl := (117 / 125 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h18 ha1 h13 h17 hsa hs
          · rcases le_total a (49 / 160 : ℝ) with h19 | h19
            · rcases le_total L (15 / 16 : ℝ) with h20 | h20
              · rcases le_total a (91 / 320 : ℝ) with h21 | h21
                · exact absurd hLM (mempty (a1 := (91 / 320 : ℝ)) (L0 := (7 / 8 : ℝ)) (sl := (479 / 500 : ℝ)) (by norm_num) (by norm_num) ha0 h21 h17 hsa hs (by norm_num))
                · rcases le_total L (29 / 32 : ℝ) with h22 | h22
                  · exact mcell (a0 := (91 / 320 : ℝ)) (a1 := (49 / 160 : ℝ)) (L0 := (7 / 8 : ℝ)) (L1 := (29 / 32 : ℝ)) (sl := (951 / 1000 : ℝ)) (su := (959 / 1000 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h21 h19 h17 h22 hsa hs
                  · exact absurd hLM (mempty (a1 := (49 / 160 : ℝ)) (L0 := (29 / 32 : ℝ)) (sl := (951 / 1000 : ℝ)) (by norm_num) (by norm_num) ha0 h19 h22 hsa hs (by norm_num))
              · exact absurd hLM (mempty (a1 := (49 / 160 : ℝ)) (L0 := (15 / 16 : ℝ)) (sl := (951 / 1000 : ℝ)) (by norm_num) (by norm_num) ha0 h19 h20 hsa hs (by norm_num))
            · rcases le_total L (15 / 16 : ℝ) with h23 | h23
              · rcases le_total a (21 / 64 : ℝ) with h24 | h24
                · rcases le_total L (29 / 32 : ℝ) with h25 | h25
                  · exact mcell (a0 := (49 / 160 : ℝ)) (a1 := (21 / 64 : ℝ)) (L0 := (7 / 8 : ℝ)) (L1 := (29 / 32 : ℝ)) (sl := (118 / 125 : ℝ)) (su := (119 / 125 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h19 h24 h17 h25 hsa hs
                  · exact absurd hLM (mempty (a1 := (21 / 64 : ℝ)) (L0 := (29 / 32 : ℝ)) (sl := (118 / 125 : ℝ)) (by norm_num) (by norm_num) ha0 h24 h25 hsa hs (by norm_num))
                · exact mcell (a0 := (21 / 64 : ℝ)) (a1 := (7 / 20 : ℝ)) (L0 := (7 / 8 : ℝ)) (L1 := (15 / 16 : ℝ)) (sl := (117 / 125 : ℝ)) (su := (189 / 200 : ℝ)) (by norm_num [CellOK, cSig, cAl, cEll, cEh, cRho, cBeta, cHV, cVal, r2B, q2B, Dr]) h24 ha1 h17 h23 hsa hs
              · exact absurd hLM (mempty (a1 := (7 / 20 : ℝ)) (L0 := (15 / 16 : ℝ)) (sl := (117 / 125 : ℝ)) (by norm_num) (by norm_num) ha0 ha1 h23 hsa hs (by norm_num))

end AngledSofa.Paper.L1641
