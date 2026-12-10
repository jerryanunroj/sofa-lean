import SofaProof.Obtuse.PatternI.S1961Defs

/-!
# Proposition 19.5.9 with Theorem 19.4.8: definitions and named steps

This file sets up the decomposition of `Prop1959 θ φ` (Proposition 19.5.9 with
Theorem 19.4.8, at a general cut `φ`) into statements of the paper, cited by number.

## Geometric objects (Sections 19.1, 19.2 and 19.4)

* `wallAz θ K z t = A_z(t) = (z − q(t)) · u_α(t)` and `wallBz θ K z t = B_z(t)`: the wall
  functions of Section 19.1.
* `footAl θ K t = X_α(t)` and `footBe θ K t = X_β(t)`: the feet of the inner walls.
* `vRI K = V_R` and `vLI K = V_L`: the endpoints of the floor edge.
* `DcutI χ K`: the tail body `D_K` at a general cut `χ` (`Dcut θ φ K = DcutI (θ − φ) K`).
* `AdmAl θ φ K` and `AdmBe θ χ K`: the two halves of **Definition 19.4.1** (admissibility).
* `adaptL θ K φ m = φ'` and `adaptR θ K χ m = χ'`: the adapted cuts of Section 19.4.
* `TwoTimeM θ K a b`: condition (M) of **Lemma 19.4.6**.
* `CondVI θ K a b` and `CondOI θ K a b`: conditions (V) and (O) of **Theorem 19.4.8**.
* `EendI θ K m = E_end(K)` of Theorem 19.4.8.
* `tStarI θ = t*` of **Lemma 19.5.2**.
* `HFacts1955 θ H` and `PhiGFacts1959 θ φ`: the facts on the reference switches that
  Section 19.5 uses (**Lemma 19.5.5**).

## Named steps

* `Thm1948O θ`: **Theorem 19.4.8** (defect bound), in the form with the overlap condition (O).
* `Lem1952 θ`: **Lemma 19.5.2** (early sign changes), the bounds `φ_F, θ − χ_G ≤ t*`.
* `Cor1953 θ`: **Corollary 19.5.3** (`q₂ ≤ 1`).
* `Lem1954b θ`, `Lem1954c θ`: **Lemma 19.5.4** (b) and (c) (walls from a point outside the
  niche).
* `Prop1957 θ`: **Proposition 19.5.7** (two-time wall inequality), with Lemmas 19.5.6 and
  19.5.8.
* `Step1959O θ φ`: the upper-overlap step of the proof of **Proposition 19.5.9** (condition (O)).
* `Step1959Fix θ φ`: the fixed-cut step of the proof of **Proposition 19.5.9** (admissibility
  at the cuts `φ`, `θ − φ` when they differ from the adapted cuts).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-! ## Wall functions, feet and the floor edge (Section 19.1) -/

/-- The wall function `A_z(t) = (z − q(t)) · u_α(t)` (Section 19.1). -/
def wallAz (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) : ℝ := ⟪z - innerC θ K t, u (al θ t)⟫

/-- The wall function `B_z(t) = (z − q(t)) · u_β(t)` (Section 19.1). -/
def wallBz (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) : ℝ := ⟪z - innerC θ K t, u (be t)⟫

/-- The foot `X_α(t) = q − (q₂ / sin(θ − t)) v_α` of the inner `α`-wall (Section 19.1). -/
def footAl (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  innerC θ K t - (cornerH θ K t / sin (θ - t)) • v (al θ t)

/-- The foot `X_β(t) = q + (q₂ / sin t) v_β` of the inner `β`-wall (Section 19.1). -/
def footBe (θ : ℝ) (K : Set ℝ²) (t : ℝ) : ℝ² :=
  innerC θ K t + (cornerH θ K t / sin t) • v (be t)

/-- The right endpoint `V_R` of the floor edge `[V_L, V_R] = K ∩ {p₂ = 0}` (Section 19.1). -/
def vRI (K : Set ℝ²) : ℝ² := !₂[sSup {x : ℝ | (!₂[x, 0] : ℝ²) ∈ K}, 0]

/-- The left endpoint `V_L` of the floor edge `[V_L, V_R] = K ∩ {p₂ = 0}` (Section 19.1). -/
def vLI (K : Set ℝ²) : ℝ² := !₂[sInf {x : ℝ | (!₂[x, 0] : ℝ²) ∈ K}, 0]

/-- The tail body `D_K = K ∩ ⋂_{t ∈ [0, χ]} H^β(t)` at a general cut `χ` (Section 19.2). -/
def DcutI (χ : ℝ) (K : Set ℝ²) : Set ℝ² := K ∩ ⋂ t ∈ Icc 0 χ, hpD K t

theorem Dcut_eq_DcutI (θ φ : ℝ) (K : Set ℝ²) : Dcut θ φ K = DcutI (θ - φ) K := rfl

/-! ## Definition 19.4.1 (admissibility) -/

/-- The `α`-half of **Definition 19.4.1**: the foot `X_α(φ)` lies in `K`, and the tail body
`B_K` meets the cut line `Π_α = {A_z(φ) = 0}` and the floor. -/
structure AdmAl (θ φ : ℝ) (K : Set ℝ²) : Prop where
  foot : footAl θ K φ ∈ K
  wall : ∃ p ∈ Bcut θ φ K, wallAz θ K p φ = 0
  floor : ∃ p ∈ Bcut θ φ K, p 1 = 0

/-- The `β`-half of **Definition 19.4.1**: the foot `X_β(χ)` lies in `K`, and the tail body
`D_K` meets the cut line `Π_β = {B_z(χ) = 0}` and the floor. -/
structure AdmBe (θ χ : ℝ) (K : Set ℝ²) : Prop where
  foot : footBe θ K χ ∈ K
  wall : ∃ p ∈ DcutI χ K, wallBz θ K p χ = 0
  floor : ∃ p ∈ DcutI χ K, p 1 = 0

/-! ## Adapted cuts and the conditions of Theorem 19.4.8 -/

/-- The adapted cut `φ' = sup {t ∈ [φ, m] : F < 0 on [φ, t)}` (Section 19.4). -/
def adaptL (θ : ℝ) (K : Set ℝ²) (φ m : ℝ) : ℝ :=
  sSup {t | t ∈ Icc φ m ∧ ∀ x ∈ Ico φ t, armF θ K x < 0}

/-- The adapted cut `χ' = inf {t ∈ [m, χ] : G < 0 on (t, χ]}` (Section 19.4). -/
def adaptR (θ : ℝ) (K : Set ℝ²) (χ m : ℝ) : ℝ :=
  sInf {t | t ∈ Icc m χ ∧ ∀ x ∈ Ioc t χ, armG θ K x < 0}

/-- Condition (M) of **Lemma 19.4.6** (the two-time wall inequality) on `[a, b]`:
`A_{q(t)}(r) < 0` and `B_{q(r)}(t) < 0` for `a ≤ r < t ≤ b`. -/
def TwoTimeM (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Prop :=
  ∀ r t : ℝ, a ≤ r → r < t → t ≤ b →
    wallAz θ K (innerC θ K t) r < 0 ∧ wallBz θ K (innerC θ K r) t < 0

/-- Condition (V) of **Theorem 19.4.8** on `[a, b]`: `A_{V_R} ≥ 0` and `B_{V_L} ≥ 0`. -/
def CondVI (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, 0 ≤ wallAz θ K (vRI K) t ∧ 0 ≤ wallBz θ K (vLI K) t

/-- Condition (O) of **Theorem 19.4.8** at the cuts `a`, `b`: `θ − a + b ≥ π`, or
`max_{[a, b]} q₂ ≥ 1 − cos(min(a, θ − b))`. -/
def CondOI (θ : ℝ) (K : Set ℝ²) (a b : ℝ) : Prop :=
  π ≤ θ - a + b ∨ ∃ t ∈ Icc a b, 1 - cos (min a (θ - b)) ≤ cornerH θ K t

/-- The end error of **Theorem 19.4.8**:
`E_end(K) = ½ ∫_0^m (sG⁻)² dt + ½ ∫_m^θ (sF⁻)² dt`. -/
def EendI (θ : ℝ) (K : Set ℝ²) (m : ℝ) : ℝ :=
  sin θ ^ 2 / 2 * (∫ t in (0 : ℝ)..m, max (-armG θ K t) 0 ^ 2) +
    sin θ ^ 2 / 2 * ∫ t in m..θ, max (-armF θ K t) 0 ^ 2

/-! ## Theorem 19.4.8 -/

/-- **Theorem 19.4.8** (defect bound), with the overlap condition (O), which makes `|J| = 0`.
Let `K` be a tight regular cap, `0 < φ < χ < θ` fixed cuts, `m ∈ [φ, χ]`, and `a = φ'`,
`b = χ'` the adapted cuts, with `a < b`. Assume (A) admissibility at `(φ, χ)` and at `(a, b)`;
(H) `q₂ ≥ 0` on `[φ, χ]` and `q₂ ≤ 1` on `[a, b]`; (M) on `[a, b]`; (V) on `[a, b]`; and (O).
Then `A(K) ≤ Q^pen_m(K, B_K, D_K) + E_end(K)`. (The membership `(K, B_K, D_K) ∈ L_θ(φ, χ)` of the
theorem is `inTriplesI_of_adm` in `S1959Adm.lean`.) -/
def Thm1948O (θ : ℝ) : Prop :=
  ∀ (K : Set ℝ²) (φ χ m : ℝ), IsTight θ K → IsRegularCapI θ K →
    0 < φ → φ < χ → χ < θ → m ∈ Icc φ χ →
    adaptL θ K φ m < adaptR θ K χ m →
    AdmAl θ φ K → AdmBe θ χ K → AdmAl θ (adaptL θ K φ m) K → AdmBe θ (adaptR θ K χ m) K →
    (∀ t ∈ Icc φ χ, 0 ≤ cornerH θ K t) →
    (∀ t ∈ Icc (adaptL θ K φ m) (adaptR θ K χ m), cornerH θ K t ≤ 1) →
    TwoTimeM θ K (adaptL θ K φ m) (adaptR θ K χ m) →
    CondVI θ K (adaptL θ K φ m) (adaptR θ K χ m) →
    CondOI θ K (adaptL θ K φ m) (adaptR θ K χ m) →
    areaI θ K ≤ ENNReal.ofReal (Qpen θ φ χ m K (Bcut θ φ K) (DcutI χ K) + EendI θ K m)

/-! ## Section 19.5: the reference switches -/

/-- `t* = −(2s/u) log s` with `u = |c|` (**Lemma 19.5.2**). -/
def tStarI (θ : ℝ) : ℝ := -(2 * sin θ / |cos θ|) * Real.log (sin θ)

/-- `P = H₀ h₊ / sin θ₊` with `H₀ = π/2`, `h₊ = √3 − 1` and `θ₊ = arccos(−h₊)` (Section 19.5). -/
def capPI : ℝ := π / 2 * (√3 - 1) / sin thetaPlus

/-- The conclusions of **Lemma 19.5.5** (length of the reference core) about a core length
`H ≥ H₀ = π/2` that the wall estimate uses, with `λ = |c|/s` and `δ = θ − π/2`:
`H − H₀ ≤ min(λ², δ)/4`, `λH ≤ P`, and `H > H₀ ⇒ λH < 2/3`. -/
def HFacts1955 (θ H : ℝ) : Prop :=
  π / 2 ≤ H ∧ H - π / 2 ≤ min ((|cos θ| / sin θ) ^ 2) (θ - π / 2) / 4 ∧
    |cos θ| / sin θ * H ≤ capPI ∧ (π / 2 < H → |cos θ| / sin θ * H < 2 / 3)

/-- The facts on the reference cut `φ = φ_G` used in Section 19.5 (**Lemma 19.5.5**), at a
general `φ`: `0 < φ < θ/2`; the facts `HFacts1955` for `H = max(H₀, θ − 2φ)`; the remaining
angle `(δ − φ)⁺ < π/6`; and `φ > δ ⇒ φ < 1/4` (with `δ = θ − π/2`). -/
def PhiGFacts1959 (θ φ : ℝ) : Prop :=
  0 < φ ∧ φ < θ / 2 ∧ HFacts1955 θ (max (π / 2) (θ - 2 * φ)) ∧
    θ - π / 2 - φ < π / 6 ∧ (θ - π / 2 < φ → φ < 1 / 4)

/-- The sign data (K4) of a structured maximizer, for given switches `φ_F`, `χ_G`. -/
def ZerosI (θ : ℝ) (K : Set ℝ²) (φF χG : ℝ) : Prop :=
  φF ≤ θ / 2 ∧ θ / 2 ≤ χG ∧
    {t | t ∈ Icc 0 θ ∧ armF θ K t < 0} = Ico 0 φF ∧
    {t | t ∈ Icc 0 θ ∧ armG θ K t < 0} = Ioc χG θ ∧
    (∀ᵐ t, t ∈ Ico 0 φF → rhoAl θ K t = 0) ∧ (∀ᵐ t, t ∈ Ioc χG θ → rhoBe K t = 0)

/-! ## Named steps of Section 19.5 -/

/-- **Lemma 19.5.2** (early sign changes): for a structured maximizer, `φ_F ≤ t*` and
`θ − χ_G ≤ t*`. (The bound `t* ≤ u` is `tStarI_le` in `S1959TStar.lean`.) -/
def Lem1952 (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    φF ≤ tStarI θ ∧ θ - χG ≤ tStarI θ

/-- **Corollary 19.5.3** (`q₂ ≤ 1`): every grounded cap with `q₂ ≤ 1` on `[θ − π/2, π/2]` has
`q₂ ≤ 1` on `[0, θ]`. -/
def Cor1953 (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsCapI θ K → IsGrounded K →
    (∀ t ∈ Icc (θ - π / 2) (π / 2), cornerH θ K t ≤ 1) → ∀ t ∈ Icc 0 θ, cornerH θ K t ≤ 1

/-- **Lemma 19.5.4 (b)**: for a structured maximizer, `A_{V_R} ≥ 0` and `B_{V_L} ≥ 0` on
`[0, θ]`. -/
def Lem1954b (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsStructuredMax θ K → CondVI θ K 0 θ

/-- **Lemma 19.5.4 (c)**, side by side: a structured maximizer is admissible on the `α`-side
at every cut `r ∈ (0, θ)` with `r ≥ φ_F`, and on the `β`-side at every cut `r ∈ (0, θ)` with
`r ≤ χ_G`. (The proof in the paper treats the two sides separately; each uses only the sign
of one arm.) -/
def Lem1954c (θ : ℝ) : Prop :=
  ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    (∀ r, φF ≤ r → 0 < r → r < θ → AdmAl θ r K) ∧
      (∀ r, r ≤ χG → 0 < r → r < θ → AdmBe θ r K)

/-- **Proposition 19.5.7** (two-time wall inequality), whose proof uses Lemmas 19.5.6 and
19.5.8 with the facts of Lemma 19.5.5 on `H`: for a structured maximizer, if `F, G ≥ 0` on
`[r, t]` and `0 < t − r ≤ H`, then `A_{q(t)}(r) < 0` and `B_{q(r)}(t) < 0`. -/
def Prop1957 (θ : ℝ) : Prop :=
  ∀ H : ℝ, HFacts1955 θ H → ∀ K : Set ℝ², IsStructuredMax θ K →
    ∀ r t : ℝ, 0 ≤ r → r < t → t ≤ θ → t - r ≤ H →
      (∀ x ∈ Icc r t, 0 ≤ armF θ K x ∧ 0 ≤ armG θ K x) →
      wallAz θ K (innerC θ K t) r < 0 ∧ wallBz θ K (innerC θ K r) t < 0

/-- The upper-overlap step of the proof of **Proposition 19.5.9**: at `φ = φ_G` (through
`PhiGFacts1959`) the adapted cuts `a = max(φ, φ_F)`, `b = min(θ − φ, χ_G)` satisfy (O). -/
def Step1959O (θ φ : ℝ) : Prop :=
  PhiGFacts1959 θ φ → ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    CondOI θ K (max φ φF) (min (θ - φ) χG)

/-- The fixed-cut step of the proof of **Proposition 19.5.9** ("admissibility at the fixed
cuts"): at `φ = φ_G`, if `φ < φ_F` then `K` is admissible on the `α`-side at `φ`, and if
`θ − φ > χ_G` then `K` is admissible on the `β`-side at `θ − φ`. -/
def Step1959Fix (θ φ : ℝ) : Prop :=
  PhiGFacts1959 θ φ → ∀ K : Set ℝ², IsStructuredMax θ K → ∀ φF χG : ℝ, ZerosI θ K φF χG →
    (φ < φF → AdmAl θ φ K) ∧ (χG < θ - φ → AdmBe θ (θ - φ) K)

end AngledSofa.Obtuse.PatternI
