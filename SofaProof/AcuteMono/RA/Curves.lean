import SofaProof.FiveSofa.Curves
import SofaProof.AcuteMono.RA.Arm

/-!
# The contact points and tails of the five-phase cap

Off the phase boundaries the contact point `c_α` moves with velocity `ρ_α v_α` and the tail
`E_B = c_α - u_α` with velocity `(ρ_α - 1) v_α` (Definition 10.2.3, Proposition 10.2.2), and the
inner corner with velocity `q' = G v_α + F v_β` (equation (10.1)).  Projected on the moving
wall normal `u_α(t)`, these give the derivatives

* `d/dx [(c_α(x) - y(t)) · u_α(t)] = ρ_α(x) sin (t - x)`,
* `d/dx [(E_B(x) - y(t)) · u_α(t)] = (1 - ρ_α(x)) sin (x - t)`,
* `d/dx [(q(x) - y(t)) · u_α(t)] = G(x) sin (t - x) - F(x) sin (θ - t + x)`

(the computation behind Lemmas 8.5.1 and 8.5.2), together with the resulting monotonicity
statements.
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory Filter Topology FivePhase

/-- The value of the `α`-wall at `t` along a moving point. -/
theorem hasDerivAt_aval_along {θ : ℝ} {f : ℝ → ℝ} (t : ℝ) {X Y : ℝ → ℝ} {X' Y' x : ℝ}
    (hX : HasDerivAt X X' x) (hY : HasDerivAt Y Y' x) :
    HasDerivAt (fun x => aval θ f t (X x) (Y x)) (X' * sin (θ - t) + Y' * cos (θ - t)) x := by
  unfold aval
  exact ((hX.sub_const _).mul_const _).add ((hY.sub_const _).mul_const _)

theorem continuous_aval_along {θ : ℝ} {f : ℝ → ℝ} (t : ℝ) {X Y : ℝ → ℝ}
    (hX : Continuous X) (hY : Continuous Y) : Continuous (fun x => aval θ f t (X x) (Y x)) := by
  unfold aval; fun_prop

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem hf : Continuous 𝔣 := S.continuous_arm

/-- `c_α' = ρ_α v_α`, first coordinate. -/
theorem hasDerivAt_Ca1 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (Ca1 θ 𝔣) (-(rhoA θ φ ψ lam t * cos (θ - t))) t := by
  have hs := S.hs
  have h := (hasDerivAt_Y1 (θ := θ) S.hf t).add
    ((S.hasDerivAt_arm ht).mul ((hasDerivAt_cos (θ - t)).comp_const_sub θ t))
  refine h.congr_deriv ?_
  have hcos : cos t = cos θ * cos (θ - t) + sin θ * sin (θ - t) := by
    rw [← cos_sub, sub_sub_cancel]
  rw [hcos]
  field_simp
  ring

/-- `c_α' = ρ_α v_α`, second coordinate. -/
theorem hasDerivAt_Ca2 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (Ca2 θ 𝔣) (rhoA θ φ ψ lam t * sin (θ - t)) t := by
  have hs := S.hs
  have h := (hasDerivAt_Y2 (θ := θ) S.hf t).sub
    ((S.hasDerivAt_arm ht).mul ((hasDerivAt_sin (θ - t)).comp_const_sub θ t))
  refine h.congr_deriv ?_
  have hsin : sin t = sin θ * cos (θ - t) - cos θ * sin (θ - t) := by
    rw [← sin_sub, sub_sub_cancel]
  rw [hsin]
  field_simp
  ring

/-- `E_B' = (ρ_α - 1) v_α`, first coordinate. -/
theorem hasDerivAt_EB1 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (EB1 θ 𝔣) ((1 - rhoA θ φ ψ lam t) * cos (θ - t)) t := by
  have h := (S.hasDerivAt_Ca1 ht).sub ((hasDerivAt_sin (θ - t)).comp_const_sub θ t)
  refine h.congr_deriv ?_
  ring

/-- `E_B' = (ρ_α - 1) v_α`, second coordinate. -/
theorem hasDerivAt_EB2 {t : ℝ} (ht : t ∉ breaks θ φ ψ) :
    HasDerivAt (EB2 θ 𝔣) ((rhoA θ φ ψ lam t - 1) * sin (θ - t)) t := by
  have h := (S.hasDerivAt_Ca2 ht).sub ((hasDerivAt_cos (θ - t)).comp_const_sub θ t)
  refine h.congr_deriv ?_
  ring

theorem hasDerivAt_avalCa (t : ℝ) {x : ℝ} (hx : x ∉ breaks θ φ ψ) :
    HasDerivAt (fun x => aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x))
      (rhoA θ φ ψ lam x * sin (t - x)) x := by
  refine (hasDerivAt_aval_along t (S.hasDerivAt_Ca1 hx) (S.hasDerivAt_Ca2 hx)).congr_deriv ?_
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  rw [e]
  ring

theorem hasDerivAt_avalEB (t : ℝ) {x : ℝ} (hx : x ∉ breaks θ φ ψ) :
    HasDerivAt (fun x => aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x))
      ((1 - rhoA θ φ ψ lam x) * sin (x - t)) x := by
  refine (hasDerivAt_aval_along t (S.hasDerivAt_EB1 hx) (S.hasDerivAt_EB2 hx)).congr_deriv ?_
  have e : sin (x - t) = sin (θ - t) * cos (θ - x) - cos (θ - t) * sin (θ - x) := by
    rw [← sin_sub]; ring_nf
  rw [e]
  ring

theorem hasDerivAt_avalQ (t x : ℝ) :
    HasDerivAt (fun x => aval θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x))
      (Ga θ 𝔣 x * sin (t - x) - Fa θ 𝔣 x * sin (θ - t + x)) x := by
  refine (hasDerivAt_aval_along t (hasDerivAt_Q1 S.hs.ne' S.hf x)
    (hasDerivAt_Q2 S.hs.ne' S.hf x)).congr_deriv ?_
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  have e' : sin (θ - t + x) = sin x * cos (θ - t) + cos x * sin (θ - t) := by
    rw [← sin_add]; ring_nf
  rw [e, e']
  ring

theorem continuous_avalCa (t : ℝ) :
    Continuous (fun x => aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x)) :=
  continuous_aval_along t (continuous_Ca1 S.hf) (continuous_Ca2 S.hf)

theorem continuous_avalEB (t : ℝ) :
    Continuous (fun x => aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x)) :=
  continuous_aval_along t (continuous_EB1 S.hf) (continuous_EB2 S.hf)

theorem continuous_avalQ (t : ℝ) :
    Continuous (fun x => aval θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x)) :=
  continuous_aval_along t (continuous_Q1 S.hf) (continuous_Q2 S.hf)

/-! ### Monotonicity along the curves -/

theorem intervalIntegrable_one_sub_rhoA_mul {k : ℝ → ℝ} (hk : Continuous k) (a b : ℝ) :
    IntervalIntegrable (fun x => (1 - rhoA θ φ ψ lam x) * k x) volume a b :=
  (intervalIntegrable_const.sub (S.intervalIntegrable_rhoA a b)).mul_continuousOn
    hk.continuousOn

/-- Along `E_B`, the `α`-wall value at `t` does not decrease where `(1 - ρ_α) sin (x - t) ≥ 0`. -/
theorem avalEB_le (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ (1 - rhoA θ φ ψ lam x) * sin (x - t)) :
    aval θ 𝔣 t (EB1 θ 𝔣 a) (EB2 θ 𝔣 a) ≤ aval θ 𝔣 t (EB1 θ 𝔣 b) (EB2 θ 𝔣 b) :=
  le_of_deriv_off (h := fun x => aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x)) (breaks_countable θ φ ψ)
    (S.continuous_avalEB t) (fun x hx => S.hasDerivAt_avalEB t hx) hab
    (S.intervalIntegrable_one_sub_rhoA_mul (by fun_prop) a b) hpos

/-- Along `E_B`, the `α`-wall value at `t` does not increase where `(1 - ρ_α) sin (x - t) ≤ 0`. -/
theorem avalEB_ge (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hneg : ∀ x ∈ Icc a b, (1 - rhoA θ φ ψ lam x) * sin (x - t) ≤ 0) :
    aval θ 𝔣 t (EB1 θ 𝔣 b) (EB2 θ 𝔣 b) ≤ aval θ 𝔣 t (EB1 θ 𝔣 a) (EB2 θ 𝔣 a) := by
  have := le_of_deriv_off (h := fun x => -aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x))
    (breaks_countable θ φ ψ) (S.continuous_avalEB t).neg
    (fun x hx => (S.hasDerivAt_avalEB t hx).neg) hab
    ((S.intervalIntegrable_one_sub_rhoA_mul (k := fun x => sin (x - t)) (by fun_prop) a b).neg)
    fun x hx => neg_nonneg.mpr (hneg x hx)
  linarith

/-- Along `c_α`, the `α`-wall value at `t` does not increase where `ρ_α sin (t - x) ≤ 0`. -/
theorem avalCa_le (t : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hneg : ∀ x ∈ Icc a b, rhoA θ φ ψ lam x * sin (t - x) ≤ 0) :
    aval θ 𝔣 t (Ca1 θ 𝔣 b) (Ca2 θ 𝔣 b) ≤ aval θ 𝔣 t (Ca1 θ 𝔣 a) (Ca2 θ 𝔣 a) := by
  have := le_of_deriv_off (h := fun x => -aval θ 𝔣 t (Ca1 θ 𝔣 x) (Ca2 θ 𝔣 x))
    (breaks_countable θ φ ψ) (S.continuous_avalCa t).neg
    (fun x hx => (S.hasDerivAt_avalCa t hx).neg) hab
    ((S.intervalIntegrable_rhoA_mul (k := fun x => sin (t - x)) (by fun_prop) a b).neg)
    fun x hx => neg_nonneg.mpr (hneg x hx)
  linarith

/-- `E_B` moves right (`E_B1` increases) where `ρ_α ≤ 1`. -/
theorem EB1_le {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ θ)
    (hρ : ∀ x ∈ Icc a b, rhoA θ φ ψ lam x ≤ 1) : EB1 θ 𝔣 a ≤ EB1 θ 𝔣 b :=
  le_of_deriv_off (breaks_countable θ φ ψ) (continuous_EB1 S.hf)
    (fun x hx => S.hasDerivAt_EB1 hx) hab
    (S.intervalIntegrable_one_sub_rhoA_mul (by fun_prop) a b) fun x hx =>
      mul_nonneg (by linarith [hρ x hx])
        (cos_sub_nonneg_of_mem S.h0 S.h1 ⟨ha.trans hx.1, hx.2.trans hb⟩)

/-- `E_B` moves down (`E_B2` decreases) where `ρ_α ≤ 1`. -/
theorem EB2_le {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ θ)
    (hρ : ∀ x ∈ Icc a b, rhoA θ φ ψ lam x ≤ 1) : EB2 θ 𝔣 b ≤ EB2 θ 𝔣 a := by
  have := le_of_deriv_off (h := fun x => -EB2 θ 𝔣 x) (breaks_countable θ φ ψ)
    (continuous_EB2 S.hf).neg (fun x hx => (S.hasDerivAt_EB2 hx).neg) hab
    (((S.intervalIntegrable_one_sub_rhoA_mul (k := fun x => sin (θ - x)) (by fun_prop)
      a b)).congr (by intro x _; simp only; ring)) fun x hx => by
        have := sin_sub_nonneg_of_mem S.h0 S.h1 ⟨ha.trans hx.1, hx.2.trans hb⟩
        have := hρ x hx
        simp only [neg_nonneg]; nlinarith
  linarith

/-! ### The density on the phases -/

theorem rhoA_of_mid {t : ℝ} (h₁ : φ < t) (h₂ : t ≤ θ - ψ) :
    rhoA θ φ ψ lam t = Ga θ 𝔣 t := by
  rw [rhoA, if_neg (not_le.mpr h₁), if_pos h₂]

theorem rhoA_of_IV {t : ℝ} (h₁ : θ - ψ < t) (h₂ : t ≤ θ - φ) :
    rhoA θ φ ψ lam t = (1 + Ga θ 𝔣 t) / 2 := by
  rw [rhoA, if_neg (by linarith [S.φ_lt_θψ]), if_neg (not_le.mpr h₁), if_pos h₂]

theorem rhoA_of_V {t : ℝ} (h : θ - φ < t) : rhoA θ φ ψ lam t = 1 / 2 := by
  rw [rhoA, if_neg (by linarith [S.φ_lt_θφ]), if_neg (by linarith [S.θψ_lt_θφ]),
    if_neg (not_le.mpr h)]

end Setup

end RA

end FiveSofa

end AngledSofa
