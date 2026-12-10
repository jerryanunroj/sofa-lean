import SofaProof.FiveSofa.Clearance
import SofaProof.AcuteMono.RA.Curves

/-!
# Clearance of the five-phase niche boundary (Section 10.6)

Write `T = θ - ψ`, `h = 1 - G`.  The matching condition `q(φ) = E_B(θ - ψ)` (equation (10.3)) and
the tail velocity `E_B' = (G - 1) v_α` on phases II–III give, for every `t`,

  `∫_φ^T (1 - G(r)) sin (r - t) dr = (f(φ) - τ) sin (t - φ)`

(`integral_tail_eq`), whose values at `t = φ` and `t = φ - π / 2` are the reduced matching
equations (I) and (R) of Proposition 10.2.4.  From these:

* `G(φ) > 1 > G(θ - ψ) = F(ψ)` (`one_lt_Ga_phi`, `Fa_psi_lt_one`), hence `ρ_α ≤ 1` after `θ - ψ`;
* **Lemma 10.6.2 / Lemma 8.5.2** (clearance on the core and the adjacent tail): for
  `t ∈ [φ, θ]` the `α`-wall at `t` stays at distance `≥ 1` behind the core `q|[φ, t]`
  (`avalQ_ge`) and the tail `E_B|[θ - ψ, θ]` (`avalEB_ge_all`);
* **Lemma 10.6.3** (one line separates the opposite tail): for `t ∈ [0, φ]` the line through
  `q(φ) = E_B(θ - ψ)` with normal `u_α(θ - ψ)` separates the wedge at `t` from the tail
  (`avalQ_le_sep`, `not_inWedge_of_sep`);
* **Theorem 10.6.4 (d)**: the niche boundary `Σ = E_D|[0, ψ] ∪ q|[φ, θ - φ] ∪ E_B|[θ - ψ, θ]`
  meets no open wedge (`not_inWedge_EB`, `not_inWedge_Q`, `not_inWedge_ED`), and neither does
  any point above and outside the two tails (`not_inWedge_of_ge_EB`, `not_inWedge_of_le_ED`).
-/

noncomputable section

namespace AngledSofa

namespace FiveSofa

namespace RA

open Real Set MeasureTheory Filter Topology FivePhase

/-- The reflection `t ↦ θ - t`, `x ↦ M - x` exchanges the wedges. -/
theorem inWedge_mirror {θ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (t x y : ℝ) :
    InWedge θ f t x y ↔ InWedge θ f (θ - t) (Mid θ f - x) y := by
  have e1 := aval_eq_bval (θ := θ) hf t x y
  have e2 := bval_eq_aval (θ := θ) hf t x y
  unfold InWedge
  rw [e1, e2]
  exact and_comm

/-- The trigonometric identity behind the proof of Lemma 8.5.2. -/
theorem trig_clear (r t z a : ℝ) :
    sin (z - a) * sin (r - t) = sin (z - t) * sin (r - a) + sin (t - a) * sin (r - z) := by
  simp only [sin_sub]; ring

namespace Setup

variable {θ φ ψ lam : ℝ} (S : Setup θ φ ψ lam)
include S

-- The `Setup` argument is kept on every lemma so that dot notation `S.foo` works.
set_option linter.unusedSectionVars false

local notation "𝔣" => fivePhaseArm θ φ ψ lam

theorem φθ : φ ≤ θ := by linarith [S.φ_lt_θφ, S.φpos]
theorem θψ_le : θ - ψ ≤ θ := by linarith [S.φpos, S.φψ]
theorem mem_T : θ - ψ ∈ Icc 0 θ := ⟨by linarith [S.φ_lt_θψ, S.φpos], S.θψ_le⟩
theorem mem_φ : φ ∈ Icc 0 θ := ⟨S.φpos.le, S.φθ⟩

/-- The matching condition (10.3), first coordinate. -/
theorem match1 : Q1 θ 𝔣 φ = EB1 θ 𝔣 (θ - ψ) := by
  have := congrArg (fun p => p 0) S.matching
  simp only [innerCorner_fst, tailB_fst] at this
  simp only [Q1, EB1, Ca1, Y1]; linarith

/-- The matching condition (10.3), second coordinate. -/
theorem match2 : Q2 θ 𝔣 φ = EB2 θ 𝔣 (θ - ψ) := by
  have := congrArg (fun p => p 1) S.matching
  simp only [innerCorner_snd, tailB_snd] at this
  simp only [Q2, EB2, Ca2, Y2]; linarith

/-- `E_B = q - (f - τ) v_α`, projected on `u_α(t)`. -/
theorem aval_EB_of_Q (t x : ℝ) : aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x) =
    aval θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) - (𝔣 x - tan (θ / 2)) * sin (t - x) := by
  have h1 := innerCorner_sub_tailB_fst S.hs.ne' 𝔣 x
  have h2 := innerCorner_sub_tailB_snd S.hs.ne' 𝔣 x
  rw [innerCorner_fst, tailB_fst] at h1
  rw [innerCorner_snd, tailB_snd] at h2
  have e1 : EB1 θ 𝔣 x = Q1 θ 𝔣 x + (𝔣 x - tan (θ / 2)) * cos (θ - x) := by
    simp only [Q1, EB1, Ca1, Y1]; linarith
  have e2 : EB2 θ 𝔣 x = Q2 θ 𝔣 x - (𝔣 x - tan (θ / 2)) * sin (θ - x) := by
    simp only [Q2, EB2, Ca2, Y2]; linarith
  rw [aval_sub θ 𝔣 t _ _ (Q1 θ 𝔣 x) (Q2 θ 𝔣 x), e1, e2]
  have e : sin (t - x) = sin (θ - x) * cos (θ - t) - cos (θ - x) * sin (θ - t) := by
    rw [← sin_sub]; ring_nf
  rw [e]; ring

/-- The tail `E_B` on phases II–III, projected on `u_α(t)` (Lemma 8.5.1). -/
theorem integral_tail {a b : ℝ} (ha : φ ≤ a) (hab : a ≤ b) (hb : b ≤ θ - ψ) (t : ℝ) :
    ∫ r in a..b, (1 - Ga θ 𝔣 r) * sin (r - t) =
      aval θ 𝔣 t (EB1 θ 𝔣 b) (EB2 θ 𝔣 b) - aval θ 𝔣 t (EB1 θ 𝔣 a) (EB2 θ 𝔣 a) := by
  have hG := continuous_Ga (θ := θ) S.hf
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (S.continuous_avalEB t).continuousOn (fun x hx => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hx' : x ∉ breaks θ φ ψ := by
    simp only [breaks, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨(by linarith [hx.1] : φ < x).ne', (by linarith [hx.2] : x < θ - ψ).ne,
      (by linarith [hx.2, S.θψ_lt_θφ] : x < θ - φ).ne⟩
  have := S.hasDerivAt_avalEB t hx'
  rwa [S.rhoA_of_mid (by linarith [hx.1]) (by linarith [hx.2])] at this

/-- The matching condition as a family of moment identities. -/
theorem integral_tail_eq (t : ℝ) :
    ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - t) = (𝔣 φ - tan (θ / 2)) * sin (t - φ) := by
  rw [S.integral_tail le_rfl S.φ_lt_θψ.le le_rfl t, ← S.match1, ← S.match2, S.aval_EB_of_Q]
  ring

/-- Equation (I) of Proposition 10.2.4. -/
theorem momentI_eq : ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - φ) = 0 := by
  rw [S.integral_tail_eq]; simp

/-- Equation (R) of Proposition 10.2.4. -/
theorem momentR_eq :
    ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 r) * cos (r - φ) = -(𝔣 φ - tan (θ / 2)) := by
  calc ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 r) * cos (r - φ)
      = ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - (φ - π / 2)) :=
        intervalIntegral.integral_congr fun r _ => by
          rw [show r - (φ - π / 2) = (r - φ) + π / 2 by ring, sin_add_pi_div_two]
    _ = (𝔣 φ - tan (θ / 2)) * sin (φ - π / 2 - φ) := S.integral_tail_eq _
    _ = -(𝔣 φ - tan (θ / 2)) := by
        rw [show φ - π / 2 - φ = -(π / 2) by ring, sin_neg, sin_pi_div_two]; ring

theorem continuous_one_sub_Ga : Continuous (fun r => 1 - Ga θ 𝔣 r) :=
  continuous_const.sub (continuous_Ga S.hf)

/-- `G(φ) > 1` (proof of Lemma 10.6.2). -/
theorem one_lt_Ga_phi : 1 < Ga θ 𝔣 φ := by
  by_contra hle
  push Not at hle
  have hG := continuous_Ga (θ := θ) S.hf
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun r => (1 - Ga θ 𝔣 r) * sin (r - φ)) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun r hr => mul_pos (by linarith [S.Ga_lt S.mem_φ ⟨by linarith [hr.1, S.φpos],
        by linarith [hr.2, S.θψ_le]⟩ hr.1])
      (sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2, S.θψ_le, S.h1, pi_pos, S.φpos])))
    S.φ_lt_θψ
  linarith [S.momentI_eq]

/-- `F(ψ) = G(θ - ψ) < 1` (proof of Lemma 10.6.2). -/
theorem Ga_T_lt_one : Ga θ 𝔣 (θ - ψ) < 1 := by
  by_contra hle
  push Not at hle
  have hG := continuous_Ga (θ := θ) S.hf
  have := intervalIntegral.intervalIntegral_pos_of_pos_on
    (f := fun r => -((1 - Ga θ 𝔣 r) * sin (r - φ)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun r hr => neg_pos.mpr (mul_neg_of_neg_of_pos (by
        linarith [S.Ga_lt ⟨by linarith [hr.1, S.φpos], by linarith [hr.2, S.θψ_le]⟩ S.mem_T hr.2])
      (sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2, S.θψ_le, S.h1, pi_pos, S.φpos]))))
    S.φ_lt_θψ
  rw [intervalIntegral.integral_neg] at this
  linarith [S.momentI_eq]

theorem Fa_psi_lt_one : Fa θ 𝔣 ψ < 1 := by
  have := S.Ga_T_lt_one
  rwa [Ga_eq, sub_sub_cancel] at this

/-- `ρ_α ≤ 1` on phases IV and V. -/
theorem rhoA_le_one {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) : rhoA θ φ ψ lam x ≤ 1 := by
  rcases eq_or_lt_of_le hx.1 with e | e
  · rw [← e, S.rhoA_of_mid S.φ_lt_θψ le_rfl]; exact S.Ga_T_lt_one.le
  rcases le_or_gt x (θ - φ) with h | h
  · rw [S.rhoA_of_IV e h]
    have := S.Ga_le S.mem_T ⟨by linarith [S.mem_T.1], hx.2⟩ e.le
    linarith [S.Ga_T_lt_one]
  · rw [S.rhoA_of_V h]; norm_num

/-- The zero `z ∈ (φ, θ - ψ)` of `1 - G`. -/
theorem exists_zero : ∃ z ∈ Ioo φ (θ - ψ), Ga θ 𝔣 z = 1 := by
  have hc := S.continuous_one_sub_Ga
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (f := fun r => 1 - Ga θ 𝔣 r) S.φ_lt_θψ.le
    hc.continuousOn (show (0 : ℝ) ∈ Icc (1 - Ga θ 𝔣 φ) (1 - Ga θ 𝔣 (θ - ψ)) from
      ⟨by linarith [S.one_lt_Ga_phi], by linarith [S.Ga_T_lt_one]⟩)
  have hz0 : 1 - Ga θ 𝔣 z = 0 := hz0
  refine ⟨z, ⟨?_, ?_⟩, by linarith⟩
  · rcases eq_or_lt_of_le hz.1 with e | e
    · rw [← e] at hz0; linarith [S.one_lt_Ga_phi]
    · exact e
  · rcases eq_or_lt_of_le hz.2 with e | e
    · rw [e] at hz0; linarith [S.Ga_T_lt_one]
    · exact e

/-- **Lemma 8.5.2 on phases II–III**: the `α`-wall at `t ∈ [φ, θ - ψ]` clears `q(φ)`. -/
theorem avalQφ_ge {t : ℝ} (ht : t ∈ Icc φ (θ - ψ)) :
    -1 ≤ aval θ 𝔣 t (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) := by
  have hG := continuous_Ga (θ := θ) S.hf
  have hI := S.integral_tail ht.1 ht.2 le_rfl t
  rw [aval_EB_self, ← S.match1, ← S.match2] at hI
  suffices h : 0 ≤ ∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - t) by linarith
  obtain ⟨z, hz, hz1⟩ := S.exists_zero
  have hzθ : z ∈ Icc 0 θ := ⟨by linarith [hz.1, S.φpos], by linarith [hz.2, S.θψ_le]⟩
  have hmem : ∀ r ∈ Icc φ (θ - ψ), r ∈ Icc 0 θ := fun r hr =>
    ⟨by linarith [hr.1, S.φpos], by linarith [hr.2, S.θψ_le]⟩
  have hsgn_ge : ∀ r ∈ Icc φ (θ - ψ), z ≤ r → 0 ≤ 1 - Ga θ 𝔣 r := fun r hr hzr => by
    linarith [S.Ga_le hzθ (hmem r hr) hzr]
  have hsgn_le : ∀ r ∈ Icc φ (θ - ψ), r ≤ z → 1 - Ga θ 𝔣 r ≤ 0 := fun r hr hrz => by
    linarith [S.Ga_le (hmem r hr) hzθ hrz]
  have hπ : θ - ψ - φ < π := by linarith [S.θψ_le, S.h1, pi_pos, S.φpos]
  have hθπ : θ < π := by linarith [S.h1, pi_pos]
  rcases le_total z t with hzt | htz
  · refine intervalIntegral.integral_nonneg ht.2 fun r hr => mul_nonneg
      (hsgn_ge r ⟨ht.1.trans hr.1, hr.2⟩ (hzt.trans hr.1))
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2, ht.1]))
  -- `t ≤ z`: compare with the moment identity (I)
  have hint : ∀ c : ℝ, IntervalIntegrable (fun r => (1 - Ga θ 𝔣 r) * sin (r - c)) volume
      t (θ - ψ) := fun c => Continuous.intervalIntegrable (by fun_prop) _ _
  have key : sin (z - φ) * ∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - t) =
      sin (z - t) * (∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - φ)) +
        sin (t - φ) * ∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - z) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((hint φ).const_mul _) ((hint z).const_mul _)]
    refine intervalIntegral.integral_congr fun r _ => ?_
    show sin (z - φ) * ((1 - Ga θ 𝔣 r) * sin (r - t)) =
      sin (z - t) * ((1 - Ga θ 𝔣 r) * sin (r - φ)) + sin (t - φ) * ((1 - Ga θ 𝔣 r) * sin (r - z))
    linear_combination (1 - Ga θ 𝔣 r) * trig_clear r t z φ
  have hJ : 0 ≤ ∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - φ) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (f := fun r => (1 - Ga θ 𝔣 r) * sin (r - φ)) (a := φ) (b := t) (c := θ - ψ)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hint φ)
    rw [S.momentI_eq] at hsplit
    have : 0 ≤ ∫ r in φ..t, -((1 - Ga θ 𝔣 r) * sin (r - φ)) :=
      intervalIntegral.integral_nonneg ht.1 fun r hr => neg_nonneg.mpr
        (mul_nonpos_of_nonpos_of_nonneg
        (hsgn_le r ⟨hr.1, hr.2.trans ht.2⟩ (hr.2.trans htz))
        (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1]) (by linarith [hr.2, ht.2, hπ])))
    rw [intervalIntegral.integral_neg] at this
    linarith
  have hK : 0 ≤ ∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - z) := by
    refine intervalIntegral.integral_nonneg ht.2 fun r hr => ?_
    have hr' : r ∈ Icc φ (θ - ψ) := ⟨ht.1.trans hr.1, hr.2⟩
    rcases le_total z r with hzr | hrz
    · exact mul_nonneg (hsgn_ge r hr' hzr)
        (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hr.2, hz.1]))
    · exact mul_nonneg_of_nonpos_of_nonpos (hsgn_le r hr' hrz)
        (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hr.1, ht.1, hz.2]))
  have h1 : 0 < sin (z - φ) := sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2])
  have h2 : 0 ≤ sin (z - t) := sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [ht.1, hz.2])
  have h3 : 0 ≤ sin (t - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
    (by linarith [ht.2])
  have : 0 ≤ sin (z - φ) * ∫ r in t..θ - ψ, (1 - Ga θ 𝔣 r) * sin (r - t) := by
    rw [key]; exact add_nonneg (mul_nonneg h2 hJ) (mul_nonneg h3 hK)
  exact (mul_nonneg_iff_of_pos_left h1).mp this

/-- The adjacent tail after `t` (proof of Lemma 10.6.2). -/
theorem avalEB_ge_late {t : ℝ} (ht : t ∈ Icc (θ - ψ) θ) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    -1 ≤ aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x) := by
  rcases le_total t x with htx | hxt
  · have := S.avalEB_le t htx fun r hr => mul_nonneg
      (by linarith [S.rhoA_le_one ⟨ht.1.trans hr.1, hr.2.trans hx.2⟩])
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
        (by linarith [hr.2, hx.2, ht.1, S.mem_T.1, S.h1, pi_pos]))
    rw [aval_EB_self] at this; exact this
  · have := S.avalEB_ge t hxt fun r hr => mul_nonpos_of_nonneg_of_nonpos
      (by linarith [S.rhoA_le_one ⟨hx.1.trans hr.1, hr.2.trans ht.2⟩])
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr.2])
        (by linarith [hr.1, hx.1, ht.2, S.mem_T.1, S.h1, pi_pos]))
    rw [aval_EB_self] at this; exact this

/-- The `α`-wall at any `t ∈ [φ, θ]` clears the junction `q(φ) = E_B(θ - ψ)`. -/
theorem avalQφ_ge_all {t : ℝ} (ht : t ∈ Icc φ θ) :
    -1 ≤ aval θ 𝔣 t (Q1 θ 𝔣 φ) (Q2 θ 𝔣 φ) := by
  rcases le_total t (θ - ψ) with h | h
  · exact S.avalQφ_ge ⟨ht.1, h⟩
  · rw [S.match1, S.match2]
    exact S.avalEB_ge_late ⟨h, ht.2⟩ ⟨le_rfl, S.θψ_le⟩

/-- **Lemma 10.6.2 (core)**: for `t ∈ [φ, θ]` the `α`-wall at `t` clears `q|[φ, t]`. -/
theorem avalQ_ge {t : ℝ} (ht : t ∈ Icc φ θ) {x : ℝ} (hx : x ∈ Icc φ t) :
    -1 ≤ aval θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) := by
  have hmin := min_le_of_sign_once (h := fun x => aval θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x))
    (h' := fun y => Ga θ 𝔣 y * sin (t - y) - Fa θ 𝔣 y * sin (θ - t + y))
    (S.continuous_avalQ t).continuousOn (fun y _ => S.hasDerivAt_avalQ t y) ?_ hx
  · rw [aval_Q_self S.hs.ne'] at hmin
    exact (le_min (S.avalQφ_ge_all ht) le_rfl).trans hmin
  intro y z hy hz hyz hneg
  have hy' : y ∈ Icc 0 θ := ⟨by linarith [hy.1, S.φpos], by linarith [hy.2, ht.2]⟩
  have hz' : z ∈ Icc 0 θ := ⟨by linarith [hz.1, S.φpos], by linarith [hz.2, ht.2]⟩
  have hGz := S.Ga_le hy' hz' hyz
  have hFz := S.Fa_le hy' hz' hyz
  have hG0 := S.Ga_nonneg hy'
  have hF0 := S.Fa_nonneg hy'
  have hsz : 0 ≤ sin (t - z) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.2]) (by linarith [hz.1, S.φpos, ht.2, S.h1, pi_pos])
  have hpy : 0 < sin (θ - t + y) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hy.1, S.φpos, ht.2]) (by linarith [hy.2, S.h1, S.h0, pi_pos])
  have hpz : 0 ≤ sin (θ - t + z) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hz.1, S.φpos, ht.2]) (by linarith [hz.2, S.h1, pi_pos])
  have hid := trig_sep₁ θ (z - y) (t - z)
  rw [show θ - (t - z) = θ - t + z by ring, show z - y + (t - z) = t - y by ring,
    show θ - (t - y) = θ - t + y by ring] at hid
  have hszy : 0 ≤ sin (z - y) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hz.2, hy.1, S.φpos, ht.2, S.h1, pi_pos])
  -- `G(z) sin(t - z) sin(θ - t + y) ≤ F(z) sin(θ - t + z) sin(θ - t + y)`
  have hcross : sin (t - z) * sin (θ - t + y) ≤ sin (t - y) * sin (θ - t + z) := by
    nlinarith [mul_nonneg S.hs.le hszy]
  have step1 : Ga θ 𝔣 z * (sin (t - z) * sin (θ - t + y)) ≤
      Ga θ 𝔣 y * (sin (t - y) * sin (θ - t + z)) :=
    (mul_le_mul_of_nonneg_right hGz (mul_nonneg hsz hpy.le)).trans
      (mul_le_mul_of_nonneg_left hcross hG0)
  have step2 : Ga θ 𝔣 y * sin (t - y) * sin (θ - t + z) ≤
      Fa θ 𝔣 y * sin (θ - t + y) * sin (θ - t + z) :=
    mul_le_mul_of_nonneg_right (by linarith) hpz
  have step3 : Fa θ 𝔣 y * sin (θ - t + y) * sin (θ - t + z) ≤
      Fa θ 𝔣 z * sin (θ - t + z) * sin (θ - t + y) := by
    have := mul_le_mul_of_nonneg_right hFz (mul_nonneg hpy.le hpz)
    linarith
  have : (Ga θ 𝔣 z * sin (t - z) - Fa θ 𝔣 z * sin (θ - t + z)) * sin (θ - t + y) ≤ 0 := by
    nlinarith
  by_contra hpos
  push Not at hpos
  nlinarith [mul_pos hpos hpy]

/-- **Lemma 10.6.2 (adjacent tail)**: for `t ∈ [φ, θ]` the `α`-wall at `t` clears
`E_B|[θ - ψ, θ]`. -/
theorem avalEB_ge_all {t : ℝ} (ht : t ∈ Icc φ θ) {x : ℝ} (hx : x ∈ Icc (θ - ψ) θ) :
    -1 ≤ aval θ 𝔣 t (EB1 θ 𝔣 x) (EB2 θ 𝔣 x) := by
  rcases le_total (θ - ψ) t with h | h
  · exact S.avalEB_ge_late ⟨h, ht.2⟩ hx
  · have := S.avalEB_le t hx.1 fun r hr => mul_nonneg
      (by linarith [S.rhoA_le_one ⟨hr.1, hr.2.trans hx.2⟩])
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
        (by linarith [hr.2, hx.2, ht.1, S.φpos, S.h1, pi_pos]))
    rw [← S.match1, ← S.match2] at this
    linarith [S.avalQφ_ge_all ht]

/-- The bound `f(φ) - τ ≤ (G(φ) - 1) sin (θ - ψ - φ)`, from (R) (proof of Lemma 10.6.3). -/
theorem f_phi_le : 𝔣 φ - tan (θ / 2) ≤ (Ga θ 𝔣 φ - 1) * sin (θ - ψ - φ) := by
  have hG := continuous_Ga (θ := θ) S.hf
  have hmono : ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 φ) * cos (r - φ) ≤
      ∫ r in φ..θ - ψ, (1 - Ga θ 𝔣 r) * cos (r - φ) :=
    intervalIntegral.integral_mono_on S.φ_lt_θψ.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun r hr => by
        have := S.Ga_le S.mem_φ ⟨by linarith [hr.1, S.φpos], by linarith [hr.2, S.θψ_le]⟩ hr.1
        have : 0 ≤ cos (r - φ) := cos_nonneg_of_mem_Icc
          ⟨by linarith [hr.1, pi_pos], by linarith [hr.2, S.θψ_le, S.h1, S.φpos]⟩
        nlinarith
  rw [S.momentR_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right (fun x => cos x) φ, integral_cos, sub_self,
    sin_zero, sub_zero] at hmono
  linarith

/-- **Lemma 10.6.3**: for `t ∈ [0, φ]`, `q(t)` lies behind the line through
`q(φ) = E_B(θ - ψ)` with normal `u_α(θ - ψ)`. -/
theorem avalQ_le_sep {t : ℝ} (ht : t ∈ Icc 0 φ) :
    aval θ 𝔣 (θ - ψ) (Q1 θ 𝔣 t) (Q2 θ 𝔣 t) ≤ -1 := by
  have hm : MonotoneOn (fun x => aval θ 𝔣 (θ - ψ) (Q1 θ 𝔣 x) (Q2 θ 𝔣 x)) (Icc 0 φ) := by
    refine monotoneOn_Icc_of_deriv (S.continuous_avalQ _).continuousOn
      (fun x _ => S.hasDerivAt_avalQ _ x) fun x hx => ?_
    rw [show θ - (θ - ψ) + x = ψ + x by ring]
    have hx' : x ∈ Icc 0 θ := ⟨hx.1.le, by linarith [hx.2, S.φθ]⟩
    have hGx := S.Ga_le hx' S.mem_φ hx.2.le
    have hFx := S.Fa_le hx' S.mem_φ hx.2.le
    have hF0 := S.Fa_nonneg hx'
    have hG1 := S.one_lt_Ga_phi
    have hs1 : sin (θ - ψ - φ) ≤ sin (θ - ψ - x) :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [S.φ_lt_θψ, pi_pos])
        (by linarith [hx.1, S.θψ_le, S.h1]) (by linarith [hx.2])
    have hs0 : 0 ≤ sin (θ - ψ - φ) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [S.φ_lt_θψ]) (by linarith [S.θψ_le, S.h1, pi_pos,
        S.φpos])
    have hs2 : sin (ψ + x) ≤ sin θ :=
      sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, S.φψ, S.φpos, pi_pos]) S.h1
        (by linarith [hx.2, S.φψ, S.ψθ])
    have hs3 : 0 ≤ sin (ψ + x) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, S.φψ, S.φpos])
        (by linarith [hx.2, S.φψ, S.ψθ, S.h1, pi_pos])
    have hkey := S.f_phi_le
    have hFφ : 𝔣 φ - tan (θ / 2) = sin θ * Fa θ 𝔣 φ := by
      rw [Fa]; field_simp [S.hs.ne']
    -- `G(x) sin(T - x) ≥ G(φ) sin(T - φ) ≥ s F(φ) ≥ s F(x) ≥ F(x) sin(ψ + x)`
    have a1 : Ga θ 𝔣 φ * sin (θ - ψ - φ) ≤ Ga θ 𝔣 x * sin (θ - ψ - x) :=
      mul_le_mul hGx hs1 hs0 (by linarith)
    have a2 : Fa θ 𝔣 x * sin (ψ + x) ≤ Fa θ 𝔣 φ * sin θ :=
      mul_le_mul hFx hs2 hs3 (by linarith)
    nlinarith
  have := hm ht ⟨S.φpos.le, le_rfl⟩ ht.2
  simp only at this
  rw [S.match1, S.match2, aval_EB_self] at this
  exact this

/-- **Lemma 10.6.3 (separation)**: for `t ∈ [0, φ]`, no point on or in front of the line through
`q(φ)` with normal `u_α(θ - ψ)` lies in the wedge at `t`. -/
theorem not_inWedge_of_sep {t : ℝ} (ht : t ∈ Icc 0 φ) {x y : ℝ}
    (h : -1 ≤ aval θ 𝔣 (θ - ψ) x y) : ¬ InWedge θ 𝔣 t x y := by
  intro hw
  have hsep := inWedge_sep S.h0 S.h1 ⟨ht.1, ht.2.trans S.φθ⟩
    ⟨by linarith [ht.2, S.φ_lt_θψ], S.θψ_le⟩ hw
  have e := aval_sub θ 𝔣 (θ - ψ) x y (Q1 θ 𝔣 t) (Q2 θ 𝔣 t)
  linarith [S.avalQ_le_sep ht]

/-- Points above and to the right of a point of the tail `E_B|[θ - ψ, θ]` lie in no wedge
(Theorem 10.6.4, Proposition 10.6.6). -/
theorem not_inWedge_of_ge_EB {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (θ - ψ) θ) {t : ℝ} (ht : t ∈ Icc 0 θ)
    {x y : ℝ} (hx : EB1 θ 𝔣 x₀ ≤ x) (hy : EB2 θ 𝔣 x₀ ≤ y) : ¬ InWedge θ 𝔣 t x y := by
  rcases le_or_gt φ t with h | h
  · rintro ⟨ha, -⟩
    have := aval_le_aval S.h0 S.h1 (f := 𝔣) ht hx hy
    linarith [S.avalEB_ge_all ⟨h, ht.2⟩ hx₀]
  · exact S.not_inWedge_of_sep ⟨ht.1, h.le⟩
      ((S.avalEB_ge_all ⟨S.φ_lt_θψ.le, S.θψ_le⟩ hx₀).trans
        (aval_le_aval S.h0 S.h1 S.mem_T hx hy))

/-- **Theorem 10.6.4 (d), tail `E_B`**. -/
theorem not_inWedge_EB {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (θ - ψ) θ) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ¬ InWedge θ 𝔣 t (EB1 θ 𝔣 x₀) (EB2 θ 𝔣 x₀) :=
  S.not_inWedge_of_ge_EB hx₀ ht le_rfl le_rfl

/-- Points above and to the left of a point of the tail `E_D|[0, ψ]` lie in no wedge. -/
theorem not_inWedge_of_le_ED {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 ψ) {t : ℝ} (ht : t ∈ Icc 0 θ)
    {x y : ℝ} (hx : x ≤ ED1 θ 𝔣 x₀) (hy : ED2 θ 𝔣 x₀ ≤ y) : ¬ InWedge θ 𝔣 t x y := by
  rw [inWedge_mirror S.hf]
  rw [ED1_eq S.hf] at hx
  rw [ED2_eq S.hf] at hy
  exact S.not_inWedge_of_ge_EB ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by linarith) hy

/-- **Theorem 10.6.4 (d), tail `E_D`**. -/
theorem not_inWedge_ED {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 ψ) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ¬ InWedge θ 𝔣 t (ED1 θ 𝔣 x₀) (ED2 θ 𝔣 x₀) :=
  S.not_inWedge_of_le_ED hx₀ ht le_rfl le_rfl

/-- **Theorem 10.6.4 (d), core**: the core `q|[φ, θ - φ]` meets no open wedge. -/
theorem not_inWedge_Q {x : ℝ} (hx : x ∈ Icc φ (θ - φ)) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ¬ InWedge θ 𝔣 t (Q1 θ 𝔣 x) (Q2 θ 𝔣 x) := by
  rcases le_total x t with hxt | htx
  · rintro ⟨ha, -⟩
    linarith [S.avalQ_ge ⟨hx.1.trans hxt, ht.2⟩ ⟨hx.1, hxt⟩]
  · rw [inWedge_mirror S.hf, ← Q1_sub S.hs.ne' S.hf, ← Q2_sub S.hs.ne' S.hf x]
    rintro ⟨ha, -⟩
    linarith [S.avalQ_ge (t := θ - t) ⟨by linarith [hx.2], by linarith [ht.1]⟩
      (x := θ - x) ⟨by linarith [hx.2], by linarith⟩]

end Setup

end RA

end FiveSofa

end AngledSofa
