import SofaProof.Paper.Ch10_L1062
import SofaProof.FiveSofa.OClearance

/-!
# Lemma 10.6.3: one line separates the opposite tail (general form)

**Lemma 10.6.3 (One line separates the opposite tail).** Under the hypotheses of Lemma 10.6.2
suppose `φ + 2L ≤ π` and, for `0 ≤ x ≤ φ`, `F(x) ≤ F(φ)` and `sG(x) ≥ (G(φ) − 1) sin(ψ + x)`.
Then for `0 ≤ x ≤ φ` and `θ − ψ ≤ t ≤ θ`, the normal `n = u_α(θ−ψ) = (sin ψ, cos ψ)` satisfies
`n · q(x) ≤ n · q(φ) ≤ n · E_B(t)`. In particular the open wedge at `x` misses the entire B-tail.

## Formalization

The hypotheses are `Hyp1062 θ φ ψ f f' S` (Lemma 10.6.2, for `0 < θ < π` and either pattern)
together with the three printed inequalities. `n · p` is `sepN ψ p₁ p₂ = p₁ sin ψ + p₂ cos ψ`.
The proof is the printed one: `n · q' = G(x) sin(θ − ψ − x) − F(x) sin(ψ + x) ≥ 0` by (10.4)
(`sepN_Q_le`); `E_B(θ − ψ) = q(φ)` by reflection (`EB_match`) and (10.6) by Lemma 13.2.5
(`sepN_Q_le_EB`); `n` is a positive combination of the two wall normals at `x`
(`FiveSofa.inWedge_sep'`, giving `sepN_lt_of_inWedge`). The main statement is
`Paper.lemma1063`.
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set MeasureTheory Filter Topology FiveSofa Ch13

/-- The projection `n · p` onto `n = u_α(θ − ψ) = (sin ψ, cos ψ)`. -/
def sepN (ψ x y : ℝ) : ℝ := x * sin ψ + y * cos ψ

namespace Hyp1062

variable {θ φ ψ : ℝ} {f f' : ℝ → ℝ} {S : Set ℝ} (H : Hyp1062 θ φ ψ f f' S)
include H

set_option linter.unusedSectionVars false

/-- The mirror of the junction: `E_B(θ − ψ) = q(φ)`. -/
theorem EB_match : EB1 θ f (θ - ψ) = Q1 θ f φ ∧ EB2 θ f (θ - ψ) = Q2 θ f φ := by
  have e1 := ED1_eq (θ := θ) H.hf ψ
  have e2 := ED2_eq (θ := θ) H.hf ψ
  have e3 := Q1_sub H.hs.ne' H.hf φ
  have e4 := Q2_sub H.hs.ne' H.hf φ
  have m1 := H.match1
  have m2 := H.match2
  constructor <;> linarith

theorem aval_sepN (x y : ℝ) :
    aval θ f (θ - ψ) x y = sepN ψ x y - sepN ψ (Y1 θ f (θ - ψ)) (Y2 θ f (θ - ψ)) := by
  simp only [aval, sepN, sub_sub_cancel]; ring

/-- `n · q' = G(x) sin(θ − ψ − x) − F(x) sin(ψ + x)`. -/
theorem hasDerivAt_sepNQ (x : ℝ) :
    HasDerivAt (fun x => sepN ψ (Q1 θ f x) (Q2 θ f x))
      (Ga θ f x * sin (θ - ψ - x) - Fa θ f x * sin (ψ + x)) x := by
  have h := ((hasDerivAt_Q1 H.hs.ne' H.hf x).mul_const (sin ψ)).add
    ((hasDerivAt_Q2 H.hs.ne' H.hf x).mul_const (cos ψ))
  refine h.congr_deriv ?_
  simp only [show θ - ψ - x = (θ - x) - ψ by ring, sin_sub, sin_add]; ring

/-- **Lemma 10.6.3**, first inequality: `n · q(x) ≤ n · q(φ)` for `0 ≤ x ≤ φ`. -/
theorem sepN_Q_le (hP : φ + 2 * (θ - φ - ψ) ≤ π)
    (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {x : ℝ} (hx : x ∈ Icc 0 φ) :
    sepN ψ (Q1 θ f x) (Q2 θ f x) ≤ sepN ψ (Q1 θ f φ) (Q2 θ f φ) := by
  have hm : MonotoneOn (fun x => sepN ψ (Q1 θ f x) (Q2 θ f x)) (Icc 0 φ) := by
    refine monotoneOn_Icc_of_deriv
      (fun x _ => (H.hasDerivAt_sepNQ x).continuousAt.continuousWithinAt)
      (fun x _ => H.hasDerivAt_sepNQ x) fun x hx => ?_
    obtain ⟨hs1, hs2, hs3, hs4⟩ := H.signs
    set L := θ - φ - ψ
    have hL0 : 0 ≤ L := by linarith [H.hψχ]
    have hsL : sin L ≤ sin (θ - ψ - x) := by
      rcases le_total (θ - ψ - x) (π / 2) with h | h
      · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [H.hL, pi_pos]) h
          (by linarith [hx.2])
      · rw [← sin_pi_sub (θ - ψ - x)]
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [H.hL, pi_pos]) (by linarith)
          (by linarith [hx.1])
    have hsL0 : 0 ≤ sin L := sin_nonneg_of_nonneg_of_le_pi hL0 (by linarith [H.hL, pi_pos])
    have hs3' : 0 ≤ sin (ψ + x) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, H.hφψ, H.hφ])
        (by linarith [hx.2, H.hψχ, H.hπ])
    have hx' : x ∈ Icc 0 φ := ⟨hx.1.le, hx.2.le⟩
    have hGx := hG x hx'
    have hFx := hF x hx'
    have hGx0 : 0 ≤ Ga θ f x := by
      have : 0 ≤ (Ga θ f φ - 1) * sin (ψ + x) := mul_nonneg (by linarith) hs3'
      exact (mul_nonneg_iff_of_pos_left H.hs).mp (this.trans hGx)
    have a1 : sin θ * Ga θ f x * sin L ≤ sin θ * Ga θ f x * sin (θ - ψ - x) :=
      mul_le_mul_of_nonneg_left hsL (mul_nonneg H.hs.le hGx0)
    have a2 : (Ga θ f φ - 1) * sin (ψ + x) * sin L ≤ sin θ * Ga θ f x * sin L :=
      mul_le_mul_of_nonneg_right hGx hsL0
    have a3 : sin θ * Fa θ f φ * sin (ψ + x) ≤ (Ga θ f φ - 1) * sin L * sin (ψ + x) :=
      mul_le_mul_of_nonneg_right hs4 hs3'
    have a4 : Fa θ f x * sin (ψ + x) ≤ Fa θ f φ * sin (ψ + x) :=
      mul_le_mul_of_nonneg_right hFx hs3'
    have : sin θ * (Fa θ f x * sin (ψ + x)) ≤ sin θ * (Ga θ f x * sin (θ - ψ - x)) := by
      nlinarith [mul_le_mul_of_nonneg_left a4 H.hs.le]
    have := le_of_mul_le_mul_left this H.hs
    linarith
  exact hm hx ⟨H.hφ.le, le_rfl⟩ hx.2

/-- **Lemma 10.6.3**, second inequality, (10.6): `n · q(φ) ≤ n · E_B(t)` for `θ − ψ ≤ t ≤ θ`. -/
theorem sepN_Q_le_EB {t : ℝ} (ht : t ∈ Icc (θ - ψ) θ) :
    sepN ψ (Q1 θ f φ) (Q2 θ f φ) ≤ sepN ψ (EB1 θ f t) (EB2 θ f t) := by
  have hT : θ - ψ ∈ Icc 0 θ := ⟨by linarith [H.ψθ], by linarith [H.hφ, H.hφψ]⟩
  have htθ : t ∈ Icc 0 θ := ⟨hT.1.trans ht.1, ht.2⟩
  have e := lemma_13_2_5_AEB H.h0 H.hs.ne' H.hf H.hS H.hd H.hi hT htθ
  have e0 := aval_EB_self θ f (θ - ψ)
  rw [H.EB_match.1, H.EB_match.2] at e0
  rw [H.aval_sepN] at e
  rw [H.aval_sepN] at e0
  have hI : ∫ r in t..θ - ψ, (1 - rhoAlpha θ f f' r) * sin (θ - ψ - r) ≥ 0 := by
    rw [intervalIntegral.integral_symm, ge_iff_le, neg_nonneg]
    have hc : ((fun r => θ - r) '' insert φ (S ∪ (fun r => θ - r) '' S)).Countable :=
      H.hT'.image _
    have := l1062_integral_nonneg hc ht.1 (g := fun r => -((1 - rhoAlpha θ f f' r) *
      sin (θ - ψ - r))) fun r hr hrT => by
        have hr' : θ - r ∉ insert φ (S ∪ (fun r => θ - r) '' S) := fun h =>
          hrT ⟨θ - r, h, by ring⟩
        have hk := H.kpos ⟨by linarith [hr.2, ht.2], by linarith [hr.1]⟩ hr'
        rw [rhoBeta_eq_rhoAlpha, sub_sub_cancel] at hk
        have : sin (θ - ψ - r) ≤ 0 := by
          rw [show θ - ψ - r = -(r - (θ - ψ)) by ring, sin_neg, neg_nonpos]
          exact sin_nonneg_of_nonneg_of_le_pi (by linarith [hr.1])
            (by linarith [hr.2, ht.2, H.ψθ, H.hπ, H.hφ, H.hφψ])
        nlinarith
    simpa only [intervalIntegral.integral_neg, neg_nonneg] using this
  linarith

/-- **Lemma 10.6.3**, separation: every point of the open wedge at `x ∈ [0, φ]` has strictly
smaller projection than `q(x)`. -/
theorem sepN_lt_of_inWedge {x : ℝ} (hx : x ∈ Icc 0 φ) {p₁ p₂ : ℝ} (hw : InWedge θ f x p₁ p₂) :
    sepN ψ p₁ p₂ < sepN ψ (Q1 θ f x) (Q2 θ f x) := by
  have h := inWedge_sep' (t' := θ - ψ) H.h0 H.hπ
    ⟨hx.1, hx.2.trans (by linarith [H.hψχ, H.hφψ, H.hφ])⟩
    ⟨by linarith [hx.2, H.hψχ], by linarith [H.hφ, H.hφψ]⟩ hw
  rw [sub_sub_cancel] at h
  simp only [sepN]; linarith

/-- **Lemma 10.6.3**, conclusion: the open wedge at `x ∈ [0, φ]` misses the entire B-tail. -/
theorem not_inWedge_EB (hP : φ + 2 * (θ - φ - ψ) ≤ π)
    (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x)
    {x : ℝ} (hx : x ∈ Icc 0 φ) {t : ℝ} (ht : t ∈ Icc (θ - ψ) θ) :
    ¬ InWedge θ f x (EB1 θ f t) (EB2 θ f t) := fun hw => by
  have h1 := H.sepN_lt_of_inWedge hx hw
  have h2 := H.sepN_Q_le hP hF hG hx
  have h3 := H.sepN_Q_le_EB ht
  linarith

end Hyp1062

/-- **Lemma 10.6.3 (One line separates the opposite tail)**, for `0 < θ < π` and either
five-phase pattern: under the hypotheses of Lemma 10.6.2, `φ + 2L ≤ π`, `F(x) ≤ F(φ)` and
`sG(x) ≥ (G(φ) − 1) sin(ψ + x)` on `[0, φ]`, the normal `n = (sin ψ, cos ψ)` satisfies
`n · q(x) ≤ n · q(φ) ≤ n · E_B(t)` for `x ∈ [0, φ]`, `t ∈ [θ − ψ, θ]`; every point of the open
wedge at `x` has `n · p < n · q(x)`; hence the open wedge at `x` misses the whole B-tail. -/
theorem lemma1063 {θ φ ψ : ℝ} {f f' : ℝ → ℝ} {S : Set ℝ} (H : Hyp1062 θ φ ψ f f' S)
    (hP : φ + 2 * (θ - φ - ψ) ≤ π) (hF : ∀ x ∈ Icc 0 φ, Fa θ f x ≤ Fa θ f φ)
    (hG : ∀ x ∈ Icc 0 φ, (Ga θ f φ - 1) * sin (ψ + x) ≤ sin θ * Ga θ f x) :
    (∀ x ∈ Icc 0 φ, ∀ t ∈ Icc (θ - ψ) θ,
      sepN ψ (Q1 θ f x) (Q2 θ f x) ≤ sepN ψ (Q1 θ f φ) (Q2 θ f φ) ∧
      sepN ψ (Q1 θ f φ) (Q2 θ f φ) ≤ sepN ψ (EB1 θ f t) (EB2 θ f t)) ∧
    (∀ x ∈ Icc 0 φ, ∀ p₁ p₂ : ℝ, InWedge θ f x p₁ p₂ →
      sepN ψ p₁ p₂ < sepN ψ (Q1 θ f x) (Q2 θ f x)) ∧
    (∀ x ∈ Icc 0 φ, ∀ t ∈ Icc (θ - ψ) θ, ¬ InWedge θ f x (EB1 θ f t) (EB2 θ f t)) :=
  ⟨fun _ hx _ ht => ⟨H.sepN_Q_le hP hF hG hx, H.sepN_Q_le_EB ht⟩,
    fun _ hx _ _ hw => H.sepN_lt_of_inWedge hx hw,
    fun _ hx _ ht => H.not_inWedge_EB hP hF hG hx ht⟩

end AngledSofa.Paper

