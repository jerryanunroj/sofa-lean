import SofaProof.Obtuse.PatternI.S1957Arms

/-!
# Lemma 19.5.6 (Coupled arm estimates), as printed

"Let `F, G` be nonnegative absolutely continuous functions on `[r, r + h]` with
`sF' + uF ≥ (1 + min(1, G))/2`, `−sG' + uG ≥ (1 + min(1, F))/2` (19.12) almost everywhere.
Put `Z(x) = ∫_0^x e^{−λv} dv/(2s)`. For any multiple `W = σZ` with `0 ≤ σ ≤ 1` and `W(h) ≤ 1`,
we have `F(r + x) ≥ W(x)`, `G(r + x) ≥ W(h − x)(1 + (W(h) + W(x))/2)` (`0 ≤ x ≤ h`).
If `w = W(h) ≤ 2/3`, the two estimates reinforce one another, giving
`G(r + x) ≥ W(h − x)/(1 − w/2) · (1 + W(x)/2)` (19.13) and its reflection. In particular,
each outgoing arm has length at least `w/(1 − w/2)`."

Here `s = sin θ > 0`, `u = |c| > 0` and `λ = u/s` as in Section 19.5; the lemma is pure real
analysis and holds for all `s, u > 0`. `Z` is `P2086.Zarm s u`, and `zarm_eq_integral` checks
that it is the printed integral. The hypotheses are `S1957.ArmHyp F G r h s u σ`.

The repository had the reinforced form (19.13) and its reflection (`S1957.arms_reinforced`).
Here we add the basic bounds for `W(h) ≤ 1` (two steps of `S1957.arms_step`, with the
multipliers `m = 0` and `m = 1`) and the lengths of the outgoing arms.

## Main statements

* `zarm_eq_integral`: `Z(x) = ∫_0^x e^{−λv} dv/(2s)`.
* `lemma_19_5_6_basic`: the basic bounds, with the reflected bound for `F` as well.
* `lemma_19_5_6`: **Lemma 19.5.6**, all of it.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.Ch19L1956

open Real Set MeasureTheory Filter Topology
open AngledSofa.Obtuse.PatternI.P2086 (Zarm)
open AngledSofa.Obtuse.PatternI.S1957

variable {F G : ℝ → ℝ} {r h s u σ : ℝ}

/-- `Z(x) = ∫_0^x e^{−λv} dv/(2s)` with `λ = u/s` is the closed form `P2086.Zarm s u x`. -/
theorem zarm_eq_integral (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    Zarm s u x = ∫ v in (0:ℝ)..x, exp (-(u / s) * v) / (2 * s) := by
  have hd : ∀ v : ℝ, HasDerivAt (fun v => -exp (-(u / s) * v) / (2 * u))
      (exp (-(u / s) * v) / (2 * s)) v := by
    intro v
    have h1 : HasDerivAt (fun v : ℝ => -(u / s) * v) (-(u / s)) v := by
      simpa using (hasDerivAt_id v).const_mul (-(u / s))
    have h2 := (h1.exp.neg).div_const (2 * u)
    refine h2.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Zarm, mul_zero, exp_zero]
  ring

/-- **Lemma 19.5.6**, the basic bounds: for `W = σZ`, `0 ≤ σ ≤ 1`, `W(h) ≤ 1`, and
`0 ≤ x ≤ h`: `F(r + x) ≥ W(x)` and `G(r + x) ≥ W(h − x)(1 + (W(h) + W(x))/2)`, and the
reflections `G(r + x) ≥ W(h − x)` and `F(r + x) ≥ W(x)(1 + (W(h) + W(h − x))/2)`. -/
theorem lemma_19_5_6_basic (H : ArmHyp F G r h s u σ) (hw1 : Wsig σ s u h ≤ 1) :
    ∀ x ∈ Icc 0 h,
      Wsig σ s u x ≤ F (r + x) ∧ Wsig σ s u (h - x) ≤ G (r + x) ∧
      Wsig σ s u (h - x) * (1 + (Wsig σ s u h + Wsig σ s u x) / 2) ≤ G (r + x) ∧
      Wsig σ s u x * (1 + (Wsig σ s u h + Wsig σ s u (h - x)) / 2) ≤ F (r + x) := by
  -- the step with `m = 0`: the arms are nonnegative
  have h0 := arms_step H le_rfl (by rw [zero_mul]; exact zero_le_one) (fun v hv => by
    have := H.nn (r + v) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    simp only [zero_mul]; exact this)
  have e1 : ∀ x : ℝ, r + x - r = x := fun x => by ring
  have h0' : ∀ x ∈ Icc 0 h, Wsig σ s u (h - x) ≤ G (r + x) ∧ Wsig σ s u x ≤ F (r + x) := by
    intro x hx
    have := h0 x hx
    simp only [lowG, lowF, e1, zero_mul, zero_div, add_zero, mul_one] at this
    exact this
  -- the step with `m = 1`
  have h1 := arms_step H zero_le_one (by rw [one_mul]; exact hw1) (fun v hv => by
    obtain ⟨a, b⟩ := h0' v hv
    simp only [one_mul]; exact ⟨b, a⟩)
  intro x hx
  have := h1 x hx
  simp only [lowG, lowF, e1, one_mul] at this
  exact ⟨(h0' x hx).2, (h0' x hx).1, this.1, this.2⟩

/-- **Lemma 19.5.6** (Coupled arm estimates), as printed. Let `F, G` be nonnegative absolutely
continuous functions on `[r, r + h]` satisfying (19.12) a.e. (`ArmHyp F G r h s u σ`, with
`s, u > 0` and the multiple `W = σZ`, `0 ≤ σ ≤ 1`), and suppose `W(h) ≤ 1`. Then for
`0 ≤ x ≤ h`:

* `F(r + x) ≥ W(x)` and `G(r + x) ≥ W(h − x)(1 + (W(h) + W(x))/2)`;
* if `w = W(h) ≤ 2/3`: `G(r + x) ≥ W(h − x)/(1 − w/2) · (1 + W(x)/2)` (19.13) and the
  reflection `F(r + x) ≥ W(x)/(1 − w/2) · (1 + W(h − x)/2)`;
* in particular, if `w ≤ 2/3`, the outgoing arms `G(r)` and `F(r + h)` are at least
  `w/(1 − w/2)`. -/
theorem lemma_19_5_6 (H : ArmHyp F G r h s u σ) (hw1 : Wsig σ s u h ≤ 1) :
    (∀ x ∈ Icc 0 h, Wsig σ s u x ≤ F (r + x) ∧
      Wsig σ s u (h - x) * (1 + (Wsig σ s u h + Wsig σ s u x) / 2) ≤ G (r + x)) ∧
    (Wsig σ s u h ≤ 2 / 3 →
      (∀ x ∈ Icc 0 h,
        Wsig σ s u (h - x) / (1 - Wsig σ s u h / 2) * (1 + Wsig σ s u x / 2) ≤ G (r + x) ∧
        Wsig σ s u x / (1 - Wsig σ s u h / 2) * (1 + Wsig σ s u (h - x) / 2) ≤ F (r + x)) ∧
      Wsig σ s u h / (1 - Wsig σ s u h / 2) ≤ G r ∧
      Wsig σ s u h / (1 - Wsig σ s u h / 2) ≤ F (r + h)) := by
  refine ⟨fun x hx => ⟨(lemma_19_5_6_basic H hw1 x hx).1,
    (lemma_19_5_6_basic H hw1 x hx).2.2.1⟩, fun hw => ?_⟩
  have hR := arms_reinforced H hw
  have h0 : (0:ℝ) ∈ Icc 0 h := ⟨le_rfl, H.hℓ⟩
  have hh : h ∈ Icc 0 h := ⟨H.hℓ, le_rfl⟩
  refine ⟨hR, ?_, ?_⟩
  · have := (hR 0 h0).1
    simpa [wsig_zero] using this
  · have := (hR h hh).2
    simpa [wsig_zero] using this

end AngledSofa.Obtuse.PatternI.Ch19L1956
