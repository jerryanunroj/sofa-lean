import SofaProof.Acute.CapNiche
import SofaProof.Paper.Ch02_C245

/-!
# Lemma 5.1.1, as printed

**Lemma 5.1.1.** `Υ` is closed in the direction `(0, 1)` and `ℝ² ∖ Υ` in the direction
`(0, −1)`. Let `t ∈ [0, ω]` and let `d` be a nonzero vector of the closed cone `W_S(t) − q_S(t)`.
Then `d · (0, 1) ≤ 0` and `d · n_ε ≤ 0` (for `ω = θ` read `n_ε = (0, 1)`), and both inequalities
are strict if `0 < t < ω`. In particular, for `0 < t < ω`, if `q_S(t) ∉ Υ°` then
`W_S(t) ∩ Υ = ∅`.

## Conventions

* The standing range of Chapter 5: `Setup θ ω`, i.e. `0 < ω ≤ θ ≤ π/2`. `Υ = fanθ θ ω`,
  `n_ε = u_{α(ω)}` (which is `(0, 1)` for `ω = θ`), `(0, 1) = u_{π/2}` (`Sofa.u_pi_div_two`).
  "Closed in the direction `d`" is `IsClosedDir` (Section 2.2, `Paper/Ch02_C245.lean`).
* The set `S` is arbitrary; only its support values enter.
* "The closed cone `W_S(t) − q_S(t)`" is the closure of `W_S(t) − q_S(t)`
  (`lem511_closure_wedge_sub`). Every vector of it has `d · u_α(t) ≤ 0` and `d · u_β(t) ≤ 0`, so it
  lies in the cone `{λ(−v_α) + µ v_β : λ, µ ≥ 0}` of Lemma 2.4.4; `lem511_cone` is stated for all
  such `d`, which covers the closure.

## Main statements

* `lem511_fan_up`, `lem511_compl_fan_down`: the two closedness statements.
* `lem511_cone`: the weak and the strict inequalities for `d` with `d · u_α(t), d · u_β(t) ≤ 0`.
* `lem511_closure_wedge_sub`: the closure of `W_S(t) − q_S(t)` lies in that cone.
* `lem511_disjoint`: the last sentence.
* `lem511_full`: all parts.

`Acute.Setup.wedgeS_dir` (`Acute/CapNiche.lean`) is the strict inequality for the open wedge.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa
open scoped RealInnerProductSpace

open AngledSofa.Paper (IsClosedDir)

variable {θ ω : ℝ}

/-- Every vector in the plane: `sin θ (d · u_φ) = sin(β(t) − φ)(d · u_α(t)) + sin(φ − α(t))(d · u_β(t))`. -/
theorem lem511_inner_decomp (θ t φ : ℝ) (d : ℝ²) :
    sin θ * ⟪d, u φ⟫ = sin (be t - φ) * ⟪d, u (al θ t)⟫ + sin (φ - al θ t) * ⟪d, u (be t)⟫ := by
  set a := al θ t with ha
  set x := φ - a with hx
  have hb : be t = a + θ := by rw [ha]; exact be_eq_al_add θ t
  have hφ : φ = a + x := by rw [hx]; ring
  rw [hb, show a + θ - φ = θ - x by rw [hφ]; ring, hφ, inner_eq, inner_eq, inner_eq]
  simp only [u_coord_zero, u_coord_one, sin_sub, cos_add, sin_add]
  ring

/-- **Lemma 5.1.1**: `Υ` is closed in the direction `(0, 1)`. -/
theorem lem511_fan_up (hs : Setup θ ω) : IsClosedDir (fanθ θ ω) (u (π / 2)) := by
  have hc : 0 ≤ cos (θ - ω) := cos_nonneg_of_mem_Icc
    ⟨by linarith [hs.ω_le, pi_pos], by linarith [hs.ω_pos, hs.θ_le]⟩
  rintro p ⟨h1, h2⟩ r hr
  refine ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_pi_div_two]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
    simp; nlinarith
  · rw [inner_add_left, real_inner_smul_left, inner_e2_u, sin_al]
    nlinarith

/-- **Lemma 5.1.1**: `ℝ² ∖ Υ` is closed in the direction `(0, −1)`. -/
theorem lem511_compl_fan_down (hs : Setup θ ω) : IsClosedDir (fanθ θ ω)ᶜ (-u (π / 2)) := by
  intro p hp r hr hmem
  apply hp
  have := lem511_fan_up hs _ hmem r hr
  rwa [smul_neg, neg_add_cancel_right] at this

/-- **Lemma 5.1.1**, the cone: let `t ∈ [0, ω]` and let `d ≠ 0` satisfy `d · u_α(t) ≤ 0` and
`d · u_β(t) ≤ 0` (the closed cone `{λ(−v_α) + µ v_β : λ, µ ≥ 0}`). Then `d · (0, 1) ≤ 0` and
`d · n_ε ≤ 0`, and both are strict if `0 < t < ω`. -/
theorem lem511_cone (hs : Setup θ ω) {t : ℝ} (ht : t ∈ Icc 0 ω) {d : ℝ²} (hd : d ≠ 0)
    (hα : ⟪d, u (al θ t)⟫ ≤ 0) (hβ : ⟪d, u (be t)⟫ ≤ 0) :
    (⟪d, u (π / 2)⟫ ≤ 0 ∧ ⟪d, u (al θ ω)⟫ ≤ 0) ∧
      (0 < t → t < ω → ⟪d, u (π / 2)⟫ < 0 ∧ ⟪d, u (al θ ω)⟫ < 0) := by
  have hpi := pi_pos
  have hθ := hs.θ_le
  have hω := hs.ω_le
  have hs0 := hs.sin_pos
  have e1 : be t - π / 2 = t := by simp only [be]; ring
  have e2 : π / 2 - al θ t = θ - t := by simp only [al]; ring
  have e3 : be t - al θ ω = t + (θ - ω) := by simp only [be, al]; ring
  have e4 : al θ ω - al θ t = ω - t := by simp only [al]; ring
  have d1 := lem511_inner_decomp θ t (π / 2) d
  have d2 := lem511_inner_decomp θ t (al θ ω) d
  rw [e1, e2] at d1
  rw [e3, e4] at d2
  have hnz : ⟪d, u (al θ t)⟫ < 0 ∨ ⟪d, u (be t)⟫ < 0 := by
    by_contra hc
    push Not at hc
    apply hd
    refine eq_of_inner_u_al_u_be (t := t) hs.sin_ne_zero ?_ ?_ <;>
      simp only [inner_zero_left] <;> linarith [hc.1, hc.2]
  have nn : ∀ x : ℝ, 0 ≤ x → x ≤ π → 0 ≤ sin x := fun x h1 h2 => sin_nonneg_of_nonneg_of_le_pi h1 h2
  have s1 := nn t ht.1 (by linarith [ht.2])
  have s2 := nn (θ - t) (by linarith [ht.2]) (by linarith [ht.1])
  have s3 := nn (t + (θ - ω)) (by linarith [ht.1]) (by linarith [ht.2])
  have s4 := nn (ω - t) (by linarith [ht.2]) (by linarith [ht.1])
  refine ⟨⟨?_, ?_⟩, fun h0 h1 => ⟨?_, ?_⟩⟩
  · by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos s1 hα,
      mul_nonpos_of_nonneg_of_nonpos s2 hβ, mul_pos hs0 hc]
  · by_contra hc; push Not at hc; nlinarith [mul_nonpos_of_nonneg_of_nonpos s3 hα,
      mul_nonpos_of_nonneg_of_nonpos s4 hβ, mul_pos hs0 hc]
  · have p1 := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have p2 := sin_pos_of_pos_of_lt_pi (x := θ - t) (by linarith) (by linarith)
    by_contra hc; push Not at hc
    rcases hnz with h | h
    · nlinarith [mul_neg_of_pos_of_neg p1 h, mul_nonpos_of_nonneg_of_nonpos s2 hβ,
        mul_nonneg hs0.le hc]
    · nlinarith [mul_neg_of_pos_of_neg p2 h, mul_nonpos_of_nonneg_of_nonpos s1 hα,
        mul_nonneg hs0.le hc]
  · have p3 := sin_pos_of_pos_of_lt_pi (x := t + (θ - ω)) (by linarith) (by linarith)
    have p4 := sin_pos_of_pos_of_lt_pi (x := ω - t) (by linarith) (by linarith)
    by_contra hc; push Not at hc
    rcases hnz with h | h
    · nlinarith [mul_neg_of_pos_of_neg p3 h, mul_nonpos_of_nonneg_of_nonpos s4 hβ,
        mul_nonneg hs0.le hc]
    · nlinarith [mul_neg_of_pos_of_neg p4 h, mul_nonpos_of_nonneg_of_nonpos s3 hα,
        mul_nonneg hs0.le hc]

/-- The closure of `W_S(t) − q_S(t)` (the closed cone of Lemma 5.1.1) lies in
`{d · u_α(t) ≤ 0, d · u_β(t) ≤ 0}`. -/
theorem lem511_closure_wedge_sub (hs : Setup θ ω) (S : Set ℝ²) (t : ℝ) {d : ℝ²}
    (hd : d ∈ closure ((fun p => p - innerC θ S t) '' wedgeS θ S t)) :
    ⟪d, u (al θ t)⟫ ≤ 0 ∧ ⟪d, u (be t)⟫ ≤ 0 := by
  have hθ := hs.sin_ne_zero
  have hc := hs.one_add_cos_pos.ne'
  have hsub : (fun p => p - innerC θ S t) '' wedgeS θ S t ⊆
      {d : ℝ² | ⟪d, u (al θ t)⟫ ≤ 0 ∧ ⟪d, u (be t)⟫ ≤ 0} := by
    rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
    simp only [hpLt, mem_ofPred_eq] at h1 h2
    simp only [mem_ofPred_eq, inner_sub_left, inner_innerC_u_al hθ hc, inner_innerC_u_be hθ hc]
    exact ⟨by linarith, by linarith⟩
  have hcl : IsClosed {d : ℝ² | ⟪d, u (al θ t)⟫ ≤ 0 ∧ ⟪d, u (be t)⟫ ≤ 0} :=
    (isClosed_le (continuous_inner_u _) continuous_const).inter
      (isClosed_le (continuous_inner_u _) continuous_const)
  exact closure_minimal hsub hcl hd

/-- **Lemma 5.1.1**, last sentence: for `0 < t < ω`, if `q_S(t) ∉ Υ°` then `W_S(t) ∩ Υ = ∅`. -/
theorem lem511_disjoint (hs : Setup θ ω) (S : Set ℝ²) {t : ℝ} (ht : t ∈ Ioo 0 ω)
    (hq : innerC θ S t ∉ interior (fanθ θ ω)) : wedgeS θ S t ∩ fanθ θ ω = ∅ := by
  rw [interior_fanθ] at hq
  simp only [mem_ofPred_eq, not_and_or, not_lt] at hq
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hp ⟨h1, h2⟩
  obtain ⟨d1, d2⟩ := hs.wedgeS_dir S ht hp
  rw [inner_sub_left] at d1 d2
  have e1 : ∀ q : ℝ², ⟪q, u (π / 2)⟫ = q 1 := fun q => by rw [inner_eq]; simp
  rw [e1, e1] at d1
  rcases hq with hq | hq <;> linarith

/-- **Lemma 5.1.1**, as printed, for `0 < ω ≤ θ ≤ π/2` and any set `S`. -/
theorem lem511_full (hs : Setup θ ω) (S : Set ℝ²) :
    IsClosedDir (fanθ θ ω) (u (π / 2)) ∧ IsClosedDir (fanθ θ ω)ᶜ (-u (π / 2)) ∧
    (∀ t ∈ Icc 0 ω, ∀ d ∈ closure ((fun p => p - innerC θ S t) '' wedgeS θ S t), d ≠ 0 →
      (⟪d, u (π / 2)⟫ ≤ 0 ∧ ⟪d, u (al θ ω)⟫ ≤ 0) ∧
      (0 < t → t < ω → ⟪d, u (π / 2)⟫ < 0 ∧ ⟪d, u (al θ ω)⟫ < 0)) ∧
    (∀ t ∈ Ioo 0 ω, innerC θ S t ∉ interior (fanθ θ ω) → wedgeS θ S t ∩ fanθ θ ω = ∅) := by
  refine ⟨lem511_fan_up hs, lem511_compl_fan_down hs, fun t ht d hd hd0 => ?_,
    fun t ht hq => lem511_disjoint hs S ht hq⟩
  obtain ⟨h1, h2⟩ := lem511_closure_wedge_sub hs S t hd
  exact lem511_cone hs ht hd0 h1 h2

end AngledSofa.Acute
