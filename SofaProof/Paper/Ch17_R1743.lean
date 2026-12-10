import SofaProof.Paper.Ch17_L1713
import SofaProof.Obtuse.PatternII.Crossings

/-!
# Remark 17.4.3: containment is essential

Remark 17.4.3 says that without the containment condition (C) the area bound of
Theorem 17.4.2 fails, and that "in fact the error without (C) is unbounded at every fixed
angle". The example: for `D > cot γ` (`γ = π − θ`) take the full-height cap

  `K_D = {(x, h) ∈ H : x ≤ D (h − 1/2)}`.

Its sloping line has normal `e₂(arctan(1/D))`, so `K_D` is a cap in the sense of
Definition 17.1.2. With `Z = (0, 1/2)`, the first wall always supports at `Z`, the second at `Z`
or at `(−D, −1/2)`, with support value `e₂(t) · Z + (cos t − D sin t)₊`, so

  `q(t) = Z − w(t) − s⁻¹ (cos t − D sin t)₊ v₁(t)`.

The path integral of (17.4) is bounded independently of `D`, while `∫ x_{K_D} = −D/2`. Hence
`Q_II(K_D) = −D/2 + O_θ(1)` and `A(K_D) ≥ 0`, so the area bound fails for large `D`, and so
`K_D` violates (C) by Theorem 17.4.2.

This file formalizes the example, for every `θ ∈ (π/2, π)` and every `D > cot γ`:

* `kdCap D`: the set `K_D`; `isCapII_kdCap`, `isFullHeight_kdCap`: it is a cap of full height;
* `dataA_kdCap`, `dataB_kdCap`, `qII_kdCap`: its data and its inner corner, as in the remark;
* `integral_xK_kdCap`: `∫ x_{K_D}(h) dh = −D/2`;
* `remark1743_QII`: `|Q_II(K_D) + D/2| ≤ C(θ)` with `C(θ)` independent of `D`
  (`Q_II(K_D) = −D/2 + O_θ(1)`);
* `remark1743_area_pos`: `0 < A(K_D) < ∞`;
* `remark1743_unbounded`: the error `A(K_D) − Q_II(K_D)` of the bound `A(K) ≤ Q_II(K)` tends to
  `+∞` as `D → ∞`, and it is at least `D/2 − C(θ)`;
* `remark1743_not_condC`: for every large `D`, `K_D` does not satisfy (C) (by Theorem 17.4.2).

The file also proves the variant **(17.12)** of Theorem 17.4.2 without (C)
(`remark1743_variant`): for every cap `K` of full height,
`A(K) ≤ Q_II(K) + ∫_{x_max > x_K} (σ − x_K)₊ dh`, with `σ` the crossing sum of Lemma 17.4.1
(`sigmaII`) and `{x_max > x_K}` the set of heights in the strip at which the corner path
passes to the right of `K` (`overSet`). The proof is that of `Obtuse.thm1742`, where (C) was
used only to place the unpaired crossing inside `K`.
-/

noncomputable section

namespace AngledSofa.Paper.R1743

open Real Set Sofa MeasureTheory Filter Topology AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

/-! ## The cap `K_D` -/

/-- The cap `K_D = {(x, h) ∈ H : x ≤ D (h − 1/2)}` of Remark 17.4.3. -/
def kdCap (D : ℝ) : Set ℝ² := {z | z ∈ Hc ∧ z 0 ≤ D * (z 1 - 1 / 2)}

/-- The scalar factor `(cos t − D sin t)₊` of Remark 17.4.3. -/
def kdP (D t : ℝ) : ℝ := max (cos t - D * sin t) 0

/-- The time `arctan(1/D)` at which the second wall has the normal of the sloping line. -/
def kdT (D : ℝ) : ℝ := arctan (1 / D)

/-- The explicit first coordinate of the inner corner. -/
def kdQ0 (θ D t : ℝ) : ℝ :=
  -(kdP D t * cos (θ + t) / sin θ) - (sin (θ + t) + sin t) / (1 + cos θ)

/-- The explicit second coordinate of the inner corner. -/
def kdQ1 (θ D t : ℝ) : ℝ :=
  1 / 2 - kdP D t * sin (θ + t) / sin θ + (cos (θ + t) + cos t) / (1 + cos θ)

/-- The constant `C(θ)` of the bound `|Q_II(K_D) + D/2| ≤ C(θ)`. -/
def kdC (θ : ℝ) : ℝ :=
  (1 / sin θ + 2 / (1 + cos θ)) * (2 / (1 + cos θ) * (π - θ) + 2 * (π - θ) / sin θ +
    2 / sin θ) + (2 / (1 + cos θ)) ^ 2 * (π - θ)

theorem kdZ_mem {D : ℝ} : (!₂[0, 1 / 2] : ℝ²) ∈ kdCap D := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp

theorem kdZm_mem {D : ℝ} : (!₂[-D, -(1 / 2)] : ℝ²) ∈ kdCap D := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> norm_num

/-- The angle hypotheses of the remark. -/
structure Hyp (θ D : ℝ) : Prop where
  h0 : π / 2 < θ
  h1 : θ < π
  hD : cot (π - θ) < D

namespace Hyp

variable {θ D : ℝ} (H : Hyp θ D)
include H

theorem sin_pos : 0 < sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [pi_pos, H.h0]) H.h1

theorem cos_neg : cos θ < 0 := cos_neg_of_pi_div_two_lt_of_lt H.h0 (by linarith [pi_pos, H.h1])

theorem one_add_cos_pos : 0 < 1 + cos θ := Obtuse.one_add_cos_pos (by linarith [pi_pos, H.h0]) H.h1

/-- `D > cot γ` means `−cos θ < D sin θ`. -/
theorem hD' : -cos θ < D * sin θ := by
  have h := H.hD
  rw [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, div_lt_iff₀ H.sin_pos] at h
  linarith

theorem D_pos : 0 < D := by
  have := H.hD'
  have := H.cos_neg
  have := H.sin_pos
  by_contra h
  push Not at h
  nlinarith

theorem kdT_pos : 0 < kdT D := by
  rw [kdT, ← arctan_zero]; exact arctan_strictMono (by have := H.D_pos; positivity)

omit H in
theorem kdT_lt_pi_div_two' (D : ℝ) : kdT D < π / 2 := arctan_lt_pi_div_two _

/-- `arctan(1/D) < γ`. -/
theorem kdT_lt_gamma : kdT D < π - θ := by
  have hγ0 : -(π / 2) < π - θ := by linarith [H.h1, pi_pos]
  have hγ1 : π - θ < π / 2 := by linarith [H.h0]
  rw [kdT, ← arctan_tan hγ0 hγ1]
  refine arctan_strictMono ?_
  rw [tan_eq_sin_div_cos, sin_pi_sub, cos_pi_sub, div_lt_div_iff₀ H.D_pos (by linarith [H.cos_neg])]
  linarith [H.hD']

theorem cos_kdT : cos (kdT D) = D * sin (kdT D) := by
  have hc : 0 < cos (kdT D) := cos_pos_of_mem_Ioo ⟨by linarith [H.kdT_pos, pi_pos],
    kdT_lt_pi_div_two' D⟩
  have h := tan_arctan (1 / D)
  rw [← kdT, tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
  have := H.D_pos
  field_simp at h
  linarith

theorem sin_kdT_pos : 0 < sin (kdT D) :=
  Real.sin_pos_of_pos_of_lt_pi H.kdT_pos (by linarith [kdT_lt_pi_div_two' D, pi_pos])

/-- `D · arctan(1/D) ≤ 1`. -/
theorem D_mul_kdT_le : D * kdT D ≤ 1 := by
  have h := lt_tan H.kdT_pos (kdT_lt_pi_div_two' D)
  rw [kdT, tan_arctan] at h
  have := H.D_pos
  rw [kdT]
  rw [lt_div_iff₀ this] at h
  linarith

/-- On `(−π/2, π/2)`, the sign of `cos t − D sin t` is the sign of `arctan(1/D) − t`. -/
theorem sub_nonneg_iff {t : ℝ} (ht0 : -(π / 2) < t) (ht1 : t < π / 2) :
    0 ≤ cos t - D * sin t ↔ t ≤ kdT D := by
  have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨ht0, ht1⟩
  have hD := H.D_pos
  have e : cos t - D * sin t = D * cos t * (1 / D - tan t) := by
    rw [tan_eq_sin_div_cos]; field_simp
  rw [e, kdT]
  constructor
  · intro h
    have h' : 0 ≤ 1 / D - tan t := by
      by_contra hn; push Not at hn
      have : D * cos t * (1 / D - tan t) < 0 := mul_neg_of_pos_of_neg (by positivity) hn
      linarith
    rw [← arctan_tan ht0 ht1]
    exact arctan_strictMono.monotone (by linarith)
  · intro h
    have h' : tan t ≤ 1 / D := by
      by_contra hn; push Not at hn
      have := arctan_strictMono hn
      rw [arctan_tan ht0 ht1] at this
      linarith
    have : 0 ≤ 1 / D - tan t := by linarith
    positivity

theorem kdP_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ kdT D) : kdP D t = cos t - D * sin t :=
  max_eq_left ((H.sub_nonneg_iff (by linarith [pi_pos]) (by linarith [kdT_lt_pi_div_two' D])).2 ht)

theorem kdP_of_ge {t : ℝ} (ht : kdT D ≤ t) (ht1 : t < π / 2) : kdP D t = 0 := by
  apply max_eq_right
  rcases eq_or_lt_of_le ht with h | h
  · subst h; rw [H.cos_kdT]; simp
  · by_contra hn; push Not at hn
    have := (H.sub_nonneg_iff (by linarith [H.kdT_pos, pi_pos]) ht1).1 hn.le
    linarith

/-! ### The data -/

theorem isGreatest_A {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    IsGreatest ((fun z => ⟪z, e1 θ t⟫) '' kdCap D) (-cos (θ + t) / 2) := by
  have hs : 0 ≤ sin (θ + t) := sin_nonneg_of_nonneg_of_le_pi (by linarith [H.h0, ht.1, pi_pos])
    (by linarith [ht.2])
  have hc : cos (θ + t) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le (by linarith [H.h0, ht.1])
    (by linarith [ht.2, pi_pos])
  have hD := H.D_pos
  refine ⟨⟨_, kdZ_mem, ?_⟩, ?_⟩
  · simp only [inner_e1]; simp; ring
  · rintro _ ⟨z, ⟨⟨hz0, hz1⟩, hz⟩, rfl⟩
    simp only [inner_e1]
    have h1 : z 0 * sin (θ + t) ≤ D * (z 1 - 1 / 2) * sin (θ + t) :=
      mul_le_mul_of_nonneg_right hz hs
    have h2 : D * (z 1 - 1 / 2) * sin (θ + t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)) hs
    have h3 : (z 1 - 1 / 2) * cos (θ + t) ≥ 0 := mul_nonneg_of_nonpos_of_nonpos (by linarith) hc
    nlinarith

theorem isGreatest_B {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    IsGreatest ((fun z => ⟪z, e2 t⟫) '' kdCap D) (-cos t / 2 + kdP D t) := by
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, H.h0, pi_pos])
  have hbound : ∀ z ∈ kdCap D, ⟪z, e2 t⟫ ≤ z 1 * (D * sin t - cos t) - D * sin t / 2 := by
    rintro z ⟨-, hz⟩
    rw [inner_e2]
    have := mul_le_mul_of_nonneg_right hz hs
    linarith
  by_cases hP : D * sin t ≤ cos t
  · have hP' : kdP D t = cos t - D * sin t := max_eq_left (by linarith)
    rw [hP']
    refine ⟨⟨_, kdZm_mem, ?_⟩, ?_⟩
    · simp only [inner_e2]; simp; ring
    · rintro _ ⟨z, hz, rfl⟩
      have h := hbound z hz
      have hz1 : -(1 / 2) ≤ z 1 := hz.1.1
      have : z 1 * (D * sin t - cos t) ≤ -(1 / 2) * (D * sin t - cos t) :=
        mul_le_mul_of_nonpos_right hz1 (by linarith)
      simp only
      linarith
  · push Not at hP
    have hP' : kdP D t = 0 := max_eq_right (by linarith)
    rw [hP']
    refine ⟨⟨_, kdZ_mem, ?_⟩, ?_⟩
    · simp only [inner_e2]; simp; ring
    · rintro _ ⟨z, hz, rfl⟩
      have h := hbound z hz
      have hz1 : z 1 ≤ 1 / 2 := hz.1.2
      have : z 1 * (D * sin t - cos t) ≤ 1 / 2 * (D * sin t - cos t) :=
        mul_le_mul_of_nonneg_right hz1 (by linarith)
      simp only
      linarith

/-- The first wall supports `K_D` at `Z = (0, 1/2)`: `a(t) = e₁(t) · Z`. -/
theorem dataA_kdCap {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataA (kdCap D) θ t = -cos (θ + t) / 2 := (H.isGreatest_A ht).csSup_eq

/-- The second wall: `b(t) = e₂(t) · Z + (cos t − D sin t)₊`. -/
theorem dataB_kdCap {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    dataB (kdCap D) t = -cos t / 2 + kdP D t := (H.isGreatest_B ht).csSup_eq

/-! ### `K_D` is a cap of full height -/

omit H in
theorem isClosed_kdCap : IsClosed (kdCap D) := by
  have h1 : IsClosed {z : ℝ² | -(1 / 2) ≤ z 1} := isClosed_le continuous_const (by fun_prop)
  have h2 : IsClosed {z : ℝ² | z 1 ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
  have h3 : IsClosed {z : ℝ² | z 0 ≤ D * (z 1 - 1 / 2)} := isClosed_le (by fun_prop) (by fun_prop)
  have : kdCap D = ({z : ℝ² | -(1 / 2) ≤ z 1} ∩ {z : ℝ² | z 1 ≤ 1 / 2}) ∩
      {z : ℝ² | z 0 ≤ D * (z 1 - 1 / 2)} := by
    ext z; simp [kdCap, Hc]
  rw [this]
  exact (h1.inter h2).inter h3

omit H in
theorem convex_kdCap : Convex ℝ (kdCap D) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨⟨hx0, hx1⟩, hx⟩ := hx
  obtain ⟨⟨hy0, hy1⟩, hy⟩ := hy
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · nlinarith
  · nlinarith
  · have e : D * (a * x 1 + b * y 1 - 1 / 2) = a * (D * (x 1 - 1 / 2)) + b * (D * (y 1 - 1 / 2)) := by
      linear_combination (D / 2) * hab
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- **Remark 17.4.3**: `K_D` is a cap in the sense of Definition 17.1.2. -/
theorem isCapII_kdCap : IsCapII θ (kdCap D) where
  isClosed := isClosed_kdCap
  convex := convex_kdCap
  nonempty := ⟨_, kdZ_mem⟩
  subset := fun _ hz => hz.1
  bddAbove := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, ⟨⟨-, hz1⟩, hz⟩, rfl⟩
    have := H.D_pos
    simp only
    nlinarith
  eq_capII := by
    ext z
    constructor
    · intro hz
      refine ⟨hz.1, mem_iInter₂.2 fun t ht => ⟨?_, ?_⟩⟩
      · rw [H.dataA_kdCap ht]; exact (H.isGreatest_A ht).2 ⟨z, hz, rfl⟩
      · rw [H.dataB_kdCap ht]; exact (H.isGreatest_B ht).2 ⟨z, hz, rfl⟩
    · rintro ⟨hH, hz⟩
      refine ⟨hH, ?_⟩
      have ht : kdT D ∈ Icc 0 (π - θ) := ⟨H.kdT_pos.le, H.kdT_lt_gamma.le⟩
      have h := (mem_iInter₂.1 hz (kdT D) ht).2
      rw [H.dataB_kdCap ht, H.kdP_of_ge le_rfl (kdT_lt_pi_div_two' D), inner_e2, H.cos_kdT] at h
      have hs := H.sin_kdT_pos
      have : z 0 * sin (kdT D) ≤ D * (z 1 - 1 / 2) * sin (kdT D) := by linarith
      exact le_of_mul_le_mul_right this hs

omit H in
/-- `K_D` has full height: it contains `Z = (0, 1/2)` and `(−D, −1/2)`. -/
theorem isFullHeight_kdCap : IsFullHeight (kdCap D) :=
  ⟨⟨_, kdZ_mem, by simp⟩, ⟨_, kdZm_mem, by simp⟩⟩

/-! ### The inner corner -/

/-- **Remark 17.4.3**: `q(t) = Z − w(t) − s⁻¹ (cos t − D sin t)₊ v₁(t)`, in coordinates. -/
theorem qII_kdCap {t : ℝ} (ht : t ∈ Icc 0 (π - θ)) :
    qII (kdCap D) θ t = !₂[kdQ0 θ D t, kdQ1 θ D t] := by
  have hs := H.sin_pos.ne'
  have hc := H.one_add_cos_pos.ne'
  have e1 : sin θ = sin (θ + t) * cos t - cos (θ + t) * sin t := by
    rw [← sin_sub]; ring_nf
  have e2 : cos θ = cos (θ + t) * cos t + sin (θ + t) * sin t := by
    rw [← cos_sub]; ring_nf
  have p1 := sin_sq_add_cos_sq (θ + t)
  have p2 := sin_sq_add_cos_sq t
  refine eq_of_inner_e1_e2 hs (t := t) ?_ ?_
  · rw [inner_qII_e1 hs hc, H.dataA_kdCap ht, inner_e1]
    simp only [kdQ0, kdQ1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination (2 * sin θ) * p1 + (-(2 * sin θ)) * e2
  · rw [inner_qII_e2 hs hc, H.dataB_kdCap ht, inner_e2]
    simp only [kdQ0, kdQ1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    linear_combination (2 * kdP D t * (1 + cos θ)) * e1 + (2 * sin θ) * p2 +
      (-(2 * sin θ)) * e2

/-! ### The right boundary -/

omit H in
/-- `x_{K_D}(h) = D (h − 1/2)` on `[−1/2, 1/2]`. -/
theorem xK_kdCap {h : ℝ} (hh : h ∈ Icc (-(1 / 2)) (1 / 2)) : xK (kdCap D) h = D * (h - 1 / 2) := by
  have : {x : ℝ | !₂[x, h] ∈ kdCap D} = Iic (D * (h - 1 / 2)) := by
    ext x; simp only [kdCap, Hc, mem_ofPred_eq, mem_Iic]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨fun h => h.2, fun h => ⟨hh, h⟩⟩
  rw [xK, this, csSup_Iic]

omit H in
/-- `∫ x_{K_D}(h) dh = −D/2`. -/
theorem integral_xK_kdCap : ∫ h in (-(1 / 2) : ℝ)..(1 / 2), xK (kdCap D) h = -D / 2 := by
  rw [intervalIntegral.integral_congr (g := fun h => D * (h - 1 / 2)) fun h hh => by
    rw [uIcc_of_le (by norm_num)] at hh; exact xK_kdCap hh]
  simp [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub]
  ring

/-! ### The path integral -/

/-- `q₂` on `[0, arctan(1/D)]`. -/
def F1 (θ D t : ℝ) : ℝ :=
  1 / 2 - (cos t - D * sin t) * sin (θ + t) / sin θ + (cos (θ + t) + cos t) / (1 + cos θ)

/-- Its derivative. -/
def G1 (θ D t : ℝ) : ℝ :=
  -(((-sin t - D * cos t) * sin (θ + t) + (cos t - D * sin t) * cos (θ + t)) / sin θ) +
    (-sin (θ + t) - sin t) / (1 + cos θ)

/-- `q₁` on `[0, arctan(1/D)]`. -/
def Q01 (θ D t : ℝ) : ℝ :=
  -((cos t - D * sin t) * cos (θ + t) / sin θ) - (sin (θ + t) + sin t) / (1 + cos θ)

/-- `q₂` on `[arctan(1/D), γ]`. -/
def F2 (θ t : ℝ) : ℝ := 1 / 2 + (cos (θ + t) + cos t) / (1 + cos θ)

/-- Its derivative. -/
def G2 (θ t : ℝ) : ℝ := (-sin (θ + t) - sin t) / (1 + cos θ)

/-- `q₁` on `[arctan(1/D), γ]`. -/
def Q02 (θ t : ℝ) : ℝ := -((sin (θ + t) + sin t) / (1 + cos θ))

omit H in
theorem hasDerivAt_sin_add (t : ℝ) : HasDerivAt (fun t => sin (θ + t)) (cos (θ + t)) t := by
  simpa using ((hasDerivAt_id t).const_add θ).sin

omit H in
theorem hasDerivAt_cos_add (t : ℝ) : HasDerivAt (fun t => cos (θ + t)) (-sin (θ + t)) t := by
  simpa using ((hasDerivAt_id t).const_add θ).cos

omit H in
theorem hasDerivAt_F1 (t : ℝ) : HasDerivAt (F1 θ D) (G1 θ D t) t := by
  have h1 : HasDerivAt (fun t => cos t - D * sin t) (-sin t - D * cos t) t :=
    (hasDerivAt_cos t).sub ((hasDerivAt_sin t).const_mul D)
  have h2 := ((h1.mul (hasDerivAt_sin_add (θ := θ) t)).div_const (sin θ)).const_sub (1 / 2)
  have h3 := ((hasDerivAt_cos_add (θ := θ) t).add (hasDerivAt_cos t)).div_const (1 + cos θ)
  refine (h2.add h3).congr_deriv ?_
  simp only [G1]; ring

omit H in
theorem hasDerivAt_F2 (t : ℝ) : HasDerivAt (F2 θ) (G2 θ t) t := by
  have h3 := ((hasDerivAt_cos_add (θ := θ) t).add (hasDerivAt_cos t)).div_const (1 + cos θ)
  refine (h3.const_add (1 / 2)).congr_deriv ?_
  simp only [G2]; ring

theorem qII_one_eq_F1 {t : ℝ} (ht : t ∈ Icc 0 (kdT D)) : qII (kdCap D) θ t 1 = F1 θ D t := by
  rw [H.qII_kdCap ⟨ht.1, ht.2.trans H.kdT_lt_gamma.le⟩, kdQ1, H.kdP_of_le ht.1 ht.2, F1]
  simp

theorem qII_zero_eq_Q01 {t : ℝ} (ht : t ∈ Icc 0 (kdT D)) : qII (kdCap D) θ t 0 = Q01 θ D t := by
  rw [H.qII_kdCap ⟨ht.1, ht.2.trans H.kdT_lt_gamma.le⟩, kdQ0, H.kdP_of_le ht.1 ht.2, Q01]
  simp

theorem kdP_eq_zero' {t : ℝ} (ht : t ∈ Icc (kdT D) (π - θ)) : kdP D t = 0 :=
  H.kdP_of_ge ht.1 (by linarith [ht.2, H.h0])

theorem qII_one_eq_F2 {t : ℝ} (ht : t ∈ Icc (kdT D) (π - θ)) : qII (kdCap D) θ t 1 = F2 θ t := by
  rw [H.qII_kdCap ⟨H.kdT_pos.le.trans ht.1, ht.2⟩, kdQ1, H.kdP_eq_zero' ht, F2]
  simp

theorem qII_zero_eq_Q02 {t : ℝ} (ht : t ∈ Icc (kdT D) (π - θ)) : qII (kdCap D) θ t 0 = Q02 θ t := by
  rw [H.qII_kdCap ⟨H.kdT_pos.le.trans ht.1, ht.2⟩, kdQ0, H.kdP_eq_zero' ht, Q02]
  simp

theorem deriv_eq_G1 {t : ℝ} (ht : t ∈ Ioo 0 (kdT D)) :
    deriv (fun t => qII (kdCap D) θ t 1) t = G1 θ D t := by
  have hev : (fun t => qII (kdCap D) θ t 1) =ᶠ[𝓝 t] F1 θ D :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun x hx =>
      H.qII_one_eq_F1 (Ioo_subset_Icc_self hx)
  rw [hev.deriv_eq, (hasDerivAt_F1 t).deriv]

theorem deriv_eq_G2 {t : ℝ} (ht : t ∈ Ioo (kdT D) (π - θ)) :
    deriv (fun t => qII (kdCap D) θ t 1) t = G2 θ t := by
  have hev : (fun t => qII (kdCap D) θ t 1) =ᶠ[𝓝 t] F2 θ :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun x hx =>
      H.qII_one_eq_F2 (Ioo_subset_Icc_self hx)
  rw [hev.deriv_eq, (hasDerivAt_F2 t).deriv]

/-! ### Bounds independent of `D` -/

omit H in
theorem abs_mul_le_mul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

omit H in
theorem abs_div_le_div {a A v : ℝ} (hv : 0 < v) (ha : |a| ≤ A) : |a / v| ≤ A / v := by
  rw [abs_div, abs_of_pos hv]; exact div_le_div_of_nonneg_right ha hv.le

omit H in
theorem abs_sin_add_sin (x y : ℝ) : |sin x + sin y| ≤ 2 := by
  have := (abs_add_le (sin x) (sin y)).trans (add_le_add (abs_sin_le_one x) (abs_sin_le_one y))
  linarith

theorem abs_G2_le (t : ℝ) : |G2 θ t| ≤ 2 / (1 + cos θ) := by
  rw [G2, show -sin (θ + t) - sin t = -(sin (θ + t) + sin t) by ring, neg_div, abs_neg]
  exact abs_div_le_div H.one_add_cos_pos (abs_sin_add_sin _ _)

theorem abs_Q02_le (t : ℝ) : |Q02 θ t| ≤ 2 / (1 + cos θ) := by
  rw [Q02, abs_neg]
  exact abs_div_le_div H.one_add_cos_pos (abs_sin_add_sin _ _)

theorem abs_Q01_le {t : ℝ} (ht : t ∈ Icc 0 (kdT D)) :
    |Q01 θ D t| ≤ 1 / sin θ + 2 / (1 + cos θ) := by
  have hP0 : 0 ≤ cos t - D * sin t :=
    (H.sub_nonneg_iff (by linarith [ht.1, pi_pos]) (by linarith [ht.2, kdT_lt_pi_div_two' D])).2
      ht.2
  have hst : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1
    (by linarith [ht.2, kdT_lt_pi_div_two' D, pi_pos])
  have hP1 : cos t - D * sin t ≤ 1 := by
    have := cos_le_one t
    have := mul_nonneg H.D_pos.le hst
    linarith
  have h1 : |(cos t - D * sin t) * cos (θ + t)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_one₀ hP1 (abs_nonneg _) (abs_cos_le_one _)
  rw [Q01]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]; exact abs_div_le_div H.sin_pos h1
  · exact abs_div_le_div H.one_add_cos_pos (abs_sin_add_sin _ _)

theorem abs_G1_le (t : ℝ) :
    |G1 θ D t| ≤ (2 + 2 * D) / sin θ + 2 / (1 + cos θ) := by
  have hD := H.D_pos
  have hs := abs_sin_le_one t
  have hc := abs_cos_le_one t
  have h1 : |(-sin t - D * cos t) * sin (θ + t) + (cos t - D * sin t) * cos (θ + t)| ≤
      2 + 2 * D := by
    have e1 : |-sin t - D * cos t| ≤ 1 + D := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_pos hD]
      nlinarith
    have e2 : |cos t - D * sin t| ≤ 1 + D := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hD]
      nlinarith
    have := (abs_add_le _ _).trans (add_le_add (abs_mul_le_mul e1 (abs_sin_le_one (θ + t)))
      (abs_mul_le_mul e2 (abs_cos_le_one (θ + t))))
    linarith
  rw [G1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_neg]; exact abs_div_le_div H.sin_pos h1
  · rw [show -sin (θ + t) - sin t = -(sin (θ + t) + sin t) by ring, neg_div, abs_neg]
    exact abs_div_le_div H.one_add_cos_pos (abs_sin_add_sin _ _)

/-- **Remark 17.4.3**: the path integral of (17.4) is bounded independently of `D`. -/
theorem abs_pathIntegral_le :
    |∫ t in (0 : ℝ)..(π - θ), qII (kdCap D) θ t 0 * deriv (fun t => qII (kdCap D) θ t 1) t| ≤
      kdC θ := by
  set T := kdT D
  set γ := π - θ
  set f : ℝ → ℝ := fun t => qII (kdCap D) θ t 0 * deriv (fun t => qII (kdCap D) θ t 1) t
  have hT0 : 0 < T := H.kdT_pos
  have hTγ : T < γ := H.kdT_lt_gamma
  have hneT : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ T := by
    rw [ae_iff]; simp
  have hneγ : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ γ := by
    rw [ae_iff]; simp
  -- on `(0, T)` the integrand is `Q01 · G1`, on `(T, γ)` it is `Q02 · G2`
  have hae1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc 0 T → f x = Q01 θ D x * G1 θ D x := by
    filter_upwards [hneT] with x hx hxI
    rw [uIoc_of_le hT0.le] at hxI
    have hx' : x ∈ Ioo 0 T := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx⟩
    simp only [f]
    rw [H.qII_zero_eq_Q01 (Ioo_subset_Icc_self hx'), H.deriv_eq_G1 hx']
  have hae2 : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ uIoc T γ → f x = Q02 θ x * G2 θ x := by
    filter_upwards [hneγ] with x hx hxI
    rw [uIoc_of_le hTγ.le] at hxI
    have hx' : x ∈ Ioo T γ := ⟨hxI.1, lt_of_le_of_ne hxI.2 hx⟩
    simp only [f]
    rw [H.qII_zero_eq_Q02 (Ioo_subset_Icc_self hx'), H.deriv_eq_G2 hx']
  have hc1 : Continuous fun x => Q01 θ D x * G1 θ D x := by
    unfold Q01 G1; fun_prop
  have hc2 : Continuous fun x => Q02 θ x * G2 θ x := by
    unfold Q02 G2; fun_prop
  have hi1 : IntervalIntegrable f volume 0 T :=
    (hc1.intervalIntegrable 0 T).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hae1.mono fun x hx hxI => (hx hxI).symm))
  have hi2 : IntervalIntegrable f volume T γ :=
    (hc2.intervalIntegrable T γ).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 (hae2.mono fun x hx hxI => (hx hxI).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2]
  set M := 1 / sin θ + 2 / (1 + cos θ)
  set W := 2 / (1 + cos θ)
  have hM : 0 ≤ M := by have := H.sin_pos; have := H.one_add_cos_pos; positivity
  have hW : 0 ≤ W := by have := H.one_add_cos_pos; positivity
  have b1 : ‖∫ x in (0 : ℝ)..T, Q01 θ D x * G1 θ D x‖ ≤ M * ((2 + 2 * D) / sin θ + W) * |T - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
      rw [uIoc_of_le hT0.le] at hx
      rw [Real.norm_eq_abs]
      exact abs_mul_le_mul (H.abs_Q01_le ⟨hx.1.le, hx.2⟩) (H.abs_G1_le x)
  have b2 : ‖∫ x in T..γ, Q02 θ x * G2 θ x‖ ≤ W * W * |γ - T| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ => by
      rw [Real.norm_eq_abs]
      exact abs_mul_le_mul (H.abs_Q02_le x) (H.abs_G2_le x)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT0] at b1
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 hTγ)] at b2
  have hDT := H.D_mul_kdT_le
  have hs := H.sin_pos
  -- `M ((2 + 2D)/s + W) T ≤ M (W γ + 2γ/s + 2/s)`
  have k1 : M * ((2 + 2 * D) / sin θ + W) * T ≤ M * (W * γ + 2 * γ / sin θ + 2 / sin θ) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hM
    have e : ((2 + 2 * D) / sin θ + W) * T = W * T + 2 * T / sin θ + 2 * (D * T) / sin θ := by
      field_simp; ring
    rw [e]
    have : W * T ≤ W * γ := mul_le_mul_of_nonneg_left hTγ.le hW
    have : 2 * T / sin θ ≤ 2 * γ / sin θ := div_le_div_of_nonneg_right (by linarith) hs.le
    have : 2 * (D * T) / sin θ ≤ 2 / sin θ := div_le_div_of_nonneg_right (by linarith) hs.le
    linarith
  have k2 : W * W * (γ - T) ≤ W ^ 2 * γ := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hW hW)
  have := abs_add_le (∫ x in (0 : ℝ)..T, Q01 θ D x * G1 θ D x) (∫ x in T..γ, Q02 θ x * G2 θ x)
  simp only [kdC]
  linarith

/-- **Remark 17.4.3**: `Q_II(K_D) = −D/2 + O_θ(1)`, i.e. `|Q_II(K_D) + D/2| ≤ C(θ)`. -/
theorem QII_kdCap_bound : |QII (kdCap D) θ + D / 2| ≤ kdC θ := by
  rw [QII, integral_xK_kdCap, show -D / 2 + (∫ t in (0 : ℝ)..(π - θ),
    qII (kdCap D) θ t 0 * deriv (fun t => qII (kdCap D) θ t 1) t) + D / 2 =
    ∫ t in (0 : ℝ)..(π - θ), qII (kdCap D) θ t 0 * deriv (fun t => qII (kdCap D) θ t 1) t by ring]
  exact H.abs_pathIntegral_le

/-! ### The area -/

/-- `A(K_D) > 0`: a nonempty open set near `Z = (0, 1/2)` lies in `K_D ∖ N(K_D)`. -/
theorem areaII_kdCap_pos : 0 < areaII (kdCap D) θ := by
  have hs := H.sin_pos
  have hc := H.one_add_cos_pos
  have hD := H.D_pos
  set U : Set ℝ² := {z | z 0 < D * (z 1 - 1 / 2)} ∩ {z | -(1 / 4) < z 0} ∩ {z | 1 / 4 < z 1} ∩
    {z | z 1 < 1 / 2}
  have hU : IsOpen U :=
    (((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))).inter
      (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hne : U.Nonempty := by
    set δ := 1 / (4 * (D + 2))
    have hδ : 0 < δ := by positivity
    have hδ1 : δ * (D + 2) = 1 / 4 := by simp only [δ]; field_simp
    refine ⟨!₂[-((D + 1) * δ), 1 / 2 - δ], ?_⟩
    simp only [U, mem_inter_iff, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> nlinarith
  have hsub : U ⊆ kdCap D \ nicheII (kdCap D) θ := by
    rintro z ⟨⟨⟨hz, hz0⟩, hz1⟩, hz2⟩
    simp only [mem_ofPred_eq] at hz hz0 hz1 hz2
    refine ⟨⟨⟨by linarith, hz2.le⟩, hz.le⟩, ?_⟩
    rintro ⟨-, hN⟩
    obtain ⟨t, ht, hW⟩ := mem_iUnion₂.1 hN
    have h := hW.1
    rw [inner_sub_qII_e1 hs.ne' hc.ne', H.dataA_kdCap (Ioo_subset_Icc_self ht), inner_e1] at h
    have hz0' : |z 0| ≤ 1 / 4 := abs_le.2 ⟨hz0.le, by nlinarith⟩
    have hz1' : |z 1 - 1 / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    have a1 := abs_mul_le_mul hz0' (abs_sin_le_one (θ + t))
    have a2 := abs_mul_le_mul hz1' (abs_cos_le_one (θ + t))
    have := neg_abs_le (z 0 * sin (θ + t))
    have := le_abs_self ((z 1 - 1 / 2) * cos (θ + t))
    nlinarith
  exact (hU.measure_pos volume hne).trans_le (measure_mono hsub)

theorem areaII_kdCap_lt_top : areaII (kdCap D) θ < ∞ :=
  L1713.lem1713c_areaII_lt_top (by linarith [H.h0, pi_pos]) H.h1 H.isCapII_kdCap

end Hyp

/-! ## Remark 17.4.3: the statements -/

/-- **Remark 17.4.3**, the example: for `π/2 < θ < π` and `D > cot γ`, `K_D` is a cap of full
height in the sense of Definition 17.1.2, with `0 < A(K_D) < ∞` and
`Q_II(K_D) = −D/2 + O_θ(1)`: `|Q_II(K_D) + D/2| ≤ C(θ)`, where `C(θ) = kdC θ` does not
depend on `D`. -/
theorem remark1743 {θ D : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hD : cot (π - θ) < D) :
    IsCapII θ (kdCap D) ∧ IsFullHeight (kdCap D) ∧
      0 < areaII (kdCap D) θ ∧ areaII (kdCap D) θ < ∞ ∧
      |QII (kdCap D) θ + D / 2| ≤ kdC θ := by
  have H : Hyp θ D := ⟨h0, h1, hD⟩
  exact ⟨H.isCapII_kdCap, Hyp.isFullHeight_kdCap, H.areaII_kdCap_pos, H.areaII_kdCap_lt_top,
    H.QII_kdCap_bound⟩

/-- **Remark 17.4.3**, quantitative: the error of the bound `A(K) ≤ Q_II(K)` at `K_D` is at
least `D/2 − C(θ)`. -/
theorem remark1743_error_ge {θ D : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) (hD : cot (π - θ) < D) :
    D / 2 - kdC θ ≤ (areaII (kdCap D) θ).toReal - QII (kdCap D) θ := by
  have H : Hyp θ D := ⟨h0, h1, hD⟩
  have := (abs_le.1 H.QII_kdCap_bound).2
  have := (areaII (kdCap D) θ).toReal_nonneg
  linarith

/-- **Remark 17.4.3**: "the error without (C) is unbounded at every fixed angle": for fixed
`θ ∈ (π/2, π)`, `A(K_D) − Q_II(K_D) → +∞` as `D → ∞` (here `A(K_D)` is finite). -/
theorem remark1743_unbounded {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    Tendsto (fun D => (areaII (kdCap D) θ).toReal - QII (kdCap D) θ) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-kdC θ) (tendsto_id.atTop_div_const two_pos))
  filter_upwards [eventually_gt_atTop (cot (π - θ))] with D hD
  have := remark1743_error_ge h0 h1 hD
  simp only [id]
  linarith

/-- **Remark 17.4.3**: for every large `D` the area bound of Theorem 17.4.2 fails at `K_D`
(`A(K_D) > 0 ≥ Q_II(K_D)`), so `K_D` does not satisfy (C), by Theorem 17.4.2. -/
theorem remark1743_not_condC {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) :
    ∃ D₀, ∀ D, D₀ < D →
      ENNReal.ofReal (QII (kdCap D) θ) < areaII (kdCap D) θ ∧ ¬ CondC (kdCap D) θ := by
  refine ⟨max (cot (π - θ)) (2 * kdC θ), fun D hD => ?_⟩
  have hD1 : cot (π - θ) < D := (le_max_left _ _).trans_lt hD
  have hD2 : 2 * kdC θ < D := (le_max_right _ _).trans_lt hD
  obtain ⟨hK, hFH, hpos, -, hQ⟩ := remark1743 h0 h1 hD1
  have hQneg : QII (kdCap D) θ ≤ 0 := by
    have := (abs_le.1 hQ).2
    linarith
  have hlt : ENNReal.ofReal (QII (kdCap D) θ) < areaII (kdCap D) θ := by
    rwa [ENNReal.ofReal_of_nonpos hQneg]
  exact ⟨hlt, fun hC => (thm1742 θ h0 h1 _ hK hFH hC).not_gt hlt⟩

/-! ## The variant (17.12) of Theorem 17.4.2 without (C) -/

/-- The crossing sum `σ(h)` of the proof of Lemma 17.4.1 for the corner path of `K`: the sum
of the abscissae of the down-crossings of height `h` minus that of the up-crossings,
`σ(h) = −∑_{q₂(t) = h} q₁(t) sgn q₂′(t)`. (It is meaningful at regular heights, which form a
set of full measure; at other heights its value plays no role in the integrals below.) -/
def sigmaII (K : Set ℝ²) (θ h : ℝ) : ℝ :=
  -∑ᶠ t ∈ crossings (fun t => qII K θ t 1) 0 (π - θ) h,
    qII K θ t 0 * (SignType.sign (deriv (fun t => qII K θ t 1) t) : ℝ)

/-- The set `{x_max > x_K}` of heights `h` in the strip at which the corner path visits a point
`q(t) = (x, h)` to the right of `K`, `x > x_K(h)`. -/
def overSet (K : Set ℝ²) (θ : ℝ) : Set ℝ :=
  {h | h ∈ Ioo (-(1 / 2)) (1 / 2) ∧ ∃ t ∈ Icc 0 (π - θ), qII K θ t 1 = h ∧ xK K h < qII K θ t 0}

/-- **Remark 17.4.3, (17.12)**: the variant of Theorem 17.4.2 without (C). For `π/2 < θ < π`
and every cap `K` of full height,

  `A(K) ≤ Q_II(K) + ∫_{x_max > x_K} (σ − x_K)₊ dh`.

The proof is that of `thm1742`, where (C) was used only to place the unpaired crossing inside
`K`; without it, the section at a height `h` has length at most `(x_K(h) − σ(h))₊`, and
`σ(h) ≤ x_K(h)` unless `h ∈ {x_max > x_K}`. -/
theorem remark1743_variant {θ : ℝ} (h0 : π / 2 < θ) (h1 : θ < π) {K : Set ℝ²}
    (hK : IsCapII θ K) (hFH : IsFullHeight K) :
    areaII K θ ≤
      ENNReal.ofReal (QII K θ + ∫ h in overSet K θ, max (sigmaII K θ h - xK K h) 0) := by
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hγ : 0 ≤ π - θ := by linarith
  set p : ℝ → ℝ := fun t => qII K θ t 1 with hp
  set x : ℝ → ℝ := fun t => qII K θ t 0 with hx
  obtain ⟨L1, hL1⟩ := Crossings.lip_q1 h0 h1 hK hFH
  obtain ⟨L0, hL0⟩ := Crossings.lip_q0 h0 h1 hK hFH
  set Z := {t | t ∈ Ioo 0 (π - θ) ∧ ¬DifferentiableAt ℝ x t}
  have hZ : volume Z = 0 := by
    have := hL0.ae_differentiableWithinAt_of_mem_real
    rw [ae_iff] at this
    refine measure_mono_null (fun t ht => ?_) this
    intro hw
    exact ht.2 ((hw (Ioo_subset_Icc_self ht.1)).differentiableAt (Icc_mem_nhds ht.1.1 ht.1.2))
  have hxint : IntegrableOn x (Icc 0 (π - θ)) := hL0.continuousOn.integrableOn_Icc
  obtain ⟨hreg, hint, heq⟩ := Banach.indicatrix hL1 hγ hxint hZ
  set σ : ℝ → ℝ := fun h => sigmaII K θ h with hσ
  have hp0 : p 0 = 1 / 2 := Crossings.q1_zero h0 h1 hK hFH
  have hpγ : p (π - θ) = -(1 / 2) := Crossings.q1_gamma h0 h1 hK hFH
  have hpc : ContinuousOn p (Icc 0 (π - θ)) := hL1.continuousOn
  set S := K \ nicheII K θ
  set f : ℝ → ℝ := fun h => xK K h - σ h with hf
  -- the section bound inside the strip, without (C)
  have hin : ∀ᵐ h, h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      volume {z : ℝ | !₂[z, h] ∈ S} ≤ ENNReal.ofReal (f h) ∧
        (h ∉ overSet K θ → σ h ≤ xK K h) := by
    filter_upwards [hreg] with h hh
    obtain ⟨⟨hfin, hreg'⟩, hZ'⟩ := hh
    intro hstrip
    have hR : Pairing.Regular p 0 (π - θ) h := ⟨hpc, hreg'⟩
    have hii : ∀ u ∈ crossings p 0 (π - θ) h, 0 < deriv p u →
        (∀ c ∈ crossings p 0 (π - θ) h, c < u → x c ≤ x u) ∨
          (∀ c ∈ crossings p 0 (π - θ) h, u < c → x c ≤ x u) := by
      intro u hu hpos
      obtain ⟨huI, hud, -⟩ := hreg' u hu
      have hdx : DifferentiableAt ℝ x u := by
        by_contra hnd; exact hZ' u hu ⟨huI, hnd⟩
      rcases Crossings.up_crossing h0 h1 hK hFH huI hdx.hasDerivAt hud hpos with
        ⟨A, hA, hAe, hα⟩ | ⟨C, hCK, hCe, hβ⟩
      · exact Or.inl fun c hc hcu => Crossings.lem1734d_A h0 h1 hK hFH hc.1 hu.1 hcu
          (hc.2.trans hu.2.symm) hA hAe hα
      · exact Or.inr fun c hc huc => Crossings.lem1734d_C h0 h1 hK hFH hu.1 hc.1 huc
          (hu.2.trans hc.2.symm) hCK hCe hβ
    obtain ⟨c, hc, hσc⟩ := Pairing.pairing_strip hR hfin hγ (by rw [hp0]; exact hstrip.2)
      (by rw [hpγ]; exact hstrip.1) x hii
    have hσc' : σ h ≤ x c := hσc
    have hcI := (hreg' c hc).1
    have hpc' : p c = h := hc.2
    have hsub : {z : ℝ | !₂[z, h] ∈ S} ⊆ Icc (x c) (xK K h) := by
      intro z hz
      obtain ⟨hzK, hzN⟩ := hz
      refine ⟨?_, by simpa using Crossings.le_xK hK hzK⟩
      by_contra hlt
      rw [not_le] at hlt
      exact hzN (Crossings.mem_nicheII_of_lt h0 h1 hcI (hK.subset hzK) (by simpa using hpc'.symm)
        (by simpa using hlt))
    refine ⟨(measure_mono hsub).trans ?_, fun hE => ?_⟩
    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (by simp only [hf]; linarith)
    · have : x c ≤ xK K h := by
        by_contra hlt
        exact hE ⟨hstrip, c, hc.1, hpc', not_le.1 hlt⟩
      linarith
  have hout : ∀ᵐ h, h ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → σ h ≤ 0 := by
    filter_upwards [hreg] with h hh
    obtain ⟨⟨hfin, hreg'⟩, -⟩ := hh
    intro hnot
    have hR : Pairing.Regular p 0 (π - θ) h := ⟨hpc, hreg'⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · exact Pairing.pairing_below hR hfin (by rw [hp0]; linarith) (by rw [hpγ]; exact hlo) x
        fun c hc c' hc' hcc' => Crossings.lem1734c_bot h0 h1 hK hFH hc.1 hc'.1 hcc'
          (hc.2.trans hc'.2.symm) (by rw [show qII K θ c 1 = h from hc.2]; linarith)
    · exact Pairing.pairing_above hR hfin (by rw [hp0]; exact hhi) (by rw [hpγ]; linarith) x
        fun c hc c' hc' hcc' => Crossings.lem1734c_top h0 h1 hK hFH hc.1 hc'.1 hcc'
          (hc.2.trans hc'.2.symm) (by rw [show qII K θ c' 1 = h from hc'.2]; linarith)
  have hedge : ∀ᵐ h : ℝ, h ≠ 1 / 2 ∧ h ≠ -(1 / 2) := by
    filter_upwards [Measure.ae_ne volume (1 / 2 : ℝ), Measure.ae_ne volume (-(1 / 2) : ℝ)]
      with h h1' h2' using ⟨h1', h2'⟩
  have hsec : ∀ᵐ h, volume {z : ℝ | !₂[z, h] ∈ S} ≤
      (Ioo (-(1 / 2) : ℝ) (1 / 2)).indicator (fun h => ENNReal.ofReal (max (f h) 0)) h := by
    filter_upwards [hin, hedge] with h hh he
    by_cases hstrip : h ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
    · rw [indicator_of_mem hstrip]
      exact (hh hstrip).1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · rw [indicator_of_notMem hstrip]
      have : {z : ℝ | !₂[z, h] ∈ S} = ∅ := by
        refine eq_empty_of_forall_notMem fun z hz => hstrip ?_
        have := hK.subset hz.1
        simp only [Hc, mem_ofPred_eq] at this
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
        exact ⟨lt_of_le_of_ne this.1 (Ne.symm he.2), lt_of_le_of_ne this.2 he.1⟩
      rw [this, measure_empty]
  have hσint : Integrable σ := hint.neg
  have hxKint := Crossings.integrableOn_xK hK hθ0 hFH
  have hfint : IntegrableOn f (Ioo (-(1 / 2) : ℝ) (1 / 2)) := hxKint.sub hσint.integrableOn
  have hgint : IntegrableOn (fun h => max (f h) 0) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    Integrable.pos_part hfint
  have hnint : IntegrableOn (fun h => max (σ h - xK K h) 0) (Ioo (-(1 / 2) : ℝ) (1 / 2)) :=
    Integrable.pos_part (hσint.integrableOn.sub hxKint)
  have hA : areaII K θ ≤
      ENNReal.ofReal (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), max (f h) 0) := by
    rw [areaII, volume_eq_lintegral_horizontal (Crossings.measurableSet_sdiff_nicheII hK),
      ofReal_integral_eq_lintegral_ofReal hgint
        (Eventually.of_forall fun h => le_max_right _ _),
      ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_mono_ae hsec
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `(x_K − σ)₊ = (x_K − σ) + (σ − x_K)₊`
  have hsplit0 : ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), max (f h) 0 =
      (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h) +
        ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), max (σ h - xK K h) 0 := by
    rw [← integral_add hfint hnint]
    congr 1
    ext h
    simp only [hf]
    rcases le_total (xK K h - σ h) 0 with hle | hle
    · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hle, max_eq_right (by linarith)]; ring
  -- the correction lives on `{x_max > x_K}`
  have hE : ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), max (σ h - xK K h) 0 =
      ∫ h in overSet K θ, max (sigmaII K θ h - xK K h) 0 := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (fun h hh => hh.1) ?_
    filter_upwards [hin] with h hh hmem
    exact max_eq_right (by linarith [(hh hmem.1).2 hmem.2])
  -- `∫_strip (x_K − σ) ≤ Q_II(K)`, as in Theorem 17.4.2
  have hcompl : ∫ h in (Ioo (-(1 / 2) : ℝ) (1 / 2))ᶜ, σ h ≤ 0 := by
    refine setIntegral_nonpos_ae measurableSet_Ioo.compl ?_
    filter_upwards [hout, hedge] with h hh he hnot
    refine hh fun hI => hnot ⟨lt_of_le_of_ne hI.1 (Ne.symm he.2), lt_of_le_of_ne hI.2 he.1⟩
  have hsplit := integral_add_compl (measurableSet_Ioo (a := -(1 / 2 : ℝ)) (b := 1 / 2)) hσint
  have hQ : QII K θ = (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), xK K h) - ∫ h, σ h := by
    rw [QII, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    congr 1
    simp only [hσ, sigmaII]
    rw [integral_neg, neg_neg]
    exact heq
  have hfI : ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), f h =
      (∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), xK K h) - ∫ h in Ioo (-(1 / 2) : ℝ) (1 / 2), σ h := by
    rw [hf, integral_sub hxKint hσint.integrableOn]
  rw [hsplit0, ← hE, hQ, hfI]
  linarith

end AngledSofa.Paper.R1743
