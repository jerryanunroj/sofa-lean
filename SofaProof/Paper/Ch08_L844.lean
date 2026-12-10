import SofaProof.Acute.Eq12Five

/-!
# Lemma 8.4.4 (Rigidity from one split), general form

**Lemma 8.4.4.** Let `0 < θ < π`, `0 ≤ a ≤ m ≤ b ≤ θ`, with `a < b`. Write a Lipschitz
displacement `w` on `[a, b]` in terms of its two projections `x = w · u_α`, `y = w · u_β`.
Suppose `w₂(m) = 0` and, almost everywhere,

* `y' − y cot t = 0`, `x' = (y − c x)/s` on `(a, m)`,
* `x' + x cot(θ − t) = 0`, `y' = (c y − x)/s` on `(m, b)`.

Then `w` is a constant horizontal vector.

Here `u_α = u(α(t))`, `u_β = u(β(t))` are the outer normals of the acute hallway at time `t`
(`Acute.al`, `Acute.be`), `s = sin θ`, `c = cos θ`. The derivatives `x'`, `y'` are `deriv`;
`x` and `y` are absolutely continuous on `[a, b]`, hence differentiable almost everywhere, so the
almost-everywhere equations carry no information from points of non-differentiability.

## Main statements

* `lemma844_proj`: the lemma for the projections: two absolutely continuous functions `x`, `y`
  on `[a, b]` with `x(m) sin m + y(m) sin(θ − m) = 0` (this is `s · w₂(m)`) satisfying the four
  equations are `x = v sin(θ − t)`, `y = −v sin t` on `[a, b]`, the projections of `(v, 0)`;
* `lemma844`: **Lemma 8.4.4** as printed, for a displacement `w : ℝ → ℝ²` that is Lipschitz on
  `[a, b]`: `w = (v, 0)` on `[a, b]` for some `v`.

The proof follows the printed one: subtract `w(m) = (v, 0)`, whose projections
`v sin(θ − t)`, `−v sin t` satisfy all four equations. On the left `y / sin t` is constant, hence
zero by its value at `m`; then `x' + k x = 0` with zero terminal value. On the right
`x / sin(θ − t)` is constant and zero, and `y' − k y = 0` with zero initial value.
The earlier special cases are `Acute.Fn.yD_eq_of_mL`, `Acute.Fn.xD_eq_of_fL` (`a = 0`,
`m = b = θ`, `Eq12One.lean`) and `Acute.lemma844_split` (`Eq12Five.lean`).
-/

noncomputable section

namespace AngledSofa.Paper

open Real Set Sofa MeasureTheory Filter Topology
open AngledSofa.Acute
open scoped RealInnerProductSpace

variable {θ a m b : ℝ}

/-- A function continuous on `[s, t]` (`s < t`) that vanishes on `(s, t]` vanishes at `s`. -/
theorem lemma844_zero_left {f : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (h : ∀ z ∈ Ioc s t, f z = 0) : f s = 0 := by
  have := Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℝ)) (s := Ioc s t)
    (t := Icc s t) h hf continuousOn_const Ioc_subset_Icc_self (by rw [closure_Ioc hst.ne])
  exact this ⟨le_rfl, hst.le⟩

/-- A function continuous on `[s, t]` (`s < t`) that vanishes on `[s, t)` vanishes at `t`. -/
theorem lemma844_zero_right {f : ℝ → ℝ} {s t : ℝ} (hst : s < t) (hf : ContinuousOn f (Icc s t))
    (h : ∀ z ∈ Ico s t, f z = 0) : f t = 0 := by
  have := Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℝ)) (s := Ico s t)
    (t := Icc s t) h hf continuousOn_const Ico_subset_Icc_self (by rw [closure_Ico hst.ne])
  exact this ⟨hst.le, le_rfl⟩

/-- **Lemma 8.4.4** (rigidity from one split), for the two projections `x = w · u_α`,
`y = w · u_β` of the displacement. Let `0 < θ < π`, `0 ≤ a ≤ m ≤ b ≤ θ`, `a < b`, and let `x`, `y`
be absolutely continuous on `[a, b]`. If `x(m) sin m + y(m) sin(θ − m) = 0` (that is,
`s · w₂(m) = 0`) and almost everywhere `y' − y cot t = 0`, `x' = (y − c x)/s` on `(a, m)` and
`x' + x cot(θ − t) = 0`, `y' = (c y − x)/s` on `(m, b)`, then `x = v sin(θ − t)` and
`y = −v sin t` on `[a, b]`, the projections of the constant horizontal vector `(v, 0)`. -/
theorem lemma844_proj (hθ0 : 0 < θ) (hθπ : θ < π) (ha0 : 0 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hbθ : b ≤ θ) (hab : a < b) {x y : ℝ → ℝ}
    (hxac : AbsolutelyContinuousOnInterval x a b) (hyac : AbsolutelyContinuousOnInterval y a b)
    (hw2 : x m * sin m + y m * sin (θ - m) = 0)
    (hL : ∀ᵐ t, t ∈ Ioo a m → deriv y t - y t * (cos t / sin t) = 0 ∧
      deriv x t = (y t - cos θ * x t) / sin θ)
    (hR : ∀ᵐ t, t ∈ Ioo m b → deriv x t + x t * (cos (θ - t) / sin (θ - t)) = 0 ∧
      deriv y t = (cos θ * y t - x t) / sin θ) :
    ∃ v : ℝ, ∀ t ∈ Icc a b, x t = v * sin (θ - t) ∧ y t = -(v * sin t) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  set v := (x m * cos m - y m * cos (θ - m)) / sin θ with hv
  clear_value v
  set X : ℝ → ℝ := fun t => x t - v * sin (θ - t) with hX
  set Y : ℝ → ℝ := fun t => y t + v * sin t with hY
  set X' : ℝ → ℝ := fun t => deriv x t + v * cos (θ - t) with hX'
  set Y' : ℝ → ℝ := fun t => deriv y t + v * cos t with hY'
  have hsub : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → uIcc s t ⊆ uIcc a b := fun h1 h2 h3 => by
    rw [uIcc_of_le hab.le]
    exact uIcc_subset_Icc ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩
  have hXac : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → AbsolutelyContinuousOnInterval X s t :=
    fun h1 h2 h3 => ((hxac.mono (hsub h1 h2 h3)).fun_sub
      ((by fun_prop : ContDiff ℝ 1 fun t => v * sin (θ - t)).contDiffOn
        |>.absolutelyContinuousOnInterval))
  have hYac : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → AbsolutelyContinuousOnInterval Y s t :=
    fun h1 h2 h3 => ((hyac.mono (hsub h1 h2 h3)).fun_add
      ((by fun_prop : ContDiff ℝ 1 fun t => v * sin t).contDiffOn
        |>.absolutelyContinuousOnInterval))
  have hXc : ContinuousOn X (Icc a b) := by
    have := (hXac le_rfl hab.le le_rfl).continuousOn; rwa [uIcc_of_le hab.le] at this
  have hYc : ContinuousOn Y (Icc a b) := by
    have := (hYac le_rfl hab.le le_rfl).continuousOn; rwa [uIcc_of_le hab.le] at this
  have hXd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt X (X' t) t := by
    filter_upwards [hxac.ae_differentiableAt] with t ht ht'
    have hd := (ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht')).hasDerivAt
    refine (hd.sub ((((hasDerivAt_id t).const_sub θ).sin).const_mul v)).congr_deriv ?_
    simp only [hX', id]; ring
  have hYd : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt Y (Y' t) t := by
    filter_upwards [hyac.ae_differentiableAt] with t ht ht'
    have hd := (ht (by rw [uIcc_of_le hab.le]; exact Ioo_subset_Icc_self ht')).hasDerivAt
    exact hd.add ((hasDerivAt_sin t).const_mul v)
  have hsθt : ∀ t, sin θ * cos (θ - t) - cos θ * sin (θ - t) = sin t := fun t => by
    rw [← sin_sub]; ring_nf
  have hsθt' : ∀ t, sin θ * cos t - cos θ * sin t = sin (θ - t) := fun t => by
    rw [← sin_sub]
  have hsin : ∀ t, 0 < t → t < π → 0 < sin t := fun t h1 h2 => sin_pos_of_pos_of_lt_pi h1 h2
  -- the equations for `(X, Y)`
  have eL : ∀ᵐ t, t ∈ Ioo a m → Y' t * (sin t)⁻¹ + Y t * (-cos t / sin t ^ 2) = 0 ∧
      X' t = (Y t - cos θ * X t) / sin θ := by
    filter_upwards [hL] with t ht ht'
    obtain ⟨h1, h2⟩ := ht ht'
    have hst : sin t ≠ 0 := (hsin t (ha0.trans_lt ht'.1) (by linarith [ht'.2])).ne'
    constructor
    · simp only [hY, hY']
      field_simp
      field_simp at h1
      linear_combination h1
    · simp only [hX, hY, hX', h2]
      field_simp
      linear_combination v * hsθt t
  have eR : ∀ᵐ t, t ∈ Ioo m b → X' t * (sin (θ - t))⁻¹ +
      X t * (cos (θ - t) / sin (θ - t) ^ 2) = 0 ∧ Y' t = (cos θ * Y t - X t) / sin θ := by
    filter_upwards [hR] with t ht ht'
    obtain ⟨h1, h2⟩ := ht ht'
    have hst : sin (θ - t) ≠ 0 :=
      (hsin (θ - t) (by linarith [ht'.2]) (by linarith [ht'.1])).ne'
    constructor
    · simp only [hX, hX']
      field_simp
      field_simp at h1
      linear_combination h1
    · simp only [hX, hY, hY', h2]
      field_simp
      linear_combination v * hsθt' t
  -- derivatives of the integrating factors
  have dS : ∀ t, sin (θ - t) ≠ 0 → HasDerivAt (fun x => (sin (θ - x))⁻¹)
      (cos (θ - t) / sin (θ - t) ^ 2) t := fun t ht => by
    refine ((((hasDerivAt_id t).const_sub θ).sin).inv ht).congr_deriv ?_
    simp only [id]; field_simp
  have dS' : ∀ t, sin t ≠ 0 → HasDerivAt (fun x => (sin x)⁻¹) (-cos t / sin t ^ 2) t :=
    fun t ht => ((hasDerivAt_sin t).inv ht).congr_deriv (by ring)
  -- `X(m) = Y(m) = 0`
  have hsplit : sin θ = sin (θ - m) * cos m + cos (θ - m) * sin m := by
    rw [← sin_add]; ring_nf
  have hXm : X m = 0 := by
    have : sin θ * X m = 0 := by
      simp only [hX, hv]
      field_simp
      linear_combination x m * hsplit + cos (θ - m) * hw2
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  have hYm : Y m = 0 := by
    have : sin θ * Y m = 0 := by
      simp only [hY, hv]
      field_simp
      linear_combination y m * hsplit + cos m * hw2
    exact (mul_eq_zero.1 this).resolve_left hs.ne'
  set k := cos θ / sin θ with hk
  -- the left part `[a, m]`
  have left : ∀ t ∈ Icc a m, X t = 0 ∧ Y t = 0 := by
    rcases eq_or_lt_of_le ham with hEq | hlt
    · intro t ht
      have : t = m := le_antisymm ht.2 (hEq ▸ ht.1)
      subst this; exact ⟨hXm, hYm⟩
    -- `Y = 0` on `(a, m]`
    have hY1 : ∀ t ∈ Ioc a m, Y t = 0 := by
      intro t ht
      have hne : ∀ z ∈ Icc t m, sin z ≠ 0 := fun z hz =>
        (hsin z (ha0.trans_lt (ht.1.trans_le hz.1)) (by linarith [hz.2])).ne'
      have := Fn.eq_mul_of_ac ht.2 (hYac ht.1.le ht.2 hmb) (Fn.ac_inv_sin ht.2 hne)
        (hYd.mono fun z hz hz' => hz ⟨ht.1.trans hz'.1, hz'.2.trans_le hmb⟩)
        (fun z hz => dS' z (hne z (Ioo_subset_Icc_self hz)))
        (eL.mono fun z hz hz' => (hz ⟨ht.1.trans hz'.1, hz'.2⟩).1)
      rw [hYm, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (hne t ⟨le_rfl, ht.2⟩))
    have hY2 : ∀ t ∈ Icc a m, Y t = 0 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        exact lemma844_zero_left hlt (hYc.mono (Icc_subset_Icc le_rfl hmb)) hY1
      · exact hY1 t ⟨h, ht.2⟩
    intro t ht
    refine ⟨?_, hY2 t ht⟩
    have := Fn.eq_mul_of_ac (h' := fun z => k * exp (k * z)) ht.2 (hXac ht.1 ht.2 hmb)
      (Fn.ac_exp k t m)
      (hXd.mono fun z hz hz' => hz ⟨ht.1.trans_lt hz'.1, hz'.2.trans_le hmb⟩)
      (fun z _ => ((hasDerivAt_id z).const_mul k).exp.congr_deriv (by simp only [id]; ring))
      (by
        filter_upwards [eL] with z hz hz'
        have h := (hz ⟨ht.1.trans_lt hz'.1, hz'.2⟩).2
        rw [hY2 z ⟨ht.1.trans hz'.1.le, hz'.2.le⟩] at h
        rw [h, hk]; ring)
    rw [hXm, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  -- the right part `[m, b]`
  have right : ∀ t ∈ Icc m b, X t = 0 ∧ Y t = 0 := by
    rcases eq_or_lt_of_le hmb with hEq | hlt
    · intro t ht
      have : t = m := le_antisymm (hEq ▸ ht.2) ht.1
      subst this; exact ⟨hXm, hYm⟩
    -- `X = 0` on `[m, b)`
    have hX1 : ∀ t ∈ Ico m b, X t = 0 := by
      intro t ht
      have hne : ∀ z ∈ Icc m t, sin (θ - z) ≠ 0 := fun z hz =>
        (hsin (θ - z) (by linarith [hz.2, ht.2]) (by linarith [hz.1, ha0.trans ham])).ne'
      have := Fn.eq_mul_of_ac ht.1 (hXac ham ht.1 ht.2.le) (Fn.ac_inv_sin_sub ht.1 hne)
        (hXd.mono fun z hz hz' => hz ⟨(ham.trans_lt hz'.1), hz'.2.trans ht.2⟩)
        (fun z hz => dS z (hne z (Ioo_subset_Icc_self hz)))
        (eR.mono fun z hz hz' => (hz ⟨hz'.1, hz'.2.trans ht.2⟩).1)
      rw [hXm, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (inv_ne_zero (hne t ⟨ht.1, le_rfl⟩))
    have hX2 : ∀ t ∈ Icc m b, X t = 0 := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with h | h
      · subst h
        exact lemma844_zero_right hlt (hXc.mono (Icc_subset_Icc ham le_rfl)) hX1
      · exact hX1 t ⟨ht.1, h⟩
    intro t ht
    refine ⟨hX2 t ht, ?_⟩
    have := Fn.eq_mul_of_ac (h' := fun z => -k * exp (-k * z)) ht.1 (hYac ham ht.1 ht.2)
      (Fn.ac_exp (-k) m t)
      (hYd.mono fun z hz hz' => hz ⟨ham.trans_lt hz'.1, hz'.2.trans_le ht.2⟩)
      (fun z _ => ((hasDerivAt_id z).const_mul (-k)).exp.congr_deriv (by simp only [id]; ring))
      (by
        filter_upwards [eR] with z hz hz'
        have h := (hz ⟨hz'.1, hz'.2.trans_le ht.2⟩).2
        rw [hX2 z ⟨hz'.1.le, hz'.2.le.trans ht.2⟩] at h
        rw [h, hk]; ring)
    rw [hYm, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (exp_pos _).ne'
  refine ⟨v, fun t ht => ?_⟩
  have hXY : X t = 0 ∧ Y t = 0 := by
    rcases le_total t m with h | h
    · exact left t ⟨ht.1, h⟩
    · exact right t ⟨h, ht.2⟩
  simp only [hX, hY] at hXY
  constructor <;> linarith [hXY.1, hXY.2]

/-- **Lemma 8.4.4** (rigidity from one split), as printed. Let `0 < θ < π`,
`0 ≤ a ≤ m ≤ b ≤ θ`, with `a < b`. Let `w` be a Lipschitz displacement on `[a, b]`, with
projections `x = w · u_α`, `y = w · u_β`. Suppose `w₂(m) = 0` and, almost everywhere,
`y' − y cot t = 0`, `x' = (y − c x)/s` on `(a, m)` and `x' + x cot(θ − t) = 0`,
`y' = (c y − x)/s` on `(m, b)`. Then `w` is a constant horizontal vector on `[a, b]`. -/
theorem lemma844 (hθ0 : 0 < θ) (hθπ : θ < π) (ha0 : 0 ≤ a) (ham : a ≤ m) (hmb : m ≤ b)
    (hbθ : b ≤ θ) (hab : a < b) {w : ℝ → ℝ²} {L : NNReal} (hw : LipschitzOnWith L w (Icc a b))
    (hw2 : w m 1 = 0)
    (hL : ∀ᵐ t, t ∈ Ioo a m →
      deriv (fun t => ⟪w t, u (be t)⟫) t - ⟪w t, u (be t)⟫ * (cos t / sin t) = 0 ∧
      deriv (fun t => ⟪w t, u (al θ t)⟫) t =
        (⟪w t, u (be t)⟫ - cos θ * ⟪w t, u (al θ t)⟫) / sin θ)
    (hR : ∀ᵐ t, t ∈ Ioo m b →
      deriv (fun t => ⟪w t, u (al θ t)⟫) t +
        ⟪w t, u (al θ t)⟫ * (cos (θ - t) / sin (θ - t)) = 0 ∧
      deriv (fun t => ⟪w t, u (be t)⟫) t =
        (cos θ * ⟪w t, u (be t)⟫ - ⟪w t, u (al θ t)⟫) / sin θ) :
    ∃ v : ℝ, ∀ t ∈ Icc a b, w t = !₂[v, 0] := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθπ
  have hu : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hcomp : ∀ i : Fin 2, AbsolutelyContinuousOnInterval (fun t => w t i) a b := by
    intro i
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitz.comp_lipschitzOnWith hw
    rw [← hu] at h
    exact h.absolutelyContinuousOnInterval
  have hcs : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → AbsolutelyContinuousOnInterval g a b :=
    fun g hg => hg.contDiffOn.absolutelyContinuousOnInterval
  have hxac : AbsolutelyContinuousOnInterval (fun t => ⟪w t, u (al θ t)⟫) a b := by
    have := ((hcomp 0).fun_mul (hcs (fun t => sin (θ - t)) (by fun_prop))).fun_add
      ((hcomp 1).fun_mul (hcs (fun t => cos (θ - t)) (by fun_prop)))
    have e : (fun t => ⟪w t, u (al θ t)⟫) =
        fun t => w t 0 * sin (θ - t) + w t 1 * cos (θ - t) := funext fun t => inner_u_al _ _ _
    rw [e]; exact this
  have hyac : AbsolutelyContinuousOnInterval (fun t => ⟪w t, u (be t)⟫) a b := by
    have := ((hcomp 0).fun_mul (hcs (fun t => -sin t) (by fun_prop))).fun_add
      ((hcomp 1).fun_mul (hcs (fun t => cos t) (by fun_prop)))
    have e : (fun t => ⟪w t, u (be t)⟫) = fun t => w t 0 * -sin t + w t 1 * cos t :=
      funext fun t => by rw [inner_u_be]; ring
    rw [e]; exact this
  have hw2' : ⟪w m, u (al θ m)⟫ * sin m + ⟪w m, u (be m)⟫ * sin (θ - m) = 0 := by
    rw [inner_u_al, inner_u_be, hw2]; ring
  obtain ⟨v, hv⟩ := lemma844_proj hθ0 hθπ ha0 ham hmb hbθ hab hxac hyac hw2' hL hR
  refine ⟨v, fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hv t ht
  rw [inner_u_al] at h1
  rw [inner_u_be] at h2
  have hsplit : sin θ = sin (θ - t) * cos t + cos (θ - t) * sin t := by
    rw [← sin_add]; ring_nf
  have e1 : sin θ * w t 1 = 0 := by
    linear_combination sin t * h1 + sin (θ - t) * h2 + w t 1 * hsplit
  have hw1 : w t 1 = 0 := (mul_eq_zero.1 e1).resolve_left hs.ne'
  have e0 : sin θ * w t 0 = sin θ * v := by
    rw [hw1] at h1 h2
    linear_combination cos t * h1 - cos (θ - t) * h2 + (w t 0 - v) * hsplit
  have hw0 : w t 0 = v := mul_left_cancel₀ hs.ne' e0
  ext i
  fin_cases i
  · simp [hw0]
  · simp [hw1]

end AngledSofa.Paper
