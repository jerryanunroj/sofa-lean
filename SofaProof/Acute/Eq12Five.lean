import SofaProof.Acute.Eq12One

/-!
# Rigidity of the triple functional (Corollary 9.6.3, `FivePhaseRigid`)

The proof of Proposition 12.4.1 for `φ* < θ ≤ π/2` places `Q_θ` between two equal numbers:
`|G_θ| = A(K) ≤ Q_θ(x_K) ≤ Q_θ(x_G) = |G_θ|`. Concavity (Theorem 9.6.4) along the segment from
`x_K` to `x_G` in the convex class `L_θ` (Lemma 9.4.2) and the sum of squares (9.4) of
Theorem 9.6.2 then force every square in (9.4) to vanish. Corollary 9.6.3 turns the vanishing
squares into a horizontal translation.

This file proves the second half:

* `Fn.eq_mul_of_ac`: the integrating-factor step (an absolutely continuous product with a.e.
  zero derivative is constant);
* `lemma844_split`: **Lemma 8.4.4** with an arbitrary split `m ∈ [φ, χ]`, extended to `[0, θ]`
  by the outer squares, as in the proof of Corollary 9.6.3: the vanishing of the core squares
  of (9.4) (`CoreSquaresVanish`) forces `x = v sin(θ − t)`, `y = −v sin t` on `[0, θ]`;
* `IsCapθ.eq_image_add_of_supports`: the support data on the cap arcs determine a θ-cap in the
  strip ("the support data on the cap arcs determine the cap in the fixed strip");
* `fivePhaseRigid_of : Thm962Rigid → FivePhaseRigid`.

The first half is the named input `Thm962Rigid`: **Theorem 9.6.2 with Theorem 9.6.4**
(the sum of squares (9.4) and the concavity of `Q_θ` on `L_θ`), at the equality
`Q_θ(x_K) = Q_θ(x_G)` of Proposition 12.4.1: the core squares of (9.4) vanish for the support
differences `x = a_K − a_G`, `y = b_K − b_G` and some split `m`.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-! ## The vanishing squares and the named input -/

/-- The core squares of (9.4) vanish (Theorem 9.6.2): for the support differences `x`, `y` with
a.e. derivatives `x'`, `y'`, and the split `m`,
`ξ = (y − c x)/s − x' = 0` on `(φ, m)`, `η = y' + (x − c y)/s = 0` on `(m, χ)`,
`x' + x cot(θ − t) = 0` on `(0, φ) ∪ (m, θ)`, `y' − y cot t = 0` on `(0, m) ∪ (χ, θ)`, and the
height `w₂(m) = (x(m) sin m + y(m) sin(θ − m))/s` of the corner displacement is zero. -/
structure CoreSquaresVanish (θ φ m : ℝ) (x y x' y' : ℝ → ℝ) : Prop where
  arm_al : ∀ᵐ t, t ∈ Ioo φ m → (y t - cos θ * x t) / sin θ - x' t = 0
  arm_be : ∀ᵐ t, t ∈ Ioo m (θ - φ) → y' t + (x t - cos θ * y t) / sin θ = 0
  sq_x : ∀ᵐ t, t ∈ Ioo 0 φ ∪ Ioo m θ → x' t + x t * (cos (θ - t) / sin (θ - t)) = 0
  sq_y : ∀ᵐ t, t ∈ Ioo 0 m ∪ Ioo (θ - φ) θ → y' t - y t * (cos t / sin t) = 0
  height : x m * sin m + y m * sin (θ - m) = 0

/-- **Theorem 9.6.2 with Theorem 9.6.4** at the equality of Proposition 12.4.1 (the named
input of the five-phase rigidity): for `φ* < θ ≤ π/2` and the five-phase constants, if
`(K, B_K, D_K) ∈ L_θ`, `N(K) ⊆ K` and `Q_θ(x_K) = Q_θ(x_G)`, then for some split
`m ∈ [φ, χ]` the core squares of (9.4) vanish for `x = a_K − a_G`, `y = b_K − b_G`. In the paper:
`Q_θ` is a concave quadratic on the segment from `x_K` to `x_G` (Lemma 9.4.2, Theorem 9.6.4),
maximal at `x_G` (Theorem 10.4.1) with equal end values, so its second variation (9.4)
vanishes. -/
def Thm962Rigid : Prop :=
  ∀ θ, φStar < θ → θ ≤ π / 2 → ∀ φ ψ lam, FivePhaseSpec θ φ ψ lam →
    ∀ K : Set ℝ², InTriples θ φ K (Bcut θ φ K) (Dcut θ φ K) → nicheθ θ θ K ⊆ K →
      Qθ θ φ K (Bcut θ φ K) (Dcut θ φ K) =
        Qθ θ φ (fiveCap θ φ ψ lam) (Bcut θ φ (fiveCap θ φ ψ lam))
          (Dcut θ φ (fiveCap θ φ ψ lam)) →
      ∃ m ∈ Icc φ (θ - φ), CoreSquaresVanish θ φ m
        (fun t => suppA θ K t - suppA θ (fiveCap θ φ ψ lam) t)
        (fun t => suppB K t - suppB (fiveCap θ φ ψ lam) t)
        (fun t => deriv (suppA θ K) t - deriv (suppA θ (fiveCap θ φ ψ lam)) t)
        (fun t => deriv (suppB K) t - deriv (suppB (fiveCap θ φ ψ lam)) t)

/-! ## The integrating factor -/

namespace Fn

/-- The integrating-factor step: if `g` and `h` are absolutely continuous on `[s, t]` and
`g' h + g h' = 0` a.e., then `g h` is constant on `[s, t]`. -/
theorem eq_mul_of_ac {g h g' h' : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hg : AbsolutelyContinuousOnInterval g s t) (hh : AbsolutelyContinuousOnInterval h s t)
    (hgd : ∀ᵐ x, x ∈ Ioo s t → HasDerivAt g (g' x) x)
    (hhd : ∀ x ∈ Ioo s t, HasDerivAt h (h' x) x)
    (hz : ∀ᵐ x, x ∈ Ioo s t → g' x * h x + g x * h' x = 0) : g s * h s = g t * h t := by
  refine eq_of_ac_deriv_zero hst (hg.fun_mul hh) ?_
  filter_upwards [hgd, hz] with x hx hzx hxm
  exact ((hx hxm).mul (hhd x hxm)).congr_deriv (hzx hxm)

theorem ac_inv_sin {s t : ℝ} (hst : s ≤ t) (h : ∀ x ∈ Icc s t, sin x ≠ 0) :
    AbsolutelyContinuousOnInterval (fun x => (sin x)⁻¹) s t := by
  refine ContDiffOn.absolutelyContinuousOnInterval ?_
  refine contDiff_sin.contDiffOn.inv fun x hx => ?_
  rw [uIcc_of_le hst] at hx
  exact h x hx

theorem ac_inv_sin_sub {θ s t : ℝ} (hst : s ≤ t) (h : ∀ x ∈ Icc s t, sin (θ - x) ≠ 0) :
    AbsolutelyContinuousOnInterval (fun x => (sin (θ - x))⁻¹) s t := by
  refine ContDiffOn.absolutelyContinuousOnInterval ?_
  refine (contDiff_sin.comp (contDiff_const.sub contDiff_id)).contDiffOn.inv fun x hx => ?_
  rw [uIcc_of_le hst] at hx
  exact h x hx

theorem ac_exp (κ s t : ℝ) : AbsolutelyContinuousOnInterval (fun x => exp (κ * x)) s t :=
  (by fun_prop : ContDiff ℝ 1 fun x => exp (κ * x)).contDiffOn.absolutelyContinuousOnInterval

end Fn

/-! ## Lemma 8.4.4 with an arbitrary split -/

section Split

variable {θ φ m : ℝ} {x y x' y' : ℝ → ℝ}

/-- **Lemma 8.4.4** (rigidity from one split), extended to `[0, θ]` as in the proof of
Corollary 9.6.3: if the core squares of (9.4) vanish for Lipschitz support differences with
`x(θ) = y(0) = 0`, then `x = v sin(θ − t)` and `y = −v sin t` on `[0, θ]`. -/
theorem lemma844_split (hθ0 : 0 < θ) (hθ1 : θ < π) (hφ0 : 0 < φ) (hφm : φ ≤ m)
    (hmχ : m ≤ θ - φ) (hxac : ∀ s t, AbsolutelyContinuousOnInterval x s t)
    (hyac : ∀ s t, AbsolutelyContinuousOnInterval y s t)
    (hxd : ∀ᵐ t, HasDerivAt x (x' t) t) (hyd : ∀ᵐ t, HasDerivAt y (y' t) t)
    (hxθ : x θ = 0) (hy0 : y 0 = 0) (hsq : CoreSquaresVanish θ φ m x y x' y') :
    ∃ v : ℝ, ∀ t ∈ Icc 0 θ, x t = v * sin (θ - t) ∧ y t = -(v * sin t) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ0 hθ1
  have hm0 : 0 < m := hφ0.trans_le hφm
  have hmθ : m < θ := by linarith
  have hsin : ∀ t ∈ Ioo 0 θ, 0 < sin t := fun t ht =>
    sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hθ1)
  have hsin' : ∀ t ∈ Ioo 0 θ, 0 < sin (θ - t) := fun t ht =>
    sin_pos_of_pos_of_lt_pi (by linarith [ht.2]) (by linarith [ht.1])
  have hsm := hsin' m ⟨hm0, hmθ⟩
  set v := x m / sin (θ - m) with hv
  -- the displacement after subtracting the translation
  set X : ℝ → ℝ := fun t => x t - v * sin (θ - t) with hX
  set Y : ℝ → ℝ := fun t => y t + v * sin t with hY
  set X' : ℝ → ℝ := fun t => x' t + v * cos (θ - t) with hX'
  set Y' : ℝ → ℝ := fun t => y' t + v * cos t with hY'
  have hXac : ∀ s t, AbsolutelyContinuousOnInterval X s t := fun s t =>
    (hxac s t).fun_sub ((by fun_prop : ContDiff ℝ 1 fun t => v * sin (θ - t)).contDiffOn
      |>.absolutelyContinuousOnInterval)
  have hYac : ∀ s t, AbsolutelyContinuousOnInterval Y s t := fun s t =>
    (hyac s t).fun_add ((by fun_prop : ContDiff ℝ 1 fun t => v * sin t).contDiffOn
      |>.absolutelyContinuousOnInterval)
  have hXd : ∀ᵐ t, HasDerivAt X (X' t) t := by
    filter_upwards [hxd] with t ht
    refine (ht.sub ((((hasDerivAt_id t).const_sub θ).sin).const_mul v)).congr_deriv ?_
    simp only [hX', id]; ring
  have hYd : ∀ᵐ t, HasDerivAt Y (Y' t) t := by
    filter_upwards [hyd] with t ht
    exact (ht.add ((hasDerivAt_sin t).const_mul v))
  have hsθt : ∀ t, sin θ * cos (θ - t) - cos θ * sin (θ - t) = sin t := fun t => by
    rw [← sin_sub]; ring_nf
  have hsθt' : ∀ t, sin θ * cos t - cos θ * sin t = sin (θ - t) := fun t => by
    rw [← sin_sub]
  -- the four equations for `(X, Y)`
  have eA : ∀ᵐ t, t ∈ Ioo φ m → (Y t - cos θ * X t) / sin θ - X' t = 0 := by
    filter_upwards [hsq.arm_al] with t ht ht'
    have h := ht ht'
    have e := hsθt t
    simp only [hX, hY, hX']
    field_simp
    field_simp at h
    linear_combination h - v * e
  have eB : ∀ᵐ t, t ∈ Ioo m (θ - φ) → Y' t + (X t - cos θ * Y t) / sin θ = 0 := by
    filter_upwards [hsq.arm_be] with t ht ht'
    have h := ht ht'
    have e := hsθt' t
    simp only [hX, hY, hY']
    field_simp
    field_simp at h
    linear_combination h + v * e
  have eX : ∀ᵐ t, t ∈ Ioo 0 φ ∪ Ioo m θ → X' t * (sin (θ - t))⁻¹ +
      X t * (cos (θ - t) / sin (θ - t) ^ 2) = 0 := by
    filter_upwards [hsq.sq_x] with t ht ht'
    have h := ht ht'
    have hpos : sin (θ - t) ≠ 0 := by
      rcases ht' with h' | h'
      · exact (hsin' t ⟨h'.1, h'.2.trans (by linarith)⟩).ne'
      · exact (hsin' t ⟨hm0.trans h'.1, h'.2⟩).ne'
    simp only [hX, hX']
    field_simp
    field_simp at h
    linear_combination h
  have eY : ∀ᵐ t, t ∈ Ioo 0 m ∪ Ioo (θ - φ) θ → Y' t * (sin t)⁻¹ +
      Y t * (-cos t / sin t ^ 2) = 0 := by
    filter_upwards [hsq.sq_y] with t ht ht'
    have h := ht ht'
    have hpos : sin t ≠ 0 := by
      rcases ht' with h' | h'
      · exact (hsin t ⟨h'.1, h'.2.trans hmθ⟩).ne'
      · exact (hsin t ⟨by linarith [h'.1], h'.2⟩).ne'
    simp only [hY, hY']
    field_simp
    field_simp at h
    linear_combination h
  -- derivatives of the integrating factors
  have dS : ∀ t, sin (θ - t) ≠ 0 → HasDerivAt (fun x => (sin (θ - x))⁻¹)
      (cos (θ - t) / sin (θ - t) ^ 2) t := fun t ht => by
    refine ((((hasDerivAt_id t).const_sub θ).sin).inv ht).congr_deriv ?_
    simp only [id]; field_simp
  have dS' : ∀ t, sin t ≠ 0 → HasDerivAt (fun x => (sin x)⁻¹) (-cos t / sin t ^ 2) t :=
    fun t ht => ((hasDerivAt_sin t).inv ht).congr_deriv (by ring)
  -- `X(m) = Y(m) = 0`
  have hXm : X m = 0 := by simp only [hX, hv]; field_simp; ring
  have hYm : Y m = 0 := by
    have h := hsq.height
    have : Y m * sin (θ - m) = 0 := by
      simp only [hY, hv]
      field_simp
      linear_combination h
    exact (mul_eq_zero.1 this).resolve_right hsm.ne'
  -- step 1: `X = 0` on `[m, θ)`
  have step1 : ∀ t ∈ Ico m θ, X t = 0 := by
    intro t ht
    have hne : ∀ z ∈ Icc m t, sin (θ - z) ≠ 0 := fun z hz =>
      (hsin' z ⟨hm0.trans_le hz.1, hz.2.trans_lt ht.2⟩).ne'
    have := Fn.eq_mul_of_ac ht.1 (hXac m t) (Fn.ac_inv_sin_sub ht.1 hne)
      (hXd.mono fun z hz _ => hz) (fun z hz => dS z (hne z (Ioo_subset_Icc_self hz)))
      (eX.mono fun z hz hz' => hz (Or.inr ⟨hz'.1, hz'.2.trans ht.2⟩))
    rw [hXm, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (inv_ne_zero (hne t ⟨ht.1, le_rfl⟩))
  -- step 2: `Y = 0` on `(0, m]`
  have step2 : ∀ t ∈ Ioc 0 m, Y t = 0 := by
    intro t ht
    have hne : ∀ z ∈ Icc t m, sin z ≠ 0 := fun z hz =>
      (hsin z ⟨ht.1.trans_le hz.1, hz.2.trans_lt hmθ⟩).ne'
    have := Fn.eq_mul_of_ac ht.2 (hYac t m) (Fn.ac_inv_sin ht.2 hne)
      (hYd.mono fun z hz _ => hz) (fun z hz => dS' z (hne z (Ioo_subset_Icc_self hz)))
      (eY.mono fun z hz hz' => hz (Or.inl ⟨ht.1.trans hz'.1, hz'.2⟩))
    rw [hYm, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (hne t ⟨le_rfl, ht.2⟩))
  -- step 3: `X = 0` on `[φ, m]`
  have step3 : ∀ t ∈ Icc φ m, X t = 0 := by
    intro t ht
    set k := cos θ / sin θ with hk
    have := Fn.eq_mul_of_ac (h' := fun z => k * exp (k * z)) ht.2 (hXac t m) (Fn.ac_exp k t m)
      (hXd.mono fun z hz _ => hz)
      (fun z _ => ((hasDerivAt_id z).const_mul k).exp.congr_deriv (by simp only [id]; ring))
      (by
        filter_upwards [eA] with z hz hz'
        have h := hz ⟨ht.1.trans_lt hz'.1, hz'.2⟩
        rw [step2 z ⟨hφ0.trans_le (ht.1.trans hz'.1.le), hz'.2.le⟩] at h
        have e2 : X' z + k * X z = -((0 - cos θ * X z) / sin θ - X' z) := by rw [hk]; ring
        linear_combination exp (k * z) * (e2 - h))
    rw [hXm, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (exp_pos _).ne'
  -- step 4: `Y = 0` on `[m, χ]`
  have step4 : ∀ t ∈ Icc m (θ - φ), Y t = 0 := by
    intro t ht
    set k := cos θ / sin θ with hk
    have := Fn.eq_mul_of_ac (h' := fun z => -k * exp (-k * z)) ht.1 (hYac m t)
      (Fn.ac_exp (-k) m t) (hYd.mono fun z hz _ => hz)
      (fun z _ => ((hasDerivAt_id z).const_mul (-k)).exp.congr_deriv (by simp only [id]; ring))
      (by
        filter_upwards [eB] with z hz hz'
        have h := hz ⟨hz'.1, hz'.2.trans_le ht.2⟩
        rw [step1 z ⟨hz'.1.le, by linarith [hz'.2, ht.2]⟩] at h
        have e2 : Y' z - k * Y z = Y' z + (0 - cos θ * Y z) / sin θ := by rw [hk]; ring
        linear_combination exp (-k * z) * (e2 + h))
    rw [hYm, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (exp_pos _).ne'
  -- step 5: `X = 0` on `[0, φ]`
  have step5 : ∀ t ∈ Icc 0 φ, X t = 0 := by
    intro t ht
    have hne : ∀ z ∈ Icc t φ, sin (θ - z) ≠ 0 := fun z hz =>
      (sin_pos_of_pos_of_lt_pi (by linarith [hz.2]) (by linarith [ht.1, hz.1])).ne'
    have := Fn.eq_mul_of_ac ht.2 (hXac t φ) (Fn.ac_inv_sin_sub ht.2 hne)
      (hXd.mono fun z hz _ => hz) (fun z hz => dS z (hne z (Ioo_subset_Icc_self hz)))
      (eX.mono fun z hz hz' => hz (Or.inl ⟨ht.1.trans_lt hz'.1, hz'.2⟩))
    rw [step3 φ ⟨le_rfl, hφm⟩, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (inv_ne_zero (hne t ⟨le_rfl, ht.2⟩))
  -- step 6: `Y = 0` on `[χ, θ]`
  have step6 : ∀ t ∈ Icc (θ - φ) θ, Y t = 0 := by
    intro t ht
    have hne : ∀ z ∈ Icc (θ - φ) t, sin z ≠ 0 := fun z hz =>
      (sin_pos_of_pos_of_lt_pi (by linarith [hz.1]) (by linarith [hz.2, ht.2])).ne'
    have := Fn.eq_mul_of_ac ht.1 (hYac (θ - φ) t) (Fn.ac_inv_sin ht.1 hne)
      (hYd.mono fun z hz _ => hz) (fun z hz => dS' z (hne z (Ioo_subset_Icc_self hz)))
      (eY.mono fun z hz hz' => hz (Or.inr ⟨hz'.1, hz'.2.trans_le ht.2⟩))
    rw [step4 (θ - φ) ⟨hmχ, le_rfl⟩, zero_mul] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (inv_ne_zero (hne t ⟨ht.1, le_rfl⟩))
  refine ⟨v, fun t ht => ⟨?_, ?_⟩⟩
  · have : X t = 0 := by
      rcases le_total t φ with h | h
      · exact step5 t ⟨ht.1, h⟩
      rcases le_total t m with h' | h'
      · exact step3 t ⟨h, h'⟩
      rcases eq_or_lt_of_le ht.2 with h'' | h''
      · subst h''; simp only [hX, hxθ, sub_self, sin_zero, mul_zero]
      · exact step1 t ⟨h', h''⟩
    simp only [hX] at this; linarith
  · have : Y t = 0 := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simp only [hY, hy0, sin_zero, mul_zero, add_zero]
      rcases le_total t m with h' | h'
      · exact step2 t ⟨h, h'⟩
      rcases le_total t (θ - φ) with h'' | h''
      · exact step4 t ⟨h', h''⟩
      · exact step6 t ⟨h'', ht.2⟩
    simp only [hY] at this; linarith

end Split

/-! ## The support data determine the cap -/

variable {θ : ℝ} {K K' : Set ℝ²}

/-- The support data on the cap arcs determine a θ-cap in the strip: if the supports of two
θ-caps differ by those of the horizontal vector `(v, 0)`, the caps differ by `(v, 0)`. -/
theorem IsCapθ.eq_image_add_of_supports (hK : IsCapθ θ θ K) (hK' : IsCapθ θ θ K') (v : ℝ)
    (ha : ∀ t ∈ Icc 0 θ, suppA θ K t = suppA θ K' t + v * sin (θ - t))
    (hb : ∀ t ∈ Icc 0 θ, suppB K t = suppB K' t - v * sin t) :
    K = (· + !₂[v, 0]) '' K' := by
  ext p
  rw [Set.image_add_right, mem_preimage, hK.mem_iff_full, hK'.mem_iff_full]
  have e0 : (p + -!₂[v, 0]) 0 = p 0 - v := by simp; ring
  have e1 : (p + -!₂[v, 0]) 1 = p 1 := by simp
  simp only [inner_u_al, inner_u_be, e0, e1]
  refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
  rw [ha t ht, hb t ht]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-! ## Proposition 12.4.1, five-phase rigidity -/

/-- **Corollary 9.6.3** at the five-phase maximizer (the named input `FivePhaseRigid` of
Proposition 12.4.1), from Theorem 9.6.2 with Theorem 9.6.4 (`Thm962Rigid`): the support
differences are those of a horizontal translation (Lemma 8.4.4 with the outer squares), and
the support data determine the cap. -/
theorem fivePhaseRigid_of (h : Thm962Rigid) : FivePhaseRigid := by
  intro θ hθ h1 φ ψ lam hsp K hT hN hQ
  obtain ⟨m, hm, hsq⟩ := h θ hθ h1 φ ψ lam hsp K hT hN hQ
  set KG := fiveCap θ φ ψ lam
  have hKG : IsCapθ θ θ KG := isCapθ_fiveCap hθ h1 hsp
  have hK : IsCapθ θ θ K := hT.injCap.isCap
  have hθ0 : 0 < θ := φStar_pos'.trans hθ
  have hθπ : θ < π := by linarith [pi_pos]
  have hφ0 : 0 < φ := hsp.1
  obtain ⟨La, hLa⟩ := lipschitzWith_suppA hK.isCompact hK.nonempty θ
  obtain ⟨Lb, hLb⟩ := lipschitzWith_suppB hK.isCompact hK.nonempty
  obtain ⟨La', hLa'⟩ := lipschitzWith_suppA hKG.isCompact hKG.nonempty θ
  obtain ⟨Lb', hLb'⟩ := lipschitzWith_suppB hKG.isCompact hKG.nonempty
  have hxac : ∀ s t, AbsolutelyContinuousOnInterval
      (fun t => suppA θ K t - suppA θ KG t) s t := fun s t =>
    (hLa.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval.fun_sub
      (hLa'.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval
  have hyac : ∀ s t, AbsolutelyContinuousOnInterval
      (fun t => suppB K t - suppB KG t) s t := fun s t =>
    (hLb.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval.fun_sub
      (hLb'.lipschitzOnWith (s := uIcc s t)).absolutelyContinuousOnInterval
  have hxd : ∀ᵐ t, HasDerivAt (fun t => suppA θ K t - suppA θ KG t)
      (deriv (suppA θ K) t - deriv (suppA θ KG) t) t := by
    filter_upwards [hLa.ae_differentiableAt, hLa'.ae_differentiableAt] with t h1 h2
    exact h1.hasDerivAt.sub h2.hasDerivAt
  have hyd : ∀ᵐ t, HasDerivAt (fun t => suppB K t - suppB KG t)
      (deriv (suppB K) t - deriv (suppB KG) t) t := by
    filter_upwards [hLb.ae_differentiableAt, hLb'.ae_differentiableAt] with t h1 h2
    exact h1.hasDerivAt.sub h2.hasDerivAt
  have hxθ : suppA θ K θ - suppA θ KG θ = 0 := by
    simp only [suppA, hK.supp_end, hKG.supp_end, sub_self]
  have hy0 : suppB K 0 - suppB KG 0 = 0 := by
    simp only [suppB, be_zero, hK.supp_top, hKG.supp_top, sub_self]
  obtain ⟨v, hv⟩ := lemma844_split hθ0 hθπ hφ0 hm.1 hm.2 hxac hyac hxd hyd hxθ hy0 hsq
  refine ⟨v, hK.eq_image_add_of_supports hKG v (fun t ht => ?_) (fun t ht => ?_)⟩
  · have := (hv t ht).1; linarith
  · have := (hv t ht).2; linarith

end AngledSofa.Acute
