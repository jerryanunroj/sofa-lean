import SofaProof.Obtuse.PatternI.S1959Defs

/-!
# Wall functions and Lemma 19.5.4 (a)

The wall functions `A_z(t) = (z − q) · u_α` and `B_z(t) = (z − q) · u_β` of Section 19.1 satisfy
(19.7) in one-sided form, for every cap (no regularity is needed):

* the left derivative of `A_z` is `sF + (B_z − cA_z)/s` (`hasDerivWithinAt_wallAz_Iio`; `F`
  is defined with the left derivative `a' = e⁻_K ∘ α`);
* the right derivative of `B_z` is `(cB_z − A_z)/s − sG` (`hasDerivWithinAt_wallBz_Ioi`; `G`
  is defined with the right derivative `b' = e⁺_K ∘ β`).

From these we prove **Lemma 19.5.4 (a)** (walls from a point outside the niche):
`lem1954a_al` and its mirror `lem1954a_be`. The paper states it for a structured maximizer;
the proof uses only `z ∉ N(K)`, the sign of one arm, and (19.7), so we prove it for every
compact convex `K`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-! ## Monotonicity from one-sided derivatives -/

/-- A continuous function with nonnegative left derivatives on `(a, b]` satisfies
`g a ≤ g b`. -/
theorem le_of_hasDerivWithinAt_Iio_nonneg {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ioc a b, HasDerivWithinAt g (g' x) (Iio x) x)
    (hpos : ∀ x ∈ Ioc a b, 0 ≤ g' x) : g a ≤ g b := by
  -- reflect: `h y = g (−y)` on `[−b, −a]` has nonpositive right derivatives
  set h : ℝ → ℝ := fun y => g (-y) with hh
  have hcont : ContinuousOn h (Icc (-b) (-a)) := by
    refine hc.comp continuous_neg.continuousOn ?_
    intro y hy; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hder : ∀ y ∈ Ico (-b) (-a), HasDerivWithinAt h (-g' (-y)) (Ici y) y := by
    intro y hy
    have hx : -y ∈ Ioc a b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 := hd (-y) hx
    have h2 : HasDerivWithinAt (fun y : ℝ => -y) (-1) (Ioi y) y := (hasDerivAt_neg y).hasDerivWithinAt
    have h3 : HasDerivWithinAt h (g' (-y) * -1) (Ioi y) y :=
      h1.comp y h2 (fun w hw => by simp only [mem_Iio, mem_Ioi] at hw ⊢; linarith)
    rw [mul_neg_one] at h3
    exact hasDerivWithinAt_Ioi_iff_Ici.1 h3
  have key := image_le_of_deriv_right_le_deriv_boundary (f := h) (f' := fun y => -g' (-y))
    (a := -b) (b := -a) (B := fun _ => h (-b)) (B' := fun _ => 0) hcont hder le_rfl
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun y hy => by
      have := hpos (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      show -g' (-y) ≤ 0
      linarith)
    (x := -a) ⟨by linarith, le_rfl⟩
  simpa [hh] using key

/-- A continuous function with nonpositive right derivatives on `[a, b)` satisfies
`g b ≤ g a`. -/
theorem le_of_hasDerivWithinAt_Ioi_nonpos {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt g (g' x) (Ioi x) x)
    (hneg : ∀ x ∈ Ico a b, g' x ≤ 0) : g b ≤ g a :=
  image_le_of_deriv_right_le_deriv_boundary (f := g) (f' := g') (B := fun _ => g a)
    (B' := fun _ => 0) hc (fun x hx => hasDerivWithinAt_Ioi_iff_Ici.1 (hd x hx)) le_rfl
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) hneg ⟨hab, le_rfl⟩

/-! ## The wall functions -/

theorem u_add59 (t φ : ℝ) : u (t + φ) = cos φ • u t + sin φ • v t := by
  ext i; fin_cases i <;> simp [u, v, cos_add, sin_add] <;> ring

theorem be_eq_al_add (θ t : ℝ) : be t = al θ t + θ := by unfold be al; ring

theorem u_be_eq (θ t : ℝ) : u (be t) = cos θ • u (al θ t) + sin θ • v (al θ t) := by
  rw [be_eq_al_add, u_add59]

theorem sin_ne_zero_of_obtuse (hθ1 : π / 2 < θ) (hθπ : θ < π) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ).ne'

theorem one_add_cos_ne_zero_of_obtuse (hθ1 : π / 2 < θ) (hθπ : θ < π) : 1 + cos θ ≠ 0 := by
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hθπ
  rw [cos_pi] at this; linarith

/-- `B_z = c A_z + s (z − q) · v_α`. -/
theorem wallBz_eq_al (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallBz θ K z t = cos θ * wallAz θ K z t + sin θ * ⟪z - innerC θ K t, v (al θ t)⟫ := by
  unfold wallBz wallAz
  rw [u_be_eq, inner_add_right, inner_smul_right, inner_smul_right]

/-- `A_z = c B_z − s (z − q) · v_β`. -/
theorem wallAz_eq_be (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallAz θ K z t = cos θ * wallBz θ K z t - sin θ * ⟪z - innerC θ K t, v (be t)⟫ := by
  have hal : al θ t = be t + -θ := by unfold be al; ring
  unfold wallBz wallAz
  rw [hal, u_add59, cos_neg, sin_neg, inner_add_right, inner_smul_right, inner_smul_right]
  ring

theorem wallAz_eq (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallAz θ K z t = ⟪z, u (al θ t)⟫ - supportFn K (al θ t) + 1 := by
  unfold wallAz
  rw [inner_sub_left, inner_innerC_u_al (sin_ne_zero_of_obtuse hθ1 hθπ)
    (one_add_cos_ne_zero_of_obtuse hθ1 hθπ)]
  ring

theorem wallBz_eq (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    wallBz θ K z t = ⟪z, u (be t)⟫ - supportFn K (be t) + 1 := by
  unfold wallBz
  rw [inner_sub_left, inner_innerC_u_be (sin_ne_zero_of_obtuse hθ1 hθπ)
    (one_add_cos_ne_zero_of_obtuse hθ1 hθπ)]
  ring

theorem continuous_wallAz (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K)
    (hne : K.Nonempty) (z : ℝ²) : Continuous (wallAz θ K z) := by
  have : wallAz θ K z = fun t => ⟪z, u (al θ t)⟫ - supportFn K (al θ t) + 1 :=
    funext (wallAz_eq hθ1 hθπ K z)
  rw [this]
  have hal : Continuous (al θ) := by unfold al; fun_prop
  exact (((continuous_inner_u_comp z).comp hal).sub
    ((continuous_supportFn hK hne).comp hal)).add continuous_const
where
  continuous_inner_u_comp (z : ℝ²) : Continuous fun s : ℝ => ⟪z, u s⟫ :=
    continuous_iff_continuousAt.2 fun s => (hasDerivAt_inner_u z s).continuousAt

theorem continuous_wallBz (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K)
    (hne : K.Nonempty) (z : ℝ²) : Continuous (wallBz θ K z) := by
  have : wallBz θ K z = fun t => ⟪z, u (be t)⟫ - supportFn K (be t) + 1 :=
    funext (wallBz_eq hθ1 hθπ K z)
  rw [this]
  have hbe : Continuous be := by unfold be; fun_prop
  exact (((continuous_wallAz.continuous_inner_u_comp z).comp hbe).sub
    ((continuous_supportFn hK hne).comp hbe)).add continuous_const

/-- (19.7), left derivative: `A_z' = sF + (B_z − cA_z)/s`. -/
theorem hasDerivWithinAt_wallAz_Iio (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K)
    (hne : K.Nonempty) (z : ℝ²) (t : ℝ) :
    HasDerivWithinAt (wallAz θ K z)
      (sin θ * armF θ K t + (wallBz θ K z t - cos θ * wallAz θ K z t) / sin θ) (Iio t) t := by
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have heq : wallAz θ K z = fun t => ⟪z, u (al θ t)⟫ - supportFn K (al θ t) + 1 :=
    funext (wallAz_eq hθ1 hθπ K z)
  have hal : HasDerivAt (al θ) 1 t := by
    unfold al; simpa using (hasDerivAt_id t).add_const (π / 2 - θ)
  have h1 : HasDerivAt (fun t => ⟪z, u (al θ t)⟫) (⟪z, v (al θ t)⟫ * 1) t :=
    (hasDerivAt_inner_u z (al θ t)).comp t hal
  have h2 : HasDerivWithinAt (fun t => supportFn K (al θ t)) (edgeMin K (al θ t) * 1)
      (Iio t) t :=
    (hasDerivWithinAt_supportFn_Iio hK hne (al θ t)).comp t hal.hasDerivWithinAt
      (fun w hw => by simp only [mem_Iio] at hw ⊢; unfold al; linarith)
  have h3 := (h1.hasDerivWithinAt.sub h2).add_const 1
  rw [heq]
  refine h3.congr_deriv ?_
  have hB := wallBz_eq_al θ K z t
  unfold armF
  rw [inner_sub_left] at hB
  field_simp
  rw [hB, wallAz_eq hθ1 hθπ]
  ring

/-- (19.7), right derivative: `B_z' = (cB_z − A_z)/s − sG`. -/
theorem hasDerivWithinAt_wallBz_Ioi (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K)
    (hne : K.Nonempty) (z : ℝ²) (t : ℝ) :
    HasDerivWithinAt (wallBz θ K z)
      ((cos θ * wallBz θ K z t - wallAz θ K z t) / sin θ - sin θ * armG θ K t) (Ioi t) t := by
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have heq : wallBz θ K z = fun t => ⟪z, u (be t)⟫ - supportFn K (be t) + 1 :=
    funext (wallBz_eq hθ1 hθπ K z)
  have hbe : HasDerivAt be 1 t := by
    unfold be; simpa using (hasDerivAt_id t).add_const (π / 2)
  have h1 : HasDerivAt (fun t => ⟪z, u (be t)⟫) (⟪z, v (be t)⟫ * 1) t :=
    (hasDerivAt_inner_u z (be t)).comp t hbe
  have h2 : HasDerivWithinAt (fun t => supportFn K (be t)) (edgeMax K (be t) * 1)
      (Ioi t) t :=
    (hasDerivWithinAt_supportFn_Ioi hK hne (be t)).comp t hbe.hasDerivWithinAt
      (fun w hw => by simp only [mem_Ioi] at hw ⊢; unfold be; linarith)
  have h3 := (h1.hasDerivWithinAt.sub h2).add_const 1
  rw [heq]
  refine h3.congr_deriv ?_
  have hA := wallAz_eq_be θ K z t
  unfold armG
  rw [inner_sub_left] at hA
  field_simp
  rw [hA, wallBz_eq hθ1 hθπ]
  ring

/-- `z ∈ W(t)` iff `A_z(t) < 0` and `B_z(t) < 0`. -/
theorem mem_wedgeS_iff (hθ1 : π / 2 < θ) (hθπ : θ < π) (K : Set ℝ²) (z : ℝ²) (t : ℝ) :
    z ∈ wedgeS θ K t ↔ wallAz θ K z t < 0 ∧ wallBz θ K z t < 0 := by
  unfold wedgeS
  simp only [mem_inter_iff, hpLt, mem_ofPred_eq]
  rw [wallAz_eq hθ1 hθπ, wallBz_eq hθ1 hθπ]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem not_both_neg_of_not_mem_niche (hθ1 : π / 2 < θ) (hθπ : θ < π) {z : ℝ²}
    (hz : z ∉ nicheI θ K) {t : ℝ} (ht : t ∈ Icc 0 θ) :
    ¬ (wallAz θ K z t < 0 ∧ wallBz θ K z t < 0) := by
  rw [← mem_wedgeS_iff hθ1 hθπ]
  intro h
  exact hz (mem_biUnion ht h)

/-! ## Lemma 19.5.4 (a) -/

/-- **Lemma 19.5.4 (a)**: if `z ∉ N(K)`, `r ∈ [0, θ]`, `F ≥ 0` on `[r, θ]` and `A_z(r) ≥ 0`,
then `A_z ≥ 0` on `[r, θ]`. -/
theorem lem1954a_al (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K) (hne : K.Nonempty)
    {z : ℝ²} (hz : z ∉ nicheI θ K) {r : ℝ} (hr0 : 0 ≤ r)
    (hF : ∀ t ∈ Icc r θ, 0 ≤ armF θ K t) (hA : 0 ≤ wallAz θ K z r) :
    ∀ t ∈ Icc r θ, 0 ≤ wallAz θ K z t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hcA := continuous_wallAz hθ1 hθπ hK hne z
  intro t1 ht1
  by_contra hneg
  push Not at hneg
  -- the last time `t0 ≤ t1` with `A_z ≥ 0`
  set S := {t | t ∈ Icc r t1 ∧ 0 ≤ wallAz θ K z t} with hS
  have hSc : IsClosed S := by
    have : S = Icc r t1 ∩ wallAz θ K z ⁻¹' Ici 0 := by ext; simp [hS]
    rw [this]; exact isClosed_Icc.inter (isClosed_Ici.preimage hcA)
  have hSne : S.Nonempty := ⟨r, ⟨le_rfl, ht1.1⟩, hA⟩
  have hSb : BddAbove S := ⟨t1, fun x hx => hx.1.2⟩
  have ht0 : sSup S ∈ S := hSc.csSup_mem hSne hSb
  set t0 := sSup S
  have ht01 : t0 < t1 := by
    rcases lt_or_eq_of_le ht0.1.2 with h | h
    · exact h
    · exact absurd (h ▸ ht0.2) (not_le.2 hneg)
  have hnegI : ∀ x ∈ Ioc t0 t1, wallAz θ K z x < 0 := by
    intro x hx
    by_contra h
    push Not at h
    have : x ≤ t0 := le_csSup hSb ⟨⟨by linarith [ht0.1.1, hx.1], hx.2⟩, h⟩
    linarith [hx.1]
  -- `g = e^{ct/s} A_z` does not decrease on `[t0, t1]`
  set g : ℝ → ℝ := fun x => Real.exp (cos θ / sin θ * x) * wallAz θ K z x with hg
  have hgc : ContinuousOn g (Icc t0 t1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcA).continuousOn
  have hgd : ∀ x ∈ Ioc t0 t1, HasDerivWithinAt g
      (Real.exp (cos θ / sin θ * x) * (sin θ * armF θ K x + wallBz θ K z x / sin θ))
      (Iio x) x := by
    intro x _
    have he : HasDerivAt (fun x => Real.exp (cos θ / sin θ * x))
        (Real.exp (cos θ / sin θ * x) * (cos θ / sin θ)) x := by
      have := ((hasDerivAt_id x).const_mul (cos θ / sin θ)).exp
      simpa using this
    have h2 := he.hasDerivWithinAt.mul (hasDerivWithinAt_wallAz_Iio hθ1 hθπ hK hne z x)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hgpos : ∀ x ∈ Ioc t0 t1,
      0 ≤ Real.exp (cos θ / sin θ * x) * (sin θ * armF θ K x + wallBz θ K z x / sin θ) := by
    intro x hx
    have hxI : x ∈ Icc 0 θ := ⟨by linarith [ht0.1.1, hx.1], by linarith [hx.2, ht1.2]⟩
    have hB : 0 ≤ wallBz θ K z x := by
      by_contra h
      push Not at h
      exact not_both_neg_of_not_mem_niche hθ1 hθπ hz hxI ⟨hnegI x hx, h⟩
    have hFx := hF x ⟨by linarith [ht0.1.1, hx.1], by linarith [hx.2, ht1.2]⟩
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (mul_nonneg hs.le hFx) (div_nonneg hB hs.le))
  have hle := le_of_hasDerivWithinAt_Iio_nonneg ht01.le hgc hgd hgpos
  have h0 : 0 ≤ g t0 := mul_nonneg (Real.exp_pos _).le ht0.2
  have h1 : g t1 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
  linarith

/-- **Lemma 19.5.4 (a)**, mirror: if `z ∉ N(K)`, `r ∈ [0, θ]`, `G ≥ 0` on `[0, r]` and
`B_z(r) ≥ 0`, then `B_z ≥ 0` on `[0, r]`. -/
theorem lem1954a_be (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsCompact K) (hne : K.Nonempty)
    {z : ℝ²} (hz : z ∉ nicheI θ K) {r : ℝ} (hrθ : r ≤ θ)
    (hG : ∀ t ∈ Icc 0 r, 0 ≤ armG θ K t) (hB : 0 ≤ wallBz θ K z r) :
    ∀ t ∈ Icc 0 r, 0 ≤ wallBz θ K z t := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hθπ
  have hcB := continuous_wallBz hθ1 hθπ hK hne z
  intro t1 ht1
  by_contra hneg
  push Not at hneg
  -- the first time `t0 ≥ t1` with `B_z ≥ 0`
  set S := {t | t ∈ Icc t1 r ∧ 0 ≤ wallBz θ K z t} with hS
  have hSc : IsClosed S := by
    have : S = Icc t1 r ∩ wallBz θ K z ⁻¹' Ici 0 := by ext; simp [hS]
    rw [this]; exact isClosed_Icc.inter (isClosed_Ici.preimage hcB)
  have hSne : S.Nonempty := ⟨r, ⟨ht1.2, le_rfl⟩, hB⟩
  have hSb : BddBelow S := ⟨t1, fun x hx => hx.1.1⟩
  have ht0 : sInf S ∈ S := hSc.csInf_mem hSne hSb
  set t0 := sInf S
  have ht01 : t1 < t0 := by
    rcases lt_or_eq_of_le ht0.1.1 with h | h
    · exact h
    · exact absurd (h ▸ ht0.2) (not_le.2 hneg)
  have hnegI : ∀ x ∈ Ico t1 t0, wallBz θ K z x < 0 := by
    intro x hx
    by_contra h
    push Not at h
    have : t0 ≤ x := csInf_le hSb ⟨⟨hx.1, by linarith [ht0.1.2, hx.2]⟩, h⟩
    linarith [hx.2]
  -- `g = e^{−ct/s} B_z` does not increase on `[t1, t0]`
  set g : ℝ → ℝ := fun x => Real.exp (-(cos θ / sin θ) * x) * wallBz θ K z x with hg
  have hgc : ContinuousOn g (Icc t1 t0) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hcB).continuousOn
  have hgd : ∀ x ∈ Ico t1 t0, HasDerivWithinAt g
      (Real.exp (-(cos θ / sin θ) * x) * (-(wallAz θ K z x) / sin θ - sin θ * armG θ K x))
      (Ioi x) x := by
    intro x _
    have he : HasDerivAt (fun x => Real.exp (-(cos θ / sin θ) * x))
        (Real.exp (-(cos θ / sin θ) * x) * (-(cos θ / sin θ))) x := by
      have := ((hasDerivAt_id x).const_mul (-(cos θ / sin θ))).exp
      simpa using this
    have h2 := he.hasDerivWithinAt.mul (hasDerivWithinAt_wallBz_Ioi hθ1 hθπ hK hne z x)
    refine h2.congr_deriv ?_
    field_simp
    ring
  have hgneg : ∀ x ∈ Ico t1 t0,
      Real.exp (-(cos θ / sin θ) * x) * (-(wallAz θ K z x) / sin θ - sin θ * armG θ K x) ≤ 0 := by
    intro x hx
    have hxI : x ∈ Icc 0 θ := ⟨by linarith [ht1.1, hx.1], by linarith [hx.2, ht0.1.2]⟩
    have hA : 0 ≤ wallAz θ K z x := by
      by_contra h
      push Not at h
      exact not_both_neg_of_not_mem_niche hθ1 hθπ hz hxI ⟨h, hnegI x hx⟩
    have hGx := hG x ⟨by linarith [ht1.1, hx.1], by linarith [hx.2, ht0.1.2]⟩
    have : -(wallAz θ K z x) / sin θ - sin θ * armG θ K x ≤ 0 := by
      have := div_nonneg hA hs.le
      have := mul_nonneg hs.le hGx
      rw [neg_div]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le this
  have hle := le_of_hasDerivWithinAt_Ioi_nonpos ht01.le hgc hgd hgneg
  have h0 : 0 ≤ g t0 := mul_nonneg (Real.exp_pos _).le ht0.2
  have h1 : g t1 < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
  linarith

end AngledSofa.Obtuse.PatternI
