import SofaProof.Obtuse.PatternI.S1957Arms
import SofaProof.Obtuse.PatternI.S1959Walls
import SofaProof.Obtuse.PatternI.C2076ArmsMain

/-!
# Proposition 19.5.7: the Duhamel formulas for the walls

For a regular cap and a fixed point `z`, the walls `A_z` and `B_z` are `C¹` on `(0, θ)`, with
(19.7) `A_z' = sF + (B_z − cA_z)/s` and `B_z' = (cB_z − A_z)/s − sG`. Together with the
kinematics (19.5) (`C2076.kin195`) this gives `A_z'' + A_z = 1 − ρ_α` and
`B_z'' + B_z = 1 − ρ_β` in the absolutely continuous sense. Solving, as in the proof of
Proposition 19.5.7, with `h = t − r`:

* `duhamelA`: `−A_{q(t)}(r) = sF(t) sin h − ∫_r^t (1 − ρ_α(τ)) sin(τ − r) dτ`;
* `duhamelB`: `−B_{q(r)}(t) = sG(r) sin h − ∫_r^t (1 − ρ_β(τ)) sin(t − τ) dτ`;
* `expF`: `sF(t) = e^{−λh} sF(r) + ∫_r^t e^{−λ(t−τ)} (1 + G − ρ_α)(τ) dτ`;
* `expG`: `sG(r) = e^{−λh} sG(t) + ∫_r^t e^{−λ(τ−r)} (1 + F − ρ_β)(τ) dτ`,

where `λ = |c|/s`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.S1957

open Real Set MeasureTheory Filter Topology Sofa AngledSofa.Acute AngledSofa.Obtuse
open AngledSofa.Obtuse.PatternI.P2086 (ac_congr ac_exp_mul ac_of_contDiff hasDerivAt_exp_mul)
open scoped RealInnerProductSpace Interval

/-! ## One-sided derivatives and integrals -/

/-- A continuous function with a continuous left derivative is the integral of it. -/
theorem eq_add_integral_of_left {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (g x) (Iio x) x)
    (hg : ContinuousOn g (Icc a b)) : ∀ y ∈ Icc a b, f y = f a + ∫ x in a..y, g x := by
  intro y hy
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
  have hmaps : MapsTo (fun x : ℝ => -x) (Icc (-y) (-a)) (Icc a y) :=
    fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hc : ContinuousOn (fun x => f (-x)) (Icc (-y) (-a)) :=
    (hf.mono hsub).comp continuousOn_neg hmaps
  have hd' : ∀ x ∈ Ioo (-y) (-a), HasDerivWithinAt (fun x => f (-x)) (-g (-x)) (Ioi x) x := by
    intro x hx
    have h1 := hd (-x) ⟨by linarith [hx.2], by linarith [hx.1, hy.2]⟩
    have h2 : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi x) x := (hasDerivAt_neg x).hasDerivWithinAt
    have := h1.comp x h2 (fun w hw => by simp only [mem_Ioi, mem_Iio] at hw ⊢; linarith)
    exact this.congr_deriv (by ring)
  have hgi : IntervalIntegrable (fun x => -g (-x)) volume (-y) (-a) :=
    ((hg.mono hsub).comp continuousOn_neg hmaps).neg.intervalIntegrable_of_Icc (by linarith [hy.1])
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith [hy.1]) hc hd' hgi
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun x => g x)] at key
  simp only [neg_neg] at key
  linarith

/-- A continuous function with a continuous right derivative is the integral of it. -/
theorem eq_add_integral_of_right {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt f (g x) (Ioi x) x)
    (hg : ContinuousOn g (Icc a b)) : ∀ y ∈ Icc a b, f y = f a + ∫ x in a..y, g x := by
  intro y hy
  have hsub : Icc a y ⊆ Icc a b := Icc_subset_Icc le_rfl hy.2
  have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hy.1 (hf.mono hsub)
    (fun x hx => hd x ⟨hx.1, hx.2.trans_le hy.2⟩) ((hg.mono hsub).intervalIntegrable_of_Icc hy.1)
  linarith

/-- The integral of a continuous function is absolutely continuous and differentiable inside. -/
theorem ac_of_eq_integral {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (he : ∀ y ∈ Icc a b, f y = f a + ∫ x in a..y, g x) :
    AbsolutelyContinuousOnInterval f a b ∧ ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := by
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  constructor
  · have h1 := hgi.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
    have h2 := (ac_of_contDiff (a := a) (b := b) (contDiff_const (c := f a))).fun_add h1
    refine ac_congr h2 fun y hy => ?_
    rw [uIcc_of_le hab] at hy
    exact (he y hy).symm
  · intro x hx
    have hgx : ContinuousAt g x := hg.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hmeas : StronglyMeasurableAtFilter g (𝓝 x) :=
      (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hI := intervalIntegral.integral_hasDerivAt_right
      (hgi.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hx.1.le]
                        exact Icc_subset_Icc le_rfl hx.2.le)) hmeas hgx
    refine (hI.const_add (f a)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact he y (Ioo_subset_Icc_self hy)

/-! ## The kinematics in absolutely continuous form -/

variable {θ : ℝ} {K : Set ℝ²}

/-- The right-hand side of (19.5) for `F`: `F' = (1 + G + cF − ρ_α)/s`. -/
def fF (θ : ℝ) (K : Set ℝ²) (x : ℝ) : ℝ :=
  (1 + armG θ K x + cos θ * armF θ K x - rhoAl θ K x) / sin θ

/-- The right-hand side of (19.5) for `G`: `G' = (−1 − F − cG + ρ_β)/s`. -/
def fG (θ : ℝ) (K : Set ℝ²) (x : ℝ) : ℝ :=
  (-1 - armF θ K x - cos θ * armG θ K x + rhoBe K x) / sin θ

theorem intervalIntegrable_fF (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    IntervalIntegrable (fF θ K) volume 0 θ := by
  obtain ⟨hFc, hGc, hρa, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have h1 : IntervalIntegrable (fun x => 1 + armG θ K x + cos θ * armF θ K x) volume 0 θ :=
    (continuousOn_const.add hGc |>.add (continuousOn_const.mul hFc)).intervalIntegrable_of_Icc
      (by linarith [pi_pos])
  exact (h1.sub hρa).div_const _

theorem intervalIntegrable_fG (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    IntervalIntegrable (fG θ K) volume 0 θ := by
  obtain ⟨hFc, hGc, -, hρb, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have h1 : IntervalIntegrable (fun x => -1 - armF θ K x - cos θ * armG θ K x) volume 0 θ :=
    (continuousOn_const.sub hFc |>.sub (continuousOn_const.mul hGc)).intervalIntegrable_of_Icc
      (by linarith [pi_pos])
  exact (h1.add hρb).div_const _

/-- An integral representation gives absolute continuity and an a.e. derivative. -/
theorem ac_ae_of_integral {f g : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hgi : IntervalIntegrable g volume 0 b) (he : ∀ y ∈ Icc 0 b, f y = f 0 + ∫ x in (0 : ℝ)..y, g x) :
    AbsolutelyContinuousOnInterval f 0 b ∧ ∀ᵐ x, x ∈ Ioo 0 b → HasDerivAt f (g x) x := by
  constructor
  · have h1 := hgi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
    have h2 := (ac_of_contDiff (a := 0) (b := b) (contDiff_const (c := f 0))).fun_add h1
    refine ac_congr h2 fun y hy => ?_
    rw [uIcc_of_le hb] at hy
    exact (he y hy).symm
  · filter_upwards [hgi.ae_hasDerivAt_integral] with x hx hxI
    have hxI' : x ∈ uIcc 0 b := by rw [uIcc_of_le hb]; exact Ioo_subset_Icc_self hxI
    have hI := hx hxI' 0 left_mem_uIcc
    refine (hI.const_add (f 0)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hxI] with y hy
    exact he y (Ioo_subset_Icc_self hy)

theorem kinF (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    AbsolutelyContinuousOnInterval (armF θ K) 0 θ ∧
      ∀ᵐ x, x ∈ Ioo 0 θ → HasDerivAt (armF θ K) (fF θ K x) x := by
  obtain ⟨-, -, -, -, hFeq, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  exact ac_ae_of_integral (by linarith [pi_pos]) (intervalIntegrable_fF hθ1 hθπ hK) hFeq

theorem kinG (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) :
    AbsolutelyContinuousOnInterval (armG θ K) 0 θ ∧
      ∀ᵐ x, x ∈ Ioo 0 θ → HasDerivAt (armG θ K) (fG θ K x) x := by
  obtain ⟨-, -, -, -, -, hGeq⟩ := C2076.kin195 θ hθ1 hθπ K hK
  exact ac_ae_of_integral (by linarith [pi_pos]) (intervalIntegrable_fG hθ1 hθπ hK) hGeq

/-! ## The walls are `C¹` -/

/-- The derivative (19.7) of `A_z`. -/
def gA (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (x : ℝ) : ℝ :=
  sin θ * armF θ K x + (wallBz θ K z x - cos θ * wallAz θ K z x) / sin θ

/-- The derivative (19.7) of `B_z`. -/
def gB (θ : ℝ) (K : Set ℝ²) (z : ℝ²) (x : ℝ) : ℝ :=
  (cos θ * wallBz θ K z x - wallAz θ K z x) / sin θ - sin θ * armG θ K x

theorem wallAz_C1 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) (z : ℝ²) :
    AbsolutelyContinuousOnInterval (wallAz θ K z) 0 θ ∧
      ∀ x ∈ Ioo 0 θ, HasDerivAt (wallAz θ K z) (gA θ K z x) x := by
  have hC := hK.isCap
  obtain ⟨hFc, -, -, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have hA := continuous_wallAz hθ1 hθπ hC.isCompact hC.nonempty z
  have hB := continuous_wallBz hθ1 hθπ hC.isCompact hC.nonempty z
  have hg : ContinuousOn (gA θ K z) (Icc 0 θ) := by
    unfold gA
    exact (continuousOn_const.mul hFc).add
      ((hB.continuousOn.sub (continuousOn_const.mul hA.continuousOn)).div_const _)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  exact ac_of_eq_integral hθ0 hg (eq_add_integral_of_left hA.continuousOn
    (fun x _ => hasDerivWithinAt_wallAz_Iio hθ1 hθπ hC.isCompact hC.nonempty z x) hg)

theorem wallBz_C1 (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) (z : ℝ²) :
    AbsolutelyContinuousOnInterval (wallBz θ K z) 0 θ ∧
      ∀ x ∈ Ioo 0 θ, HasDerivAt (wallBz θ K z) (gB θ K z x) x := by
  have hC := hK.isCap
  obtain ⟨-, hGc, -, -, -, -⟩ := C2076.kin195 θ hθ1 hθπ K hK
  have hA := continuous_wallAz hθ1 hθπ hC.isCompact hC.nonempty z
  have hB := continuous_wallBz hθ1 hθπ hC.isCompact hC.nonempty z
  have hg : ContinuousOn (gB θ K z) (Icc 0 θ) := by
    unfold gB
    exact ((continuousOn_const.mul hB.continuousOn).sub hA.continuousOn).div_const _ |>.sub
      (continuousOn_const.mul hGc)
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  exact ac_of_eq_integral hθ0 hg (eq_add_integral_of_right hB.continuousOn
    (fun x _ => hasDerivWithinAt_wallBz_Ioi hθ1 hθπ hC.isCompact hC.nonempty z x) hg)


lemma wallAz_self (θ : ℝ) (K : Set ℝ²) (t : ℝ) : wallAz θ K (innerC θ K t) t = 0 := by
  simp [wallAz]

lemma wallBz_self (θ : ℝ) (K : Set ℝ²) (t : ℝ) : wallBz θ K (innerC θ K t) t = 0 := by
  simp [wallBz]

lemma ae_ne_pt (a : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ a := by
  simp [ae_iff, measure_singleton]

/-! ## The Duhamel formulas -/

/-- **Proposition 19.5.7**, the wall formula: "Solve (19.7) for `A_{q(t)}` backward from its
zero at `t` with derivative `sF(t)`": `−A_{q(t)}(r) = sF(t) sin h − ∫₀ʰ (1 − ρ_α(r + x)) sin x dx`
(here written with `τ = r + x`). -/
theorem duhamelA (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) :
    -wallAz θ K (innerC θ K t) r =
      sin θ * armF θ K t * sin (t - r) - ∫ τ in r..t, (1 - rhoAl θ K τ) * sin (τ - r) := by
  set z := innerC θ K t with hz
  obtain ⟨acA, dA⟩ := wallAz_C1 hθ1 hθπ hK z
  obtain ⟨acB, dB⟩ := wallBz_C1 hθ1 hθπ hK z
  obtain ⟨acF, dF⟩ := kinF hθ1 hθπ hK
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hsub : uIcc r t ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht
  set Φ : ℝ → ℝ := fun τ => (sin θ * armF θ K τ +
      (sin θ)⁻¹ * (wallBz θ K z τ - cos θ * wallAz θ K z τ)) * sin (τ - r) -
      wallAz θ K z τ * cos (τ - r) with hΦdef
  have aS : AbsolutelyContinuousOnInterval (fun τ => sin (τ - r)) r t :=
    ac_of_contDiff (by fun_prop)
  have aC : AbsolutelyContinuousOnInterval (fun τ => cos (τ - r)) r t :=
    ac_of_contDiff (by fun_prop)
  have acΦ : AbsolutelyContinuousOnInterval Φ r t :=
    ((((acF.mono hsub).const_mul (sin θ)).fun_add
      (((acB.mono hsub).fun_sub ((acA.mono hsub).const_mul (cos θ))).const_mul (sin θ)⁻¹)).fun_mul
      aS).fun_sub ((acA.mono hsub).fun_mul aC)
  have hder : ∀ᵐ x, x ∈ Ι r t → deriv Φ x = (1 - rhoAl θ K x) * sin (x - r) := by
    filter_upwards [dF, ae_ne_pt t] with x hx hxt hxI
    rw [uIoc_of_le hrt] at hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], lt_of_le_of_ne (hxI.2.trans ht) (by
      intro h; apply hxt; linarith [hxI.2])⟩
    have hxt' : x < t := lt_of_le_of_ne hxI.2 hxt
    have hF := hx hx0
    have hA := dA x hx0
    have hB := dB x hx0
    have hS : HasDerivAt (fun τ => sin (τ - r)) (cos (x - r)) x := by
      simpa using ((hasDerivAt_id x).sub_const r).sin
    have hCo : HasDerivAt (fun τ => cos (τ - r)) (-sin (x - r)) x := by
      simpa using ((hasDerivAt_id x).sub_const r).cos
    have hΦ := (((hF.const_mul (sin θ)).add ((hB.sub (hA.const_mul (cos θ))).const_mul
      (sin θ)⁻¹)).mul hS).sub (hA.mul hCo)
    rw [show deriv Φ x = _ from hΦ.deriv]
    simp only [Pi.add_apply, Pi.sub_apply]
    unfold gA gB fF
    field_simp
    linear_combination (sin (x - r) * wallAz θ K z x) * sin_sq_add_cos_sq θ
  have hI := acΦ.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder] at hI
  have hΦt : Φ t = sin θ * armF θ K t * sin (t - r) := by
    simp only [hΦdef, hz, wallAz_self, wallBz_self]; ring
  have hΦr : Φ r = -wallAz θ K z r := by
    simp only [hΦdef, sub_self, sin_zero, cos_zero]; ring
  rw [hΦt, hΦr] at hI
  linarith


/-- **Proposition 19.5.7**, the wall formula for `B` (reflection and time reversal):
`−B_{q(r)}(t) = sG(r) sin h − ∫_r^t (1 − ρ_β(τ)) sin(t − τ) dτ`. -/
theorem duhamelB (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) :
    -wallBz θ K (innerC θ K r) t =
      sin θ * armG θ K r * sin (t - r) - ∫ τ in r..t, (1 - rhoBe K τ) * sin (t - τ) := by
  set z := innerC θ K r with hz
  obtain ⟨acA, dA⟩ := wallAz_C1 hθ1 hθπ hK z
  obtain ⟨acB, dB⟩ := wallBz_C1 hθ1 hθπ hK z
  obtain ⟨acG, dG⟩ := kinG hθ1 hθπ hK
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hsub : uIcc r t ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht
  set Ψ : ℝ → ℝ := fun τ => ((sin θ)⁻¹ * (cos θ * wallBz θ K z τ - wallAz θ K z τ) -
      sin θ * armG θ K τ) * sin (t - τ) + wallBz θ K z τ * cos (t - τ) with hΨdef
  have aS : AbsolutelyContinuousOnInterval (fun τ => sin (t - τ)) r t :=
    ac_of_contDiff (by fun_prop)
  have aC : AbsolutelyContinuousOnInterval (fun τ => cos (t - τ)) r t :=
    ac_of_contDiff (by fun_prop)
  have acΨ : AbsolutelyContinuousOnInterval Ψ r t :=
    (((((acB.mono hsub).const_mul (cos θ)).fun_sub (acA.mono hsub)).const_mul (sin θ)⁻¹).fun_sub
      ((acG.mono hsub).const_mul (sin θ)) |>.fun_mul aS).fun_add ((acB.mono hsub).fun_mul aC)
  have hder : ∀ᵐ x, x ∈ Ι r t → deriv Ψ x = (1 - rhoBe K x) * sin (t - x) := by
    filter_upwards [dG, ae_ne_pt t] with x hx hxt hxI
    rw [uIoc_of_le hrt] at hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], lt_of_le_of_ne (hxI.2.trans ht) (by
      intro h; apply hxt; linarith [hxI.2])⟩
    have hG := hx hx0
    have hA := dA x hx0
    have hB := dB x hx0
    have hS : HasDerivAt (fun τ => sin (t - τ)) (-cos (t - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub t).sin
    have hCo : HasDerivAt (fun τ => cos (t - τ)) (sin (t - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub t).cos
    have hΨ := (((((hB.const_mul (cos θ)).sub hA).const_mul (sin θ)⁻¹).sub
      (hG.const_mul (sin θ))).mul hS).add (hB.mul hCo)
    rw [show deriv Ψ x = _ from hΨ.deriv]
    simp only [Pi.sub_apply]
    unfold gA gB fG
    field_simp
    linear_combination (sin (t - x) * wallBz θ K z x) * sin_sq_add_cos_sq θ
  have hI := acΨ.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder] at hI
  have hΨt : Ψ t = wallBz θ K z t := by
    simp only [hΨdef, sub_self, sin_zero, cos_zero]; ring
  have hΨr : Ψ r = -(sin θ * armG θ K r * sin (t - r)) := by
    simp only [hΨdef, hz, wallAz_self, wallBz_self]; ring
  rw [hΨt, hΨr] at hI
  linarith

/-- `λ = |c|/s = −c/s`. -/
def lam (θ : ℝ) : ℝ := -cos θ / sin θ

/-- The forward solution of (19.5) for `F`: `sF(t) = e^{−λh} sF(r) + ∫_r^t e^{−λ(t−τ)}
(1 + G − ρ_α)(τ) dτ`. -/
theorem expF (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) :
    sin θ * armF θ K t = exp (-lam θ * (t - r)) * (sin θ * armF θ K r) +
      ∫ τ in r..t, exp (-lam θ * (t - τ)) * (1 + armG θ K τ - rhoAl θ K τ) := by
  obtain ⟨acF, dF⟩ := kinF hθ1 hθπ hK
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hsub : uIcc r t ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht
  have ack := ac_exp_mul (acF.mono hsub) (lam θ)
  have hder : ∀ᵐ x, x ∈ Ι r t → deriv (fun τ => exp (lam θ * τ) * armF θ K τ) x =
      exp (lam θ * x) * ((1 + armG θ K x - rhoAl θ K x) / sin θ) := by
    filter_upwards [dF, ae_ne_pt t] with x hx hxt hxI
    rw [uIoc_of_le hrt] at hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], lt_of_le_of_ne (hxI.2.trans ht) (by
      intro h; apply hxt; linarith [hxI.2])⟩
    rw [(hasDerivAt_exp_mul (hx hx0) (lam θ)).deriv]
    unfold lam fF
    field_simp
    ring
  have hI := ack.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder] at hI
  have hcongr : (∫ τ in r..t, exp (-lam θ * (t - τ)) * (1 + armG θ K τ - rhoAl θ K τ)) =
      ∫ τ in r..t, (sin θ * exp (-lam θ * t)) *
        (exp (lam θ * τ) * ((1 + armG θ K τ - rhoAl θ K τ) / sin θ)) := by
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have : exp (-lam θ * (t - τ)) = exp (-lam θ * t) * exp (lam θ * τ) := by
      rw [← exp_add]; ring_nf
    rw [this]; field_simp
  rw [hcongr, intervalIntegral.integral_const_mul, hI]
  have e1 : exp (-lam θ * (t - r)) = exp (-lam θ * t) * exp (lam θ * r) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (-lam θ * t) * exp (lam θ * t) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [e1]
  linear_combination (-(sin θ * armF θ K t)) * e2

/-- The backward solution of (19.5) for `G`: `sG(r) = e^{−λh} sG(t) + ∫_r^t e^{−λ(τ−r)}
(1 + F − ρ_β)(τ) dτ`. -/
theorem expG (hθ1 : π / 2 < θ) (hθπ : θ < π) (hK : IsRegularCapI θ K) {r t : ℝ}
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ θ) :
    sin θ * armG θ K r = exp (-lam θ * (t - r)) * (sin θ * armG θ K t) +
      ∫ τ in r..t, exp (-lam θ * (τ - r)) * (1 + armF θ K τ - rhoBe K τ) := by
  obtain ⟨acG, dG⟩ := kinG hθ1 hθπ hK
  have hs := sin_ne_zero_of_obtuse hθ1 hθπ
  have hsub : uIcc r t ⊆ uIcc 0 θ := by
    rw [uIcc_of_le hrt, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hr ht
  have ack := ac_exp_mul (acG.mono hsub) (-lam θ)
  have hder : ∀ᵐ x, x ∈ Ι r t → deriv (fun τ => exp (-lam θ * τ) * armG θ K τ) x =
      -(exp (-lam θ * x) * ((1 + armF θ K x - rhoBe K x) / sin θ)) := by
    filter_upwards [dG, ae_ne_pt t] with x hx hxt hxI
    rw [uIoc_of_le hrt] at hxI
    have hx0 : x ∈ Ioo 0 θ := ⟨by linarith [hxI.1], lt_of_le_of_ne (hxI.2.trans ht) (by
      intro h; apply hxt; linarith [hxI.2])⟩
    rw [(hasDerivAt_exp_mul (hx hx0) (-lam θ)).deriv]
    unfold lam fG
    field_simp
    ring
  have hI := ack.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae hder, intervalIntegral.integral_neg] at hI
  have hcongr : (∫ τ in r..t, exp (-lam θ * (τ - r)) * (1 + armF θ K τ - rhoBe K τ)) =
      ∫ τ in r..t, (sin θ * exp (lam θ * r)) *
        (exp (-lam θ * τ) * ((1 + armF θ K τ - rhoBe K τ) / sin θ)) := by
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have : exp (-lam θ * (τ - r)) = exp (lam θ * r) * exp (-lam θ * τ) := by
      rw [← exp_add]; ring_nf
    rw [this]; field_simp
  rw [hcongr, intervalIntegral.integral_const_mul]
  have e1 : exp (-lam θ * (t - r)) = exp (lam θ * r) * exp (-lam θ * t) := by
    rw [← exp_add]; ring_nf
  have e2 : exp (lam θ * r) * exp (-lam θ * r) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [e1]
  linear_combination (sin θ * exp (lam θ * r)) * hI - (sin θ * armG θ K r) * e2

end AngledSofa.Obtuse.PatternI.S1957
