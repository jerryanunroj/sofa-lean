import SofaProof.Obtuse.PatternI.R2093Defs

/-!
# Lemma 20.9.3: the local steps

These are the steps of the printed proof of Lemma 20.9.3 that do not depend on the shape of
`G_θ`.

## Main statements

* `WedgePair`: the pairwise wedge criterion (Lemma 4.1.1) at one time.
* `UContact.bound_id`: in the identity case, a contact gives the supporting inequality
  `r · n ≤ P · n` for every `r ∈ X ⊇ G`.
* `slope_eq_of`: the secant identity (20.3) forces slope one.
* `UContact.slope`: in the contraction case, a contact gives two points between which `φ`
  has slope one. The proof lifts the contact and takes a limit of lifts.
* `transl_of_slope`: a nondecreasing 1-Lipschitz map of slope one between two points is a
  translation on that interval.
* `exists_const_of_local`: local translations on an interval agree.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.R2093

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace

variable {X G : Set ℝ²} {γ δ : ℝ} {P Q : ℝ²}

/-- The wedge criterion (Lemma 4.1.1) at one time, with wall normals `n(γ)` and `n(δ)`:
every point `z ∈ X` has wall distance at most one in one of the two directions. -/
def WedgePair (X : Set ℝ²) (γ δ : ℝ) : Prop := ∀ z ∈ X, WB X z γ 1 ∨ WB X z δ 1

theorem WedgePair.symm (h : WedgePair X γ δ) : WedgePair X δ γ := fun z hz => (h z hz).symm

theorem wedgePair_of_classI {θ t : ℝ} (hθ : sin θ ≠ 0) (hX : X ∈ classI θ) (hne : X.Nonempty)
    (ht : t ∈ Icc 0 θ) : WedgePair X (θ - t) (-t) :=
  (exists_subset_hallAt_iff_wb hθ hX.1 hne).1 (hX.2.2 t ht)

theorem continuous_inner_sub (r : ℝ²) (γ : ℝ) : Continuous fun p : ℝ² => ⟪r - p, nv γ⟫ :=
  (continuous_const.sub continuous_id).inner continuous_const

/-! ## The identity case -/

/-- **Proof of Lemma 20.9.3, identity case**: if `G ⊆ X` and `X` satisfies the wedge
criterion, a contact `(P, Q)` gives `r · n(γ) ≤ P · n(γ)` for every `r ∈ X`. -/
theorem UContact.bound_id (hW : WedgePair X γ δ) (hGX : G ⊆ X) (hc : UContact G γ δ P Q) :
    ∀ r ∈ X, ⟪r, nv γ⟫ ≤ ⟪P, nv γ⟫ := by
  intro r hr
  obtain ⟨W, hWG, hQ⟩ := hc.approx
  have hsub : {p ∈ G | 1 < ⟪W - p, nv δ⟫} ⊆ {p | ⟪r - p, nv γ⟫ ≤ 1} := by
    rintro p ⟨hpG, hp⟩
    rcases hW p (hGX hpG) with h | h
    · exact h r hr
    · exact absurd (h W (hGX hWG)) (not_le.2 hp)
  have hcl : IsClosed {p : ℝ² | ⟪r - p, nv γ⟫ ≤ 1} :=
    isClosed_le (continuous_inner_sub r γ) continuous_const
  have h1 : ⟪r - Q, nv γ⟫ ≤ 1 := hcl.closure_subset_iff.2 hsub hQ
  have hu := hc.unit
  rw [inner_sub_left] at h1 hu
  linarith

/-! ## The secant identity (20.3) -/

theorem abs_cos_lt_one_of {x : ℝ} (h0 : 0 < x) (h1 : x < π) : |cos x| < 1 := by
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have hc : cos x ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq x]
  exact (sq_lt_one_iff_abs_lt_one _).1 hc

theorem slope_alg {d e s σ : ℝ} (hs : s < 1) (h1 : d * σ + s ≤ 1) (h2 : e * σ + s = 1)
    (hpos : 0 < d) (he0 : 0 ≤ e) (hed : e ≤ d) : e = d := by
  have hes : 0 < e * σ := by linarith
  have hσ : 0 < σ := by
    by_contra hσ
    push Not at hσ
    nlinarith
  have : (d - e) * σ ≤ 0 := by nlinarith
  have : d - e ≤ 0 := by
    by_contra h
    push Not at h
    nlinarith
  linarith

/-- **The secant identity (20.3) at slope one**: if `(r − z) · n(γ) ≤ 1 = (Φr − Φz) · n(γ)`
and the vertical term is below one, then `φ(r₁) − φ(z₁) = r₁ − z₁`. -/
theorem slope_eq_of {φ : ℝ → ℝ} (hmono : Monotone φ) (hlip : LipschitzWith 1 φ) {r z : ℝ²}
    (hr : r ∈ Hstrip) (hz : z ∈ Hstrip) (hγ : |cos γ| < 1) (hle : ⟪r - z, nv γ⟫ ≤ 1)
    (heq : ⟪hcontr φ r - hcontr φ z, nv γ⟫ = 1) : φ (r 0) - φ (z 0) = r 0 - z 0 := by
  simp only [Hstrip, mem_ofPred_eq] at hr hz
  rw [inner_nv] at hle heq
  simp only [hcontr, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hle heq
  set s := (r 1 - z 1) * cos γ with hsdef
  have hs : s < 1 := by
    have h1 : |r 1 - z 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    calc s ≤ |(r 1 - z 1) * cos γ| := le_abs_self _
      _ = |r 1 - z 1| * |cos γ| := abs_mul _ _
      _ ≤ 1 * |cos γ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact hγ
  have hl := hlip.dist_le_mul (r 0) (z 0)
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl
  rcases lt_trichotomy (r 0) (z 0) with hlt | heq' | hgt
  · have hD0 : 0 ≤ φ (z 0) - φ (r 0) := by have := hmono hlt.le; linarith
    have hDd : φ (z 0) - φ (r 0) ≤ z 0 - r 0 := by
      rw [abs_sub_comm, abs_of_nonneg hD0, abs_sub_comm, abs_of_pos (by linarith)] at hl
      exact hl
    have := slope_alg (d := z 0 - r 0) (e := φ (z 0) - φ (r 0)) (σ := -sin γ) hs
      (by linarith) (by linarith) (by linarith) hD0 hDd
    linarith
  · rw [heq', sub_self, sub_self]
  · have hD0 : 0 ≤ φ (r 0) - φ (z 0) := by have := hmono hgt.le; linarith
    have hDd : φ (r 0) - φ (z 0) ≤ r 0 - z 0 := by
      rw [abs_of_nonneg hD0, abs_of_pos (by linarith)] at hl; exact hl
    exact slope_alg hs hle heq (by linarith) hD0 hDd

/-! ## The contraction case -/

/-- **Proof of Lemma 20.9.3, contraction case**. Let `G ⊆ Φ(X)` and let `X` satisfy the wedge
criterion. Then a contact `(P, Q)` gives `a ≤ b` with `φ(b) − φ(a) = b − a`,
`φ(a) = min(P₁, Q₁)` and `φ(b) = max(P₁, Q₁)`.

The proof takes a lift `r` of `P` and lifts `z_n` of points `q_n → Q`. These violate the
`δ`-wall by (20.3), so `(r − z_n) · n(γ) ≤ 1`, as in (20.19). A limit `z` of the `z_n`
satisfies `(r − z) · n(γ) ≤ 1 = (Φr − Φz) · n(γ)`. -/
theorem UContact.slope {φ : ℝ → ℝ} (hmono : Monotone φ) (hlip : LipschitzWith 1 φ)
    (hX : IsCompact X) (hP : X ⊆ Hstrip) (hW : WedgePair X γ δ) (hGX : G ⊆ hcontr φ '' X)
    (hc : UContact G γ δ P Q) (hγ : |cos γ| < 1) :
    ∃ a b : ℝ, a ≤ b ∧ φ b - φ a = b - a ∧ φ a = min (P 0) (Q 0) ∧ φ b = max (P 0) (Q 0) := by
  obtain ⟨r, hr, hrP⟩ := hGX hc.memP
  obtain ⟨W, hWG, hQ⟩ := hc.approx
  obtain ⟨w, hw, hwW⟩ := hGX hWG
  obtain ⟨q, hqS, hqlim⟩ := mem_closure_iff_seq_limit.1 hQ
  choose z hz hzq using fun n => hGX (hqS n).1
  have hzr : ∀ n, ⟪r - z n, nv γ⟫ ≤ 1 := by
    intro n
    rcases hW (z n) (hz n) with h | h
    · exact h r hr
    · exfalso
      have h1 := hcontr_sub_inner hmono hlip (hP hw) (hP (hz n)) (h w hw)
      rw [hwW, hzq n] at h1
      linarith [(hqS n).2]
  obtain ⟨z₀, hz₀, ψ, hψ, hlim⟩ := hX.tendsto_subseq hz
  have hΦ : hcontr φ z₀ = Q := by
    have h1 : Tendsto (hcontr φ ∘ z ∘ ψ) atTop (𝓝 (hcontr φ z₀)) :=
      ((continuous_hcontr hlip.continuous).tendsto z₀).comp hlim
    have h2 : Tendsto (q ∘ ψ) atTop (𝓝 Q) := hqlim.comp hψ.tendsto_atTop
    have h3 : hcontr φ ∘ z ∘ ψ = q ∘ ψ := by
      funext n; simp only [Function.comp_apply, hzq]
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  have hle : ⟪r - z₀, nv γ⟫ ≤ 1 :=
    le_of_tendsto' (((continuous_inner_sub r γ).tendsto z₀).comp hlim) fun n => hzr (ψ n)
  have heq : ⟪hcontr φ r - hcontr φ z₀, nv γ⟫ = 1 := by rw [hrP, hΦ]; exact hc.unit
  have hs := slope_eq_of hmono hlip (hP hr) (hP hz₀) hγ hle heq
  have hP0 : φ (r 0) = P 0 := by rw [← hrP]; simp [hcontr]
  have hQ0 : φ (z₀ 0) = Q 0 := by rw [← hΦ]; simp [hcontr]
  rcases le_total (z₀ 0) (r 0) with h | h
  · have hm := hmono h
    refine ⟨z₀ 0, r 0, h, by linarith, ?_, ?_⟩
    · rw [hQ0, min_eq_right (by rw [← hP0, ← hQ0]; exact hm)]
    · rw [hP0, max_eq_left (by rw [← hP0, ← hQ0]; exact hm)]
  · have hm := hmono h
    refine ⟨r 0, z₀ 0, h, by linarith, ?_, ?_⟩
    · rw [hP0, min_eq_left (by rw [← hP0, ← hQ0]; exact hm)]
    · rw [hQ0, max_eq_right (by rw [← hP0, ← hQ0]; exact hm)]

/-! ## Translations -/

/-- A nondecreasing 1-Lipschitz map with slope one between `a ≤ b` is a translation over the
open interval `(φ(a), φ(b))`. -/
theorem transl_of_slope {φ : ℝ → ℝ} (hmono : Monotone φ) (hlip : LipschitzWith 1 φ) {a b : ℝ}
    (h : φ b - φ a = b - a) :
    ∀ x, φ a < φ x → φ x < φ b → φ x = x + (φ a - a) := by
  intro x hax hxb
  have hxa : a < x := by
    by_contra hh; push Not at hh; exact absurd (hmono hh) (not_le.2 hax)
  have hxb' : x < b := by
    by_contra hh; push Not at hh; exact absurd (hmono hh) (not_le.2 hxb)
  have l1 := hlip.dist_le_mul x a
  have l2 := hlip.dist_le_mul b x
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at l1 l2
  rw [abs_of_pos (by linarith : 0 < x - a)] at l1
  rw [abs_of_pos (by linarith : 0 < b - x)] at l2
  have := le_abs_self (φ x - φ a)
  have := le_abs_self (φ b - φ x)
  linarith

/-- **Local translations agree** (proof of Lemma 20.9.3): if `φ` is a translation near every
value in `(A, B)`, it is one translation over all of `φ⁻¹(A, B)`. The set `φ⁻¹(A, B)` is an
interval, and `φ(x) − x` is locally constant on it. -/
theorem exists_const_of_local {φ : ℝ → ℝ} (hφ : Continuous φ) (hmono : Monotone φ) {A B : ℝ}
    (hloc : ∀ y ∈ Ioo A B, ∃ lo hi c : ℝ, lo < y ∧ y < hi ∧
      ∀ x, lo < φ x → φ x < hi → φ x = x + c) :
    ∃ c, ∀ x, A < φ x → φ x < B → φ x = x + c := by
  set V := φ ⁻¹' Ioo A B with hV
  rcases V.eq_empty_or_nonempty with hVe | ⟨x₀, hx₀⟩
  · refine ⟨0, fun x hA hB => ?_⟩
    have : x ∈ V := ⟨hA, hB⟩
    rw [hVe] at this; exact absurd this (notMem_empty x)
  refine ⟨φ x₀ - x₀, fun x hA hB => ?_⟩
  have hVc : IsPreconnected V := (ordConnected_Ioo.preimage_mono hmono).isPreconnected
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
  set f : V → ℝ := fun v => φ v - v with hf
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro v
    obtain ⟨lo, hi, c, hlo, hhi, hc⟩ := hloc (φ v) v.2
    have hopen : IsOpen {v' : V | lo < φ v' ∧ φ v' < hi} := by
      have hcont : Continuous fun v' : V => φ v' := hφ.comp continuous_subtype_val
      exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hlo, hhi⟩] with v' hv'
    simp only [hf]
    rw [hc v' hv'.1 hv'.2, hc v hlo hhi]
    ring
  have := hlc.apply_eq_of_preconnectedSpace ⟨x, hA, hB⟩ ⟨x₀, hx₀⟩
  simp only [hf] at this
  linarith

end AngledSofa.Obtuse.PatternI.R2093
