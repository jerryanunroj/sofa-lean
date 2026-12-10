import SofaProof.Obtuse.PatternI.R2093Defs

/-!
# The contact data of Lemma 20.9.3 from a family of `β`-contacts

The proof of Lemma 20.9.3 runs on the `β`-contacts of `G_θ` and their reflections, the
`α`-contacts. Here we derive `R2093.ContactData θ G` for a set `G` that is symmetric about a
vertical axis `x = x₀` and carries a continuous family of `β`-contacts. The data is collected
in `BetaFamily θ G x₀ A ψ t₁ c`.

* `c : ℝ → ℝ²` is the outer contact path `c_β` on `[0, ψ]`. It lies in `G` and ends on the
  floor, `c_β(ψ)₂ = 0`.
* At every `t ∈ (0, ψ)` except `t₁`, `c_β(t)` is the first point of a `β`-contact.
* `A` is the leftmost abscissa of `G`.
* Every abscissa in `(A, x₀]` lies strictly between the abscissae of some `β`-contact.

For the three-phase sofa:

* `ψ = θ − t₁`;
* the contacts are the tail contacts `(c_β(t), E_D(t))` for `t < t₁` and the core contacts
  `(c_β(t), q(t))` for `t > t₁`;
* the floor vertex is `c_β(ψ)`.

## Main statements

* `BetaFamily.cut`: the cut-out of `ContactData`. The supporting inequalities at the contacts,
  their limits (by continuity), the floor (Lemma 2.3.4) and reflection give every supporting
  inequality of `K_G` on `J`.
* `BetaFamily.contactData`: `ContactData θ G`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.R2093

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology
open scoped RealInnerProductSpace

/-- The reflection `σ(p) = (2x₀ − p₁, p₂)` in the vertical line `x = x₀`. -/
def refl (x₀ : ℝ) (p : ℝ²) : ℝ² := !₂[2 * x₀ - p 0, p 1]

@[simp] theorem refl_zero (x₀ : ℝ) (p : ℝ²) : refl x₀ p 0 = 2 * x₀ - p 0 := by simp [refl]
@[simp] theorem refl_one (x₀ : ℝ) (p : ℝ²) : refl x₀ p 1 = p 1 := by simp [refl]

theorem refl_refl (x₀ : ℝ) (p : ℝ²) : refl x₀ (refl x₀ p) = p := by
  ext i; fin_cases i <;> simp

theorem continuous_refl (x₀ : ℝ) : Continuous (refl x₀) := by
  unfold refl
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.sub (by fun_prop : Continuous fun z : ℝ² => z 0)
  · exact (by fun_prop : Continuous fun z : ℝ² => z 1)

theorem inner_refl_sub (x₀ : ℝ) (a b : ℝ²) (γ : ℝ) :
    ⟪refl x₀ a - refl x₀ b, nv γ⟫ = ⟪a - b, nv (-γ)⟫ := by
  simp only [inner_nv, PiLp.sub_apply, refl_zero, refl_one, sin_neg, cos_neg]; ring

theorem inner_refl (x₀ : ℝ) (a : ℝ²) (γ : ℝ) :
    ⟪refl x₀ a, nv (-γ)⟫ = ⟪a, nv γ⟫ - 2 * x₀ * sin γ := by
  simp only [inner_nv, refl_zero, refl_one, sin_neg, cos_neg]; ring

variable {θ : ℝ} {G : Set ℝ²} {x₀ : ℝ}

/-- A `β`-contact at `t` reflects to an `α`-contact at `θ − t`. -/
theorem BetaContact.reflect (hsymm : ∀ p ∈ G, refl x₀ p ∈ G) {t : ℝ} {P Q : ℝ²}
    (h : BetaContact θ G t P Q) : AlphaContact θ G (θ - t) (refl x₀ P) (refl x₀ Q) := by
  obtain ⟨ht, hc⟩ := h
  refine ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
  have e1 : θ - (θ - t) = t := by ring
  rw [e1]
  refine ⟨hsymm P hc.memP, ?_, ?_⟩
  · rw [inner_refl_sub]; exact hc.unit
  · obtain ⟨W, hW, hQ⟩ := hc.approx
    refine ⟨refl x₀ W, hsymm W hW, ?_⟩
    refine map_mem_closure (continuous_refl x₀) hQ fun p hp => ⟨hsymm p hp.1, ?_⟩
    rw [inner_refl_sub, neg_neg]; exact hp.2

/-- **The floor and one supporting line** (Lemma 2.3.4): if `w₂ ≥ 0` and
`w · n(−ψ) ≤ 0` with `0 < ψ`, then `w · n(−s) ≤ 0` for `ψ ≤ s ≤ π`. -/
theorem floor_interp {w : ℝ²} (hw : 0 ≤ w 1) {ψ s : ℝ} (hψ : 0 < ψ) (hψs : ψ ≤ s) (hs : s ≤ π)
    (h : ⟪w, nv (-ψ)⟫ ≤ 0) : ⟪w, nv (-s)⟫ ≤ 0 := by
  have hψπ : ψ < π ∨ ψ = π := lt_or_eq_of_le (hψs.trans hs)
  rcases hψπ with hψπ | hψπ
  · have key := sin_mul_inner_nv w (-π) (-s) (-ψ)
    have h0 : 0 < sin (-ψ - -π) := by
      rw [show -ψ - -π = π - ψ by ring]; exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h1 : 0 ≤ sin (-ψ - -s) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h2 : 0 ≤ sin (-s - -π) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hf : ⟪w, nv (-π)⟫ = -w 1 := by rw [inner_nv]; simp
    rw [hf] at key
    have : sin (-ψ - -π) * ⟪w, nv (-s)⟫ ≤ 0 := by
      rw [key]; nlinarith [mul_nonneg h1 hw, mul_nonpos_of_nonneg_of_nonpos h2 h]
    by_contra hc
    push Not at hc
    nlinarith [mul_pos h0 hc]
  · have : s = ψ := le_antisymm (hs.trans hψπ.ge) hψs
    rw [this]; exact h

/-- A continuous function that is nonnegative on `(a, b)` off one point is nonnegative on
`[a, b]`. -/
theorem nonneg_of_off_point {g : ℝ → ℝ} {a b m : ℝ} (hg : ContinuousOn g (Icc a b))
    (ham : a < m) (hmb : m < b) (h : ∀ t ∈ Ioo a b, t ≠ m → 0 ≤ g t) :
    ∀ t ∈ Icc a b, 0 ≤ g t := by
  have hcl : IsClosed (Icc a b ∩ g ⁻¹' Ici 0) :=
    hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h1 : Icc a m ⊆ Icc a b ∩ g ⁻¹' Ici 0 := by
    rw [← closure_Ioo ham.ne]
    refine closure_minimal (fun t ht => ⟨⟨ht.1.le, by linarith [ht.2]⟩, ?_⟩) hcl
    exact h t ⟨ht.1, by linarith [ht.2]⟩ (ne_of_lt ht.2)
  have h2 : Icc m b ⊆ Icc a b ∩ g ⁻¹' Ici 0 := by
    rw [← closure_Ioo hmb.ne]
    refine closure_minimal (fun t ht => ⟨⟨by linarith [ht.1], ht.2.le⟩, ?_⟩) hcl
    exact h t ⟨by linarith [ht.1], ht.2⟩ (ne_of_gt ht.1)
  intro t ht
  rcases le_total t m with htm | htm
  · exact (h1 ⟨ht.1, htm⟩).2
  · exact (h2 ⟨htm, ht.2⟩).2

/-- The data of a symmetric set with a continuous family of `β`-contacts (see the module
docstring). -/
structure BetaFamily (θ : ℝ) (G : Set ℝ²) (x₀ A ψ t₁ : ℝ) (c : ℝ → ℝ²) : Prop where
  θ_lt : θ < π
  compact : IsCompact G
  subset : G ⊆ Hstrip
  symm : ∀ p ∈ G, refl x₀ p ∈ G
  ψ_pos : 0 < ψ
  ψ_le : ψ ≤ θ
  t₁_mem : t₁ ∈ Ioo 0 ψ
  cont : ContinuousOn c (Icc 0 ψ)
  mem : ∀ t ∈ Icc 0 ψ, c t ∈ G
  floor : c ψ 1 = 0
  contact : ∀ t ∈ Ioo 0 ψ, t ≠ t₁ → ∃ Q, BetaContact θ G t (c t) Q
  left : ∀ p ∈ G, A ≤ p 0
  cover : ∀ y ∈ Ioc A x₀, ∃ t P Q, BetaContact θ G t P Q ∧ min (P 0) (Q 0) < y ∧
    y < max (P 0) (Q 0)

namespace BetaFamily

variable {A ψ t₁ : ℝ} {c : ℝ → ℝ²} (F : BetaFamily θ G x₀ A ψ t₁ c)
include F

/-- The `β`-side: the `β`-contact inequalities give, at every `t ∈ [0, θ]`, a point of `G`
that bounds `r · u_β(t)`. On `[0, ψ]` this is `c_β(t)` (by continuity at `0`, `t₁`, `ψ`);
on `[ψ, θ]` it is the floor vertex `c_β(ψ)` (Lemma 2.3.4). -/
theorem beta_side {r : ℝ²} (hr : r ∈ Hstrip)
    (hβ : ∀ t P Q, BetaContact θ G t P Q → ⟪r, nv (-t)⟫ ≤ ⟪P, nv (-t)⟫) :
    ∀ t ∈ Icc 0 θ, ∃ p ∈ G, ⟪r, nv (-t)⟫ ≤ ⟪p, nv (-t)⟫ := by
  have hg : ContinuousOn (fun t => ⟪c t - r, nv (-t)⟫) (Icc 0 ψ) := by
    have hn : Continuous fun t : ℝ => nv (-t) := by
      unfold nv
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact (continuous_sin.comp continuous_neg)
      · exact (continuous_cos.comp continuous_neg)
    exact (F.cont.sub continuousOn_const).inner hn.continuousOn
  have hnn := nonneg_of_off_point hg F.t₁_mem.1 F.t₁_mem.2 fun t ht htm => by
    obtain ⟨Q, hQ⟩ := F.contact t ht htm
    have := hβ t (c t) Q hQ
    rw [inner_sub_left]; linarith
  have hle : ∀ t ∈ Icc 0 ψ, ⟪r, nv (-t)⟫ ≤ ⟪c t, nv (-t)⟫ := fun t ht => by
    have := hnn t ht; rw [inner_sub_left] at this; linarith
  intro t ht
  rcases le_total t ψ with h | h
  · exact ⟨c t, F.mem t ⟨ht.1, h⟩, hle t ⟨ht.1, h⟩⟩
  · refine ⟨c ψ, F.mem ψ ⟨F.ψ_pos.le, le_rfl⟩, ?_⟩
    have h0 := hle ψ ⟨F.ψ_pos.le, le_rfl⟩
    have hw : 0 ≤ (r - c ψ) 1 := by
      simp only [PiLp.sub_apply, F.floor, sub_zero]; exact hr.1
    have := floor_interp hw F.ψ_pos h (ht.2.trans F.θ_lt.le)
      (by rw [inner_sub_left]; linarith)
    rw [inner_sub_left] at this; linarith

/-- The `α`-side, by reflection. -/
theorem alpha_side {r : ℝ²} (hr : r ∈ Hstrip)
    (hα : ∀ t P Q, AlphaContact θ G t P Q → ⟪r, nv (θ - t)⟫ ≤ ⟪P, nv (θ - t)⟫) :
    ∀ s ∈ Icc 0 θ, ∃ p ∈ G, ⟪r, nv s⟫ ≤ ⟪p, nv s⟫ := by
  have hr' : refl x₀ r ∈ Hstrip := by
    simp only [Hstrip, mem_ofPred_eq] at hr ⊢; simpa using hr
  have hβ : ∀ t P Q, BetaContact θ G t P Q →
      ⟪refl x₀ r, nv (-t)⟫ ≤ ⟪P, nv (-t)⟫ := by
    intro t P Q h
    have h1 := hα _ _ _ (h.reflect F.symm)
    rw [sub_sub_cancel] at h1
    have e : ⟪P, nv (-t)⟫ = ⟪refl x₀ P, nv t⟫ - 2 * x₀ * sin t := by
      rw [← inner_refl, refl_refl]
    rw [inner_refl, e]
    linarith
  intro s hs
  obtain ⟨p, hp, hle⟩ := F.beta_side hr' hβ s hs
  refine ⟨refl x₀ p, F.symm p hp, ?_⟩
  have e : ⟪p, nv (-s)⟫ = ⟪refl x₀ p, nv s⟫ - 2 * x₀ * sin s := by
    rw [← inner_refl, refl_refl]
  rw [inner_refl, e] at hle
  linarith

/-- **The cut-out** of `ContactData`: Proposition 19.3.2 and Lemma 2.3.4 in the form used in
the proof of Lemma 20.9.3. -/
theorem cut : ∀ r ∈ Hstrip,
    (∀ t P Q, AlphaContact θ G t P Q → ⟪r, nv (θ - t)⟫ ≤ ⟪P, nv (θ - t)⟫) →
    (∀ t P Q, BetaContact θ G t P Q → ⟪r, nv (-t)⟫ ≤ ⟪P, nv (-t)⟫) → r ∈ capOf θ G := by
  intro r hr hα hβ
  refine ⟨hr, mem_iInter₂.2 fun ψ' hψ' => ?_⟩
  show ⟪r, u ψ'⟫ ≤ supportFn G ψ'
  rcases le_total (π / 2) ψ' with h | h
  · obtain ⟨p, hp, hle⟩ := F.beta_side hr hβ (ψ' - π / 2) ⟨by linarith, by linarith [hψ'.2]⟩
    have e : u ψ' = nv (-(ψ' - π / 2)) := by
      rw [← u_be_eq_nv]; congr 1; simp [be]
    rw [e]
    refine hle.trans ?_
    rw [← e]; exact le_supportFn F.compact hp ψ'
  · obtain ⟨p, hp, hle⟩ := F.alpha_side hr hα (π / 2 - ψ') ⟨by linarith, by linarith [hψ'.1]⟩
    have e : u ψ' = nv (π / 2 - ψ') := by
      have := u_al_eq_nv θ (ψ' - π / 2 + θ)
      rw [show θ - (ψ' - π / 2 + θ) = π / 2 - ψ' by ring] at this
      rw [← this]; congr 1; simp [al]
    rw [e]
    refine hle.trans ?_
    rw [← e]; exact le_supportFn F.compact hp ψ'

/-- **The contact data** of the proof of Lemma 20.9.3. -/
theorem contactData : ContactData θ G := by
  refine ⟨F.cut, A, 2 * x₀ - A, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have h1 := F.left p hp
    have h2 := F.left _ (F.symm p hp)
    simp only [refl_zero] at h2
    exact ⟨h1, by linarith⟩
  · intro y hy
    rcases le_or_gt y x₀ with h | h
    · obtain ⟨t, P, Q, hc, h1, h2⟩ := F.cover y ⟨hy.1, h⟩
      exact ⟨t, P, Q, Or.inr hc, h1, h2⟩
    · obtain ⟨t, P, Q, hc, h1, h2⟩ := F.cover (2 * x₀ - y) ⟨by linarith [hy.2], by linarith⟩
      refine ⟨θ - t, refl x₀ P, refl x₀ Q, Or.inl (hc.reflect F.symm), ?_, ?_⟩
      · simp only [refl_zero]
        rw [lt_max_iff] at h2
        rw [min_lt_iff]
        rcases h2 with h2 | h2
        · left; linarith
        · right; linarith
      · simp only [refl_zero]
        rw [min_lt_iff] at h1
        rw [lt_max_iff]
        rcases h1 with h1 | h1
        · left; linarith
        · right; linarith

end BetaFamily

end AngledSofa.Obtuse.PatternI.R2093
