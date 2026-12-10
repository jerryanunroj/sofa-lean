import Mathlib

/-!
# Generic tools for Theorem 13.6.3: implicit branches, gluing, local smoothness

Three facts used to prove the regularity clauses of Theorem 13.6.3 (the five-phase family).

* `T1363.implicit_eventuallyEq`: a curve of zeros `θ ↦ b θ` of a system `Φ` that is `C^n` at a
  zero with invertible partial derivative coincides, near the base angle and within any set
  along which it is continuous, with the implicit function of the system. The implicit function
  is `C^n` at the base angle (`ContDiffAt.contDiffAt_implicitFunction`).
* `T1363.contDiffAt_one_glue`: a function equal to one `C¹` function on the left of a point
  and to another on the right, with the same derivative at the point, is `C¹` at the point.
* `T1363.contDiffOn_of_local`: smoothness on a set is local: if near each point of `s` the
  function agrees (within `s`) with a function that is `C^n` at the point, then it is `C^n` on
  `s`.
-/

noncomputable section

namespace AngledSofa.Paper.T1363

open Set Filter Topology

section Implicit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **A continuous curve of zeros is the implicit function.** -/
theorem implicit_eventuallyEq {Φ : ℝ × E → E} {n : WithTop ℕ∞} {θ₀ : ℝ} {b : ℝ → E}
    {s : Set ℝ} (hΦ : ContDiffAt ℝ n Φ (θ₀, b θ₀)) (hn : n ≠ 0)
    (hinv : (fderiv ℝ Φ (θ₀, b θ₀) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (hb : ContinuousWithinAt b s θ₀) (h0 : ∀ᶠ θ in 𝓝[s] θ₀, Φ (θ, b θ) = 0)
    (hΦ0 : Φ (θ₀, b θ₀) = 0) :
    ∀ᶠ θ in 𝓝[s] θ₀, b θ = hΦ.implicitFunction hn hinv θ := by
  have H := hΦ.eventually_apply_eq_iff_implicitFunction hn hinv
  have hp : Tendsto (fun θ => (θ, b θ)) (𝓝[s] θ₀) (𝓝 (θ₀, b θ₀)) :=
    (continuousWithinAt_id.prodMk hb).tendsto
  filter_upwards [hp.eventually H, h0] with θ h1 h2
  exact (h1.mp (by rw [h2, hΦ0])).symm

end Implicit

section Glue

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Gluing two `C¹` pieces with the same derivative.** -/
theorem contDiffAt_one_glue {g₁ g₂ b : ℝ → F} {x : ℝ} (h1 : ContDiffAt ℝ 1 g₁ x)
    (h2 : ContDiffAt ℝ 1 g₂ x) (hd : fderiv ℝ g₁ x = fderiv ℝ g₂ x)
    (hl : ∀ᶠ y in 𝓝[≤] x, b y = g₁ y) (hr : ∀ᶠ y in 𝓝[≥] x, b y = g₂ y) :
    ContDiffAt ℝ 1 b x := by
  obtain ⟨f₁, u₁, hu₁, hc₁, hd₁⟩ := contDiffAt_one_iff.mp h1
  obtain ⟨f₂, u₂, hu₂, hc₂, hd₂⟩ := contDiffAt_one_iff.mp h2
  have e₁ : f₁ x = fderiv ℝ g₁ x := (hd₁ x (mem_of_mem_nhds hu₁)).fderiv.symm
  have e₂ : f₂ x = fderiv ℝ g₂ x := (hd₂ x (mem_of_mem_nhds hu₂)).fderiv.symm
  have e12 : f₁ x = f₂ x := by rw [e₁, e₂, hd]
  obtain ⟨δ₁, hδ₁, hl'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hl)
  obtain ⟨δ₂, hδ₂, hr'⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hr)
  set δ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  have hbl : ∀ y, x - δ < y → y ≤ x → b y = g₁ y := fun y hy1 hy2 => hl' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left δ₁ δ₂]) hy2
  have hbr : ∀ y, x ≤ y → y < x + δ → b y = g₂ y := fun y hy1 hy2 => hr' (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_right δ₁ δ₂]) hy1
  set f' : ℝ → ℝ →L[ℝ] F := fun y => if y ≤ x then f₁ y else f₂ y with hf'
  set u := u₁ ∩ u₂ ∩ Ioo (x - δ) (x + δ) with hu
  have hun : u ∈ 𝓝 x :=
    inter_mem (inter_mem hu₁ hu₂) (Ioo_mem_nhds (by linarith) (by linarith))
  refine contDiffAt_one_iff.mpr ⟨f', u, hun, ?_, ?_⟩
  · intro y hy
    rcases lt_trichotomy y x with h | rfl | h
    · have hc : ContinuousWithinAt f₁ u y := (hc₁ y hy.1.1).mono fun z hz => hz.1.1
      refine hc.congr_of_eventuallyEq ?_ (by simp [hf', h.le])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with z hz
      simp [hf', (show z ≤ x from le_of_lt hz)]
    · have hsplit : u ⊆ (u ∩ Iic y) ∪ (u ∩ Ici y) := fun z hz => by
        rcases le_total z y with h | h
        · exact Or.inl ⟨hz, h⟩
        · exact Or.inr ⟨hz, h⟩
      refine ContinuousWithinAt.mono ?_ hsplit
      refine ContinuousWithinAt.union ?_ ?_
      · have hc : ContinuousWithinAt f₁ (u ∩ Iic y) y := (hc₁ y hy.1.1).mono fun z hz => hz.1.1.1
        refine hc.congr (fun z hz => by simp [hf', (show z ≤ y from hz.2)]) (by simp [hf'])
      · have hc : ContinuousWithinAt f₂ (u ∩ Ici y) y := (hc₂ y hy.1.2).mono fun z hz => hz.1.1.2
        refine hc.congr (fun z hz => ?_) (by simp [hf', e12])
        rcases eq_or_lt_of_le (show y ≤ z from hz.2) with e | e
        · subst e; simp [hf', e12]
        · simp [hf', not_le.mpr e]
    · have hc : ContinuousWithinAt f₂ u y := (hc₂ y hy.1.2).mono fun z hz => hz.1.2
      refine hc.congr_of_eventuallyEq ?_ (by simp [hf', not_le.mpr h])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with z hz
      simp [hf', not_le.mpr (show x < z from hz)]
  · intro y hy
    rcases lt_trichotomy y x with h | rfl | h
    · rw [show f' y = f₁ y by simp [hf', h.le]]
      refine (hd₁ y hy.1.1).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hy.2.1 h] with z hz
      exact hbl z hz.1 hz.2.le
    · rw [show f' y = f₁ y by simp [hf']]
      have hL : HasFDerivWithinAt b (f₁ y) (Iic y) y := by
        refine (hd₁ y hy.1.1).hasFDerivWithinAt.congr_of_eventuallyEq ?_ (hbl y (by linarith) le_rfl)
        filter_upwards [inter_mem_nhdsWithin (Iic y) (Ioi_mem_nhds (show y - δ < y by linarith)),
          self_mem_nhdsWithin] with z hz hz'
        exact hbl z hz.2 hz'
      have hR : HasFDerivWithinAt b (f₁ y) (Ici y) y := by
        rw [e12]
        refine (hd₂ y hy.1.2).hasFDerivWithinAt.congr_of_eventuallyEq ?_ (hbr y le_rfl (by linarith))
        filter_upwards [inter_mem_nhdsWithin (Ici y) (Iio_mem_nhds (show y < y + δ by linarith)),
          self_mem_nhdsWithin] with z hz hz'
        exact hbr z hz' hz.2
      have := hL.union hR
      rwa [Iic_union_Ici, hasFDerivWithinAt_univ] at this
    · rw [show f' y = f₂ y by simp [hf', not_le.mpr h]]
      refine (hd₂ y hy.1.2).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h hy.2.2] with z hz
      exact hbr z hz.1.le hz.2

end Glue

section Local

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Smoothness on a set from local models.** -/
theorem contDiffOn_of_local {n : WithTop ℕ∞} (hn : n ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)) {b : ℝ → F}
    {s : Set ℝ}
    (h : ∀ x ∈ s, ∃ g : ℝ → F, ContDiffAt ℝ n g x ∧ ∀ᶠ y in 𝓝[s] x, b y = g y) :
    ContDiffOn ℝ n b s := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨g, hg, heq⟩ := h x hx
  obtain ⟨v, hv, hgv⟩ := hg.contDiffOn le_rfl (fun h' => absurd h' hn)
  obtain ⟨w, hw, hwe⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp heq
  obtain ⟨o, ho, hoo, hxo⟩ := mem_nhds_iff.mp (inter_mem hv hw)
  refine ⟨o, hoo, hxo, ?_⟩
  refine (hgv.mono fun y hy => (ho hy.2).1).congr fun y hy => ?_
  exact hwe ⟨(ho hy.2).2, hy.1⟩

end Local

end AngledSofa.Paper.T1363
