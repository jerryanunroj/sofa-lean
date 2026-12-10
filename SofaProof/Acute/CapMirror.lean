import SofaProof.Acute.Interfaces

/-!
# Mirror symmetry of caps (Lemma 5.3.3)

`R = mirrorθ θ ω` is the reflection with `R u_φ = u_{π − ε − φ}`. It exchanges `α(t)` and
`β(ω − t)`, the two fan normals, and the two lower normals of `N` (up to `2π`).

## Main statements

* `supportFn_mirrorθ`: `h_{RK}(φ) = h_K(π − ε − φ)`.
* `IsCapθ.image_mirrorθ`: the mirror image of an ω-cap is an ω-cap.
* `nicheθ_mirrorθ`: `N(RK) = R N(K)`.
* `lemma533`: **Lemma 5.3.3**.

Ported from sofa-formal's `Mirror.lean` (Baek's Proposition 2.5.4 and its corollaries).
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory
open scoped RealInnerProductSpace

variable {θ ω : ℝ} {K : Set ℝ²}

/-- The reflection constant `c = α(ω) + π/2 = π − ε`. -/
theorem mirror_const (θ ω : ℝ) : al θ ω + π / 2 = π - (θ - ω) := by simp only [al]; ring

theorem inner_mirrorθ_u' (θ ω φ : ℝ) (p : ℝ²) :
    ⟪mirrorθ θ ω p, u φ⟫ = ⟪p, u (al θ ω + π / 2 - φ)⟫ := by
  rw [mirrorθ, inner_mirror_u]

theorem supportFn_mirrorθ (θ ω : ℝ) (S : Set ℝ²) (φ : ℝ) :
    supportFn (mirrorθ θ ω '' S) φ = supportFn S (al θ ω + π / 2 - φ) := by
  rw [mirrorθ, supportFn_mirror]

theorem mem_mirrorθ_image {S : Set ℝ²} {p : ℝ²} :
    p ∈ mirrorθ θ ω '' S ↔ mirrorθ θ ω p ∈ S := by
  rw [mirrorθ, mem_mirror_image]

theorem mirrorθ_mirrorθ (θ ω : ℝ) (p : ℝ²) : mirrorθ θ ω (mirrorθ θ ω p) = p :=
  mirror_mirror _ p

/-- The support function only depends on the direction `u φ`. -/
theorem supportFn_congr_u (S : Set ℝ²) {s t : ℝ} (h : u s = u t) :
    supportFn S s = supportFn S t := by
  unfold supportFn proj; rw [h]

/-- The reflection `φ ↦ α(ω) + π/2 − φ` maps `N` to itself, up to multiples of `2π`. -/
theorem capN_reflect {φ : ℝ} (hφ : φ ∈ capN θ ω) :
    ∃ φ' ∈ capN θ ω, u (al θ ω + π / 2 - φ') = u φ := by
  rcases hφ with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hφ
  · refine ⟨be (ω - s), be_mem_capJ ⟨by linarith [hs.2], by linarith [hs.1]⟩ |> Or.inl, ?_⟩
    congr 1; simp only [al, be]; ring
  · refine ⟨al θ (ω - s), al_mem_capJ ⟨by linarith [hs.2], by linarith [hs.1]⟩ |> Or.inl, ?_⟩
    congr 1; simp only [al, be]; ring
  · rcases hφ with rfl | hφ
    · refine ⟨3 * π / 2, Or.inr (by simp), ?_⟩
      rw [← u_add_two_pi]; congr 1; ring
    · rw [mem_singleton_iff] at hφ; subst hφ
      refine ⟨al θ ω + π, Or.inr (by simp), ?_⟩
      rw [← u_add_two_pi (al θ ω + π / 2 - (al θ ω + π))]; congr 1; ring

namespace IsCapθ

/-- **Lemma 5.3.3**: the mirror image of an ω-cap is an ω-cap. -/
theorem image_mirrorθ (hK : IsCapθ θ ω K) : IsCapθ θ ω (mirrorθ θ ω '' K) := by
  have hc : Continuous (mirrorθ θ ω) := continuous_mirror _
  refine ⟨?_, hK.isCompact.image hc, hK.nonempty.image _, ?_, ?_, ?_, ?_, ?_⟩
  · exact convex_mirror_image hK.convex _
  · rw [supportFn_mirrorθ, show al θ ω + π / 2 - al θ ω = π / 2 by ring, hK.supp_top]
  · rw [supportFn_mirrorθ, show al θ ω + π / 2 - π / 2 = al θ ω by ring, hK.supp_end]
  · rw [supportFn_mirrorθ, ← hK.supp_floor]
    apply supportFn_congr_u
    rw [← u_add_two_pi]; congr 1; ring
  · rw [supportFn_mirrorθ, ← hK.supp_end_pi]
    apply supportFn_congr_u
    rw [← u_add_two_pi]; congr 1; ring
  · ext p
    simp only [mem_mirrorθ_image, mem_iInter₂, hpLe, mem_ofPred_eq, supportFn_mirrorθ]
    constructor
    · intro hp φ' _
      have := le_supportFn hK.isCompact hp (al θ ω + π / 2 - φ')
      rwa [inner_mirrorθ_u', show al θ ω + π / 2 - (al θ ω + π / 2 - φ') = φ' by ring]
        at this
    · intro hp
      rw [hK.eq_iInter]
      refine mem_iInter₂.2 fun φ hφ => ?_
      obtain ⟨φ', hφ', he⟩ := capN_reflect hφ
      have := hp φ' hφ'
      simp only [hpLe, mem_ofPred_eq]
      rw [← supportFn_congr_u K he, ← he, inner_mirrorθ_u',
        show al θ ω + π / 2 - (al θ ω + π / 2 - φ') = φ' by ring]
      exact this

end IsCapθ

theorem mirrorθ_mem_fanθ_iff {p : ℝ²} : mirrorθ θ ω p ∈ fanθ θ ω ↔ p ∈ fanθ θ ω := by
  simp only [fanθ, mem_ofPred_eq, ← inner_u_pi_div_two, inner_mirrorθ_u',
    show al θ ω + π / 2 - π / 2 = al θ ω by ring,
    show al θ ω + π / 2 - al θ ω = π / 2 by ring]
  exact and_comm

theorem mirrorθ_mem_wedgeS_iff (S : Set ℝ²) (t : ℝ) {p : ℝ²} :
    mirrorθ θ ω p ∈ wedgeS θ S (ω - t) ↔ p ∈ wedgeS θ (mirrorθ θ ω '' S) t := by
  simp only [wedgeS, hpLt, mem_inter_iff, mem_ofPred_eq, inner_mirrorθ_u',
    supportFn_mirrorθ]
  have e1 : al θ ω + π / 2 - al θ (ω - t) = be t := by simp only [al, be]; ring
  have e2 : al θ ω + π / 2 - be (ω - t) = al θ t := by simp only [al, be]; ring
  rw [e1, e2, show al θ ω + π / 2 - al θ t = be (ω - t) by simp only [al, be]; ring,
    show al θ ω + π / 2 - be t = al θ (ω - t) by simp only [al, be]; ring]
  exact and_comm

/-- **Lemma 5.3.3**: `N(RK) = R N(K)`. -/
theorem nicheθ_mirrorθ (θ ω : ℝ) (K : Set ℝ²) :
    nicheθ θ ω (mirrorθ θ ω '' K) = mirrorθ θ ω '' nicheθ θ ω K := by
  ext p
  rw [mem_mirrorθ_image]
  simp only [nicheθ, mem_inter_iff, mem_iUnion₂, mirrorθ_mem_fanθ_iff]
  refine and_congr_right fun _ => ⟨fun ⟨t, ht, hpt⟩ => ⟨ω - t, ⟨by linarith [ht.2],
    by linarith [ht.1]⟩, (mirrorθ_mem_wedgeS_iff K t).2 hpt⟩, fun ⟨s, hs, hps⟩ => ?_⟩
  refine ⟨ω - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  rw [← mirrorθ_mem_wedgeS_iff K (ω - s), sub_sub_cancel]
  exact hps

/-- `a_{RK}(t) = b_K(ω − t)` and `b_{RK}(t) = a_K(ω − t)`. -/
theorem supportFn_mirrorθ_al_be (K : Set ℝ²) (t : ℝ) :
    supportFn (mirrorθ θ ω '' K) (al θ t) = supportFn K (be (ω - t)) ∧
      supportFn (mirrorθ θ ω '' K) (be t) = supportFn K (al θ (ω - t)) := by
  rw [supportFn_mirrorθ, supportFn_mirrorθ]
  constructor <;> congr 1 <;> simp only [al, be] <;> ring

theorem lemma533 : Lemma533 := fun _ _ _ _ hK =>
  ⟨hK.image_mirrorθ, fun t => supportFn_mirrorθ_al_be _ t, nicheθ_mirrorθ _ _ _⟩

end AngledSofa.Acute
