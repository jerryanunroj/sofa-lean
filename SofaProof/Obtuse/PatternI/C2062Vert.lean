import SofaProof.Obtuse.PatternI.C2076Len1
import SofaProof.Obtuse.PatternI.C2062Meas

/-!
# Vertices of a convex body are countable (for Lemma 20.6.2)

The proof of Lemma 20.6.2 begins: "All but countably many points of `∂K` have a unique outer
normal." Here we prove this. A point with two outer normals that are not congruent modulo `2π`
has a whole closed arc `[a, b]` of normals with `a < b < a + π` (the normal cone is convex,
`C2076.mem_edge_of_mem_two`, and contains no opposite pair, `C2076.not_mem_edge_add_pi`). At a
rational `r ∈ (a, b)` the face `e_K(r)` is then the single point `p`. So these points lie in the
countable union of the subsingletons `{p | e_K(r) = {p}}`, `r ∈ ℚ`.

## Main definitions

* `C2062.multiNormal K`: the points of `K` with two non-congruent outer normals.

## Main statements

* `C2062.edge_add_int_mul`: `e_K(t + 2πk) = e_K(t)`.
* `C2062.countable_multiNormal`: `multiNormal K` is countable for a compact convex `K` with
  interior.
* `C2062.unique_normal_of_not_mem`: off `multiNormal K`, a point of `e_K(ν)` has `ν` as its only
  outer normal modulo `2π`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2062

open Real Set Sofa MeasureTheory AngledSofa.Obtuse.PatternI.C2076
open scoped RealInnerProductSpace EuclideanGeometry

variable {K : Set ℝ²}

theorem edge_add_int_mul (K : Set ℝ²) (t : ℝ) (k : ℤ) :
    edge K (t + 2 * π * k) = edge K t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show t + 2 * π * ((n : ℤ) + 1 : ℤ) = t + 2 * π * (n : ℤ) + 2 * π by push_cast; ring,
      edge_add_two_pi, ih]
  | pred n ih =>
    rw [← ih, show t + 2 * π * (-(n : ℤ) : ℤ) = t + 2 * π * (-(n : ℤ) - 1 : ℤ) + 2 * π by
      push_cast; ring, edge_add_two_pi]

/-- The points with two outer normals that are not congruent modulo `2π`. -/
def multiNormal (K : Set ℝ²) : Set ℝ² :=
  {p | ∃ ψ₁ ψ₂ : ℝ, p ∈ edge K ψ₁ ∧ p ∈ edge K ψ₂ ∧ ¬ ∃ k : ℤ, ψ₂ = ψ₁ + 2 * π * k}

/-- `u_φ = cos(φ − r) u_r + sin(φ − r) v_r`. -/
theorem u_eq_cos_sin (φ r : ℝ) : u φ = cos (φ - r) • u r + sin (φ - r) • v r := by
  refine ext_two ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u_coord_zero, u_coord_one,
      v_coord_zero, v_coord_one, cos_sub, sin_sub]
  · linear_combination (-cos φ) * sin_sq_add_cos_sq r
  · linear_combination (-sin φ) * sin_sq_add_cos_sq r

theorem eq_zero_of_inner_u_v {d : ℝ²} {r : ℝ} (h1 : ⟪d, u r⟫ = 0) (h2 : ⟪d, v r⟫ = 0) :
    d = 0 := by
  have e1 : d 0 * cos r + d 1 * sin r = 0 := by
    have := h1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, u_coord_zero, u_coord_one] at this
    linarith
  have e2 : -(d 0 * sin r) + d 1 * cos r = 0 := by
    have := h2
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      star_trivial, v_coord_zero, v_coord_one] at this
    linarith
  have hs := sin_sq_add_cos_sq r
  refine ext_two ?_ ?_
  · show d 0 = 0
    linear_combination cos r * e1 - sin r * e2 - d 0 * hs
  · show d 1 = 0
    linear_combination sin r * e1 + cos r * e2 - d 1 * hs

/-- A point with a nondegenerate closed arc `[a, b]` of normals is the whole face at every
interior normal. -/
theorem edge_eq_singleton_of_arc (hK : IsCompact K) {p : ℝ²} {a b r : ℝ}
    (hab : ∀ φ ∈ Icc a b, p ∈ edge K φ) (hr : r ∈ Ioo a b) : edge K r = {p} := by
  refine Subset.antisymm (fun p' hp' => ?_) (singleton_subset_iff.2 (hab r (Ioo_subset_Icc_self hr)))
  have hpr := hab r (Ioo_subset_Icc_self hr)
  set d := p' - p
  have hdu : ⟪d, u r⟫ = 0 := by
    simp only [d, inner_sub_left]; rw [hp'.2, hpr.2, sub_self]
  have hle : ∀ φ ∈ Icc a b, sin (φ - r) * ⟪d, v r⟫ ≤ 0 := by
    intro φ hφ
    have hpφ := hab φ hφ
    have h1 : ⟪p', u φ⟫ ≤ ⟪p, u φ⟫ := by rw [hpφ.2]; exact le_supportFn hK hp'.1 φ
    have : ⟪d, u φ⟫ = sin (φ - r) * ⟪d, v r⟫ := by
      rw [u_eq_cos_sin φ r, inner_add_right, inner_smul_right, inner_smul_right, hdu, mul_zero,
        zero_add]
    rw [← this]
    simp only [d, inner_sub_left]; linarith
  set η := min (min (r - a) (b - r) / 2) 1
  have hη : 0 < η := by
    simp only [η]; have := lt_min (sub_pos.2 hr.1) (sub_pos.2 hr.2)
    exact lt_min (by linarith) one_pos
  have hη0 : η ≤ min (r - a) (b - r) / 2 := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη2 : min (r - a) (b - r) ≤ r - a := min_le_left _ _
  have hη3 : min (r - a) (b - r) ≤ b - r := min_le_right _ _
  have hs : 0 < sin η := sin_pos_of_pos_of_lt_pi hη (by linarith [pi_gt_three])
  have h1 := hle (r + η) ⟨by linarith, by linarith⟩
  have h2 := hle (r - η) ⟨by linarith, by linarith⟩
  rw [show r + η - r = η by ring] at h1
  rw [show r - η - r = -η by ring, sin_neg] at h2
  have hdv : ⟪d, v r⟫ = 0 := by nlinarith
  have := eq_zero_of_inner_u_v hdu hdv
  rw [mem_singleton_iff]
  exact sub_eq_zero.1 this

/-- **The vertices are countable** (proof of Lemma 20.6.2): the points of a compact convex body
with interior having two non-congruent outer normals form a countable set. -/
theorem countable_multiNormal (hK : IsCompact K) (hint : (interior K).Nonempty) :
    (multiNormal K).Countable := by
  have hsub : multiNormal K ⊆ ⋃ r : ℚ, {p | edge K r = {p}} := by
    rintro p ⟨ψ₁, ψ₂, h1, h2, hk⟩
    set ψ := toIcoMod two_pi_pos ψ₁ ψ₂
    have hψ : ψ ∈ Ico ψ₁ (ψ₁ + 2 * π) := toIcoMod_mem_Ico two_pi_pos ψ₁ ψ₂
    have he : ψ₂ = ψ + 2 * π * (toIcoDiv two_pi_pos ψ₁ ψ₂ : ℤ) := by
      have := toIcoMod_add_toIcoDiv_zsmul two_pi_pos ψ₁ ψ₂
      rw [zsmul_eq_mul] at this
      linear_combination -this
    have h2' : p ∈ edge K ψ := by rw [he, edge_add_int_mul] at h2; exact h2
    have hne : ψ ≠ ψ₁ := by
      intro h
      obtain ⟨k, hk'⟩ : ∃ k : ℤ, ψ₂ = ψ + 2 * π * k := ⟨_, he⟩
      exact hk ⟨k, by rw [hk', h]⟩
    have hlt : ψ₁ < ψ := lt_of_le_of_ne hψ.1 hne.symm
    -- an arc `[a, b]` of normals, `a < b`, `b − a < π`
    obtain ⟨a, b, hab, hba, ha, hb⟩ : ∃ a b : ℝ, a < b ∧ b - a < π ∧ p ∈ edge K a ∧ p ∈ edge K b := by
      rcases lt_trichotomy (ψ - ψ₁) π with h | h | h
      · exact ⟨ψ₁, ψ, hlt, h, h1, h2'⟩
      · exact (not_mem_edge_add_pi hK hint h1 (by rwa [show ψ₁ + π = ψ by linarith])).elim
      · refine ⟨ψ, ψ₁ + 2 * π, by linarith [hψ.2], by linarith, h2', ?_⟩
        rwa [edge_add_two_pi]
    have harc : ∀ φ ∈ Icc a b, p ∈ edge K φ := fun φ hφ =>
      mem_edge_of_mem_two hK ha hb hφ.1 hφ.2 hba
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hab
    exact mem_iUnion.2 ⟨r, edge_eq_singleton_of_arc hK harc ⟨hr1, hr2⟩⟩
  refine (countable_iUnion fun r => ?_).mono hsub
  refine Subsingleton.countable fun p hp p' hp' => ?_
  have : p ∈ ({p'} : Set ℝ²) := by rw [← (show edge K r = {p'} from hp')]; rw [hp]; rfl
  exact this

/-- Off `multiNormal K`, a point of `e_K(ν)` has `ν` as its only outer normal modulo `2π`. -/
theorem unique_normal_of_not_mem {p : ℝ²} {ν : ℝ} (hp : p ∈ edge K ν) (hm : p ∉ multiNormal K) :
    ∀ ψ : ℝ, p ∈ edge K ψ ↔ ∃ k : ℤ, ψ = ν + 2 * π * k := by
  intro ψ
  constructor
  · intro h
    by_contra hk
    exact hm ⟨ν, ψ, hp, h, hk⟩
  · rintro ⟨k, rfl⟩
    rwa [edge_add_int_mul]

/-- The vertices have length zero. -/
theorem hausdorff_multiNormal (hK : IsCompact K) (hint : (interior K).Nonempty) :
    Measure.hausdorffMeasure 1 (multiNormal K) = 0 :=
  hausdorff_countable (countable_multiNormal hK hint)

end AngledSofa.Obtuse.PatternI.C2062
