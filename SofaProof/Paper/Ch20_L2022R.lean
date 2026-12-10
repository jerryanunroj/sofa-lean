import SofaProof.Obtuse.PatternI.C2076Lem2022

/-!
# Lemma 20.2.2 (persistence of exposed length), on the full obtuse range `π/2 < θ < π`

`Lem2022` (`C2076Props.lean`) states Lemma 20.2.2 for `π/2 < θ ≤ θc`. Its proof (`lem2022`,
`C2076Lem2022.lean`) uses `θ ≤ θc` only to get `θ < π`. Here we state the lemma with the
hypothesis `π/2 < θ < π` (`Lem2022R`) and prove it by the same argument (`lem2022R`, the proof
of `lem2022` with `θ < π` as the hypothesis).

"Suppose polygon caps `K_i` converge to a cap `K` with interior. For every open set `V` of
normals, `σ_{K,exp}(V) ≤ liminf_i σ_{K_i,exp}(V)`." For the polygons, `N_{n_i}` is used in the
definition of the exposed measure.

## Main statements

* `Lem2022R`, `lem2022R : Lem2022R`: **Lemma 20.2.2** for `π/2 < θ < π`.
* `lem2022_of_lem2022R`: it implies the repository's `Lem2022`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric L2022
open scoped RealInnerProductSpace ENNReal

/-- **Lemma 20.2.2** (persistence of exposed length) for `π/2 < θ < π`: the statement of
`Lem2022` with `θ < π` in place of `θ ≤ θc`. -/
def Lem2022R : Prop :=
  ∀ θ : ℝ, π / 2 < θ → θ < π → ∀ (k : ℕ → ℕ) (Ks : ℕ → Set ℝ²) (K : Set ℝ²),
    (∀ i, IsPolyCapO θ (2 ^ (k i + 2)) (Ks i)) → IsCapI θ K → (interior K).Nonempty →
    Tendsto (fun i => Metric.hausdorffDist (Ks i) K) atTop (𝓝 0) →
    ∀ V : Set ℝ, IsOpen V →
      expLen θ K V ≤ liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) V) atTop

/-- **Lemma 20.2.2** (persistence of exposed length), for `π/2 < θ < π`. -/
theorem lem2022R : Lem2022R := by
  intro θ hθ1 hθπ k Ks K hKs hK hint hlim V hV
  have hθ0 : 0 ≤ θ := by linarith [pi_pos]
  have hc : 0 < 1 + cos θ := by
    have := cos_lt_cos_of_nonneg_of_le_pi hθ0 le_rfl hθπ
    rw [cos_pi] at this; linarith
  have hKc := hK.isCompact
  have hne : K.Nonempty := hK.nonempty
  set N := nicheI θ K
  set Bdry := normPre K (Icc 0 (2 * π))
  set Bd := normPre K (badC V)
  have hBd : IsCompact Bd := isCompact_normPre hKc hne (isCompact_badC hV)
  set Dm : ℕ → Set ℝ² := fun m =>
    Bdry ∩ ({x | ∀ y ∈ Bd, 1 / ((m : ℝ) + 1) ≤ dist x y} ∩
      {x | ∀ y ∈ N, 1 / ((m : ℝ) + 1) ≤ dist x y}) with hDmdef
  have hDmc : ∀ m, IsCompact (Dm m) := fun m =>
    (isCompact_normPre hKc hne isCompact_Icc).inter_right
      ((isClosed_farFrom _ _).inter (isClosed_farFrom _ _))
  have hmono : Monotone Dm := by
    intro m m' hmm' x hx
    have hle : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmm' 1)
    exact ⟨hx.1, fun y hy => hle.trans (hx.2.1 y hy), fun y hy => hle.trans (hx.2.2 y hy)⟩
  -- the corners
  set Cor := {p : ℝ² | ∃ a b : ℝ, p ∈ edge K a ∧ p ∈ edge K b ∧ ∀ k : ℤ, b + k * (2 * π) ≠ a}
  have hCor : μH[1] Cor = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℝ² (d := 1) one_pos
    exact (countable_corners hKc hint).measure_zero _
  -- the exposed boundary with normals in `V` is covered
  have hcover : normPre K V \ closure N ⊆ (⋃ m, Dm m) ∪ Cor := by
    rintro x ⟨hxV, hxN⟩
    obtain ⟨ψ, hψV, hxψ⟩ := mem_iUnion₂.1 hxV
    by_cases hxBd : x ∈ Bd
    · right
      obtain ⟨ψ', hψ', hxψ'⟩ := mem_iUnion₂.1 hxBd
      refine ⟨ψ, ψ', hxψ, hxψ', fun j hj => ?_⟩
      exact hψ'.2 j (hj ▸ hψV)
    · left
      obtain ⟨j, hj⟩ := exists_int_add_mem_Ico ψ
      have hxB : x ∈ Bdry :=
        mem_iUnion₂.2 ⟨_, Ico_subset_Icc_self hj, by rw [edge_add_int_mul]; exact hxψ⟩
      obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_farFrom (S := Bd) (by rwa [hBd.isClosed.closure_eq])
      obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_farFrom hxN
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min hρ₁ hρ₂)
      refine mem_iUnion.2 ⟨m, hxB, fun y hy => ?_, fun y hy => ?_⟩
      · exact (hm.le.trans (min_le_left _ _)).trans (h₁ y hy)
      · exact (hm.le.trans (min_le_right _ _)).trans (h₂ y hy)
  -- each compact piece
  have hpiece : ∀ m, μH[1] (Dm m) ≤
      liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) V) atTop := by
    intro m
    refine le_liminf_of_compact hθ0 hc (fun i => (hKs i).1.isCompact)
      (fun i => (hKs i).1.convex) (fun i => (hKs i).1.nonempty) hKc hint hlim hV (hDmc m)
      ?_ ?_ ?_ (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)) ?_
    · intro x hx
      obtain ⟨ψ, -, hxψ⟩ := mem_iUnion₂.1 hx.1
      exact hxψ.1
    · intro x hx
      obtain ⟨ψ, -, hxψ⟩ := mem_iUnion₂.1 hx.1
      exact ⟨ψ, hxψ⟩
    · intro x hx ψ hψ hxψ
      have := hx.2.1 x (mem_iUnion₂.2 ⟨ψ, hψ, hxψ⟩)
      rw [dist_self] at this
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · exact fun x hx => hx.2.2
  calc expLen θ K V = μH[1] (normPre K V \ closure N) := rfl
    _ ≤ μH[1] ((⋃ m, Dm m) ∪ Cor) := measure_mono hcover
    _ ≤ μH[1] (⋃ m, Dm m) + μH[1] Cor := measure_union_le _ _
    _ = ⨆ m, μH[1] (Dm m) := by rw [hCor, add_zero, hmono.measure_iUnion]
    _ ≤ liminf (fun i => expLenN θ (2 ^ (k i + 2)) (Ks i) V) atTop := iSup_le hpiece

/-- `Lem2022R` contains the repository's statement `Lem2022` (`θ ≤ θc` gives `θ < π`). -/
theorem lem2022_of_lem2022R (h : Lem2022R) : Lem2022 := fun θ h0 h1 =>
  h θ h0 (h1.trans_lt (θc_lt_θq.trans θq_lt_pi))

end AngledSofa.Obtuse.PatternI.C2076
