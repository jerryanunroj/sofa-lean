import SofaProof.Obtuse.PatternI.C2076Exp2023Ray

/-!
# The node bounds (20.5)

From Lemma 20.2.1 (`Lem2021`) and Lemmas 7.2.1–7.2.2 (`C2076Exp2023Ray.lean`), the exposed
length `σ^exp` of the side with normal `α(t)` of a polygon cap satisfying (20.4) is bounded at
each node `t ∈ Θ_n`, `δ = θ/n`, `e = εδ`, `T = tan(δ/2)`, `b* = sF_r + T`, by:

* `max(L + e, (L + e + 2T)/2)` with `L = max(0, ℓ⁺, ℓ⁻)` if both neighbors `t ± δ` are nodes
  (the bound `Λ(G_r)` of (20.5));
* the same with `L = max(0, ℓ⁻)` if moreover `b* ≥ ℓ⁺` (the bound `Λ⁺(G_l)`);
* `max(0, ℓ⁺) + e` if `t + δ` is a node and `b* ≤ 0` (the bound `G_r⁻`);
* `e` if the corner is below the floor.

Here `ℓ⁺ = (1 − cos δ − sin δ · sG_r)/sin(θ + δ)` and `ℓ⁻ = (1 − cos δ + sin δ · sG_l)/sin(θ − δ)`.
These are the exact forms of (20.5) before expanding in `δ`; the expansion
`ℓ⁺ = −δG_r + O(δ²)`, `ℓ⁻ = δG_l + O(δ²)`, `2T = δ + O(δ³)` is done in the limit. The mirror
bounds for the sides with normals `β(t)` exchange the roles of the two neighbors.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²}

/-- `ℓ⁺` for the `α`-ray. -/
def lpA (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := (1 - cos δ - sin δ * sGr θ K t) / sin (θ + δ)

/-- `ℓ⁻` for the `α`-ray. -/
def lmA (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := (1 - cos δ + sin δ * sGl θ K t) / sin (θ - δ)

/-- `b* = sF_r + T`. -/
def bsA (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := sFr θ K t + tanH δ

/-- The initial segment protected by the preceding inner `α`-wall, for the `β`-ray. -/
def lpB (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := (1 - cos δ - sin δ * sFl θ K t) / sin (θ + δ)

/-- The initial segment protected by the next inner `α`-wall, for the `β`-ray. -/
def lmB (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := (1 - cos δ + sin δ * sFr θ K t) / sin (θ - δ)

/-- The endpoint protected by the preceding inner `β`-wall, for the `β`-ray. -/
def bsB (θ : ℝ) (K : Set ℝ²) (t δ : ℝ) : ℝ := sGl θ K t + tanH δ

/-- The two-neighbor node bound `max(L + e, (L + e + 2T)/2)`. -/
def nb2 (L e δ : ℝ) : ℝ := max (L + e) ((L + e + 2 * tanH δ) / 2)

theorem normPre_singleton (K : Set ℝ²) (ψ : ℝ) : normPre K {ψ} = edge K ψ := by
  simp [normPre]

/-- `σ^exp ≤ σ`. -/
theorem expLenN_le_edgeLength (hK : IsCompact K) (hne : K.Nonempty) (hcv : Convex ℝ K)
    (n : ℕ) (ψ : ℝ) :
    expLenN θ n K {ψ} ≤ ENNReal.ofReal (edgeLength K ψ) := by
  rw [expLenN, normPre_singleton, ← hausdorffMeasure_edge hK hne hcv]
  exact measure_mono sdiff_subset

theorem sin_ne_zero' (h0 : π / 2 < θ) (hπ : θ < π) : sin θ ≠ 0 :=
  (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) hπ).ne'

theorem one_add_cos_ne_zero' (h0 : π / 2 < θ) (hπ : θ < π) : 1 + cos θ ≠ 0 := by
  have := cos_lt_cos_of_nonneg_of_le_pi (by linarith [pi_pos]) le_rfl hπ
  rw [cos_pi] at this; linarith

section Node

variable (hL : Lem2021) {k : ℕ} {ε : ℝ} (h0 : π / 2 < θ) (h1 : θ ≤ θc) (hπ : θ < π)
  (hK : IsPolyCapO θ (2 ^ (k + 2)) K) (hε : 0 ≤ ε) (hfv : FirstVar204 θ (2 ^ (k + 2)) ε K)
  {t : ℝ} (ht : t ∈ meshO θ (2 ^ (k + 2)))
  (hδ : 0 < sin (θ / 2 ^ (k + 2)))
  (hδp : 0 < sin (θ + θ / 2 ^ (k + 2)))

include hL h0 h1 hπ hK hε hfv ht hδ

include hδp in
/-- The `α`-side bound `Λ(G_r)` of (20.5), in exact form. -/
theorem node_al_both (hm : t - θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2)))
    (hp : t + θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2))) (hδm : 0 < sin (θ - θ / 2 ^ (k + 2))) :
    expLenN θ (2 ^ (k + 2)) K {al θ t} ≤ ENNReal.ofReal (nb2
      (max 0 (max (lpA θ K t (θ / 2 ^ (k + 2))) (lmA θ K t (θ / 2 ^ (k + 2)))))
      (ε * (θ / 2 ^ (k + 2))) (θ / 2 ^ (k + 2))) := by
  set δ := θ / 2 ^ (k + 2)
  have hθ := sin_ne_zero' h0 hπ
  have hc := one_add_cos_ne_zero' h0 hπ
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have he : 0 ≤ ε * δ := mul_nonneg hε (div_nonneg (by linarith [pi_pos]) (by positivity))
  obtain ⟨hU, -⟩ := (hL θ h0 h1 k ε K hK hε hfv t ht).1
  refine m_le_of (σ := edgeLength K (al θ t)) (edgeLength_nonneg hKc hne _)
    (le_max_left _ _) he (expLenN_le_edgeLength hKc hne hK.1.convex _ _) ?_
  refine hU.trans (add_le_add_left ?_ _)
  refine (vol_both (lp := lpA θ K t δ) (lm := lmA θ K t δ) (A := sFl θ K t - tanH δ)
    (B := bsA θ K t δ) ?_).trans (le_of_eq ?_)
  · rintro l ⟨hl0, hl⟩
    refine ⟨hl0, ?_, ?_⟩
    · rcases ray_al_next hθ hc hKc hne hδ (hl _ hp (Or.inr rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lpA, le_div_iff₀ hδp]; linarith)
    · rcases ray_al_prev hθ hc hKc hne hδ (hl _ hm (Or.inl rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lmA, le_div_iff₀ hδm]; linarith)
  · congr 2
    have := sFr_sub_sFl θ K t
    simp only [bsA]; linarith

include hδp in
/-- The `α`-side bound `Λ⁺(G_l)` of (20.5) (when `b* ≥ ℓ⁺`), in exact form. -/
theorem node_al_plus (hm : t - θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2)))
    (hp : t + θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2))) (hδm : 0 < sin (θ - θ / 2 ^ (k + 2)))
    (hb : lpA θ K t (θ / 2 ^ (k + 2)) ≤ bsA θ K t (θ / 2 ^ (k + 2))) :
    expLenN θ (2 ^ (k + 2)) K {al θ t} ≤ ENNReal.ofReal (nb2
      (max 0 (lmA θ K t (θ / 2 ^ (k + 2)))) (ε * (θ / 2 ^ (k + 2))) (θ / 2 ^ (k + 2))) := by
  set δ := θ / 2 ^ (k + 2)
  have hθ := sin_ne_zero' h0 hπ
  have hc := one_add_cos_ne_zero' h0 hπ
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have he : 0 ≤ ε * δ := mul_nonneg hε (div_nonneg (by linarith [pi_pos]) (by positivity))
  obtain ⟨hU, -⟩ := (hL θ h0 h1 k ε K hK hε hfv t ht).1
  refine m_le_of (σ := edgeLength K (al θ t)) (edgeLength_nonneg hKc hne _)
    (le_max_left _ _) he (expLenN_le_edgeLength hKc hne hK.1.convex _ _) ?_
  refine hU.trans (add_le_add_left ?_ _)
  refine (vol_both' (lp := lpA θ K t δ) (lm := lmA θ K t δ) (A := sFl θ K t - tanH δ)
    (B := bsA θ K t δ) hb ?_).trans (le_of_eq ?_)
  · rintro l ⟨hl0, hl⟩
    refine ⟨hl0, ?_, ?_⟩
    · rcases ray_al_next hθ hc hKc hne hδ (hl _ hp (Or.inr rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lpA, le_div_iff₀ hδp]; linarith)
    · rcases ray_al_prev hθ hc hKc hne hδ (hl _ hm (Or.inl rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lmA, le_div_iff₀ hδm]; linarith)
  · congr 2
    have := sFr_sub_sFl θ K t
    simp only [bsA]; linarith

include hδp in
/-- The `α`-side bound `G_r⁻` of (20.5) (next neighbor, `b* ≤ 0`), in exact form. -/
theorem node_al_minus (hp : t + θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2)))
    (hb : bsA θ K t (θ / 2 ^ (k + 2)) ≤ 0) :
    expLenN θ (2 ^ (k + 2)) K {al θ t} ≤
      ENNReal.ofReal (max 0 (lpA θ K t (θ / 2 ^ (k + 2))) + ε * (θ / 2 ^ (k + 2))) := by
  set δ := θ / 2 ^ (k + 2)
  have hθ := sin_ne_zero' h0 hπ
  have hc := one_add_cos_ne_zero' h0 hπ
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have he : 0 ≤ ε * δ := mul_nonneg hε (div_nonneg (by linarith [pi_pos]) (by positivity))
  obtain ⟨hU, -⟩ := (hL θ h0 h1 k ε K hK hε hfv t ht).1
  rw [ENNReal.ofReal_add (le_max_left _ _) he]
  refine hU.trans (add_le_add_left ?_ _)
  refine vol_one (lp := lpA θ K t δ) (B := bsA θ K t δ) hb ?_
  rintro l ⟨hl0, hl⟩
  refine ⟨hl0, ?_⟩
  rcases ray_al_next hθ hc hKc hne hδ (hl _ hp (Or.inr rfl)) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [lpA, le_div_iff₀ hδp]; linarith)

omit hδ in
/-- Below the floor (Lemma 20.2.1). -/
theorem node_al_low (hq : cornerH θ K t < 0) :
    expLenN θ (2 ^ (k + 2)) K {al θ t} ≤ ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))) :=
  (hL θ h0 h1 k ε K hK hε hfv t ht).1.2 hq

include hδp in
/-- The `β`-side bound `Λ(F_l)`, in exact form. -/
theorem node_be_both (hm : t - θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2)))
    (hp : t + θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2))) (hδm : 0 < sin (θ - θ / 2 ^ (k + 2))) :
    expLenN θ (2 ^ (k + 2)) K {be t} ≤ ENNReal.ofReal (nb2
      (max 0 (max (lpB θ K t (θ / 2 ^ (k + 2))) (lmB θ K t (θ / 2 ^ (k + 2)))))
      (ε * (θ / 2 ^ (k + 2))) (θ / 2 ^ (k + 2))) := by
  set δ := θ / 2 ^ (k + 2)
  have hθ := sin_ne_zero' h0 hπ
  have hc := one_add_cos_ne_zero' h0 hπ
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have he : 0 ≤ ε * δ := mul_nonneg hε (div_nonneg (by linarith [pi_pos]) (by positivity))
  obtain ⟨hU, -⟩ := (hL θ h0 h1 k ε K hK hε hfv t ht).2
  refine m_le_of (σ := edgeLength K (be t)) (edgeLength_nonneg hKc hne _)
    (le_max_left _ _) he (expLenN_le_edgeLength hKc hne hK.1.convex _ _) ?_
  refine hU.trans (add_le_add_left ?_ _)
  refine (vol_both (lp := lpB θ K t δ) (lm := lmB θ K t δ) (A := sGr θ K t - tanH δ)
    (B := bsB θ K t δ) ?_).trans (le_of_eq ?_)
  · rintro l ⟨hl0, hl⟩
    refine ⟨hl0, ?_, ?_⟩
    · rcases ray_be_prev hθ hc hKc hne hδ (hl _ hm (Or.inl rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lpB, le_div_iff₀ hδp]; linarith)
    · rcases ray_be_next hθ hc hKc hne hδ (hl _ hp (Or.inr rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lmB, le_div_iff₀ hδm]; linarith)
  · congr 2
    have := sGr_sub_sGl θ K t
    simp only [bsB]; linarith

include hδp in
/-- The `β`-side bound `Λ⁺(F_r)` (when `b*_β ≥ ℓ⁺_β`), in exact form. -/
theorem node_be_plus (hm : t - θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2)))
    (hp : t + θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2))) (hδm : 0 < sin (θ - θ / 2 ^ (k + 2)))
    (hb : lpB θ K t (θ / 2 ^ (k + 2)) ≤ bsB θ K t (θ / 2 ^ (k + 2))) :
    expLenN θ (2 ^ (k + 2)) K {be t} ≤ ENNReal.ofReal (nb2
      (max 0 (lmB θ K t (θ / 2 ^ (k + 2)))) (ε * (θ / 2 ^ (k + 2))) (θ / 2 ^ (k + 2))) := by
  set δ := θ / 2 ^ (k + 2)
  have hθ := sin_ne_zero' h0 hπ
  have hc := one_add_cos_ne_zero' h0 hπ
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have he : 0 ≤ ε * δ := mul_nonneg hε (div_nonneg (by linarith [pi_pos]) (by positivity))
  obtain ⟨hU, -⟩ := (hL θ h0 h1 k ε K hK hε hfv t ht).2
  refine m_le_of (σ := edgeLength K (be t)) (edgeLength_nonneg hKc hne _)
    (le_max_left _ _) he (expLenN_le_edgeLength hKc hne hK.1.convex _ _) ?_
  refine hU.trans (add_le_add_left ?_ _)
  refine (vol_both' (lp := lpB θ K t δ) (lm := lmB θ K t δ) (A := sGr θ K t - tanH δ)
    (B := bsB θ K t δ) hb ?_).trans (le_of_eq ?_)
  · rintro l ⟨hl0, hl⟩
    refine ⟨hl0, ?_, ?_⟩
    · rcases ray_be_prev hθ hc hKc hne hδ (hl _ hm (Or.inl rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lpB, le_div_iff₀ hδp]; linarith)
    · rcases ray_be_next hθ hc hKc hne hδ (hl _ hp (Or.inr rfl)) with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [lmB, le_div_iff₀ hδm]; linarith)
  · congr 2
    have := sGr_sub_sGl θ K t
    simp only [bsB]; linarith

include hδp in
/-- The `β`-side bound `F_l⁻` (previous neighbor, `b*_β ≤ 0`), in exact form. -/
theorem node_be_minus (hm : t - θ / 2 ^ (k + 2) ∈ meshO θ (2 ^ (k + 2)))
    (hb : bsB θ K t (θ / 2 ^ (k + 2)) ≤ 0) :
    expLenN θ (2 ^ (k + 2)) K {be t} ≤
      ENNReal.ofReal (max 0 (lpB θ K t (θ / 2 ^ (k + 2))) + ε * (θ / 2 ^ (k + 2))) := by
  set δ := θ / 2 ^ (k + 2)
  have hθ := sin_ne_zero' h0 hπ
  have hc := one_add_cos_ne_zero' h0 hπ
  have hKc := hK.1.isCompact
  have hne := hK.1.nonempty
  have he : 0 ≤ ε * δ := mul_nonneg hε (div_nonneg (by linarith [pi_pos]) (by positivity))
  obtain ⟨hU, -⟩ := (hL θ h0 h1 k ε K hK hε hfv t ht).2
  rw [ENNReal.ofReal_add (le_max_left _ _) he]
  refine hU.trans (add_le_add_left ?_ _)
  refine vol_one (lp := lpB θ K t δ) (B := bsB θ K t δ) hb ?_
  rintro l ⟨hl0, hl⟩
  refine ⟨hl0, ?_⟩
  rcases ray_be_prev hθ hc hKc hne hδ (hl _ hm (Or.inl rfl)) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [lpB, le_div_iff₀ hδp]; linarith)

omit hδ in
theorem node_be_low (hq : cornerH θ K t < 0) :
    expLenN θ (2 ^ (k + 2)) K {be t} ≤ ENNReal.ofReal (ε * (θ / 2 ^ (k + 2))) :=
  (hL θ h0 h1 k ε K hK hε hfv t ht).2.2 hq

end Node

end AngledSofa.Obtuse.PatternI.C2076.E2023
