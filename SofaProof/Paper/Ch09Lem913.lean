import SofaProof.Acute.Conc96Cap

/-!
# Lemma 9.1.3: characterization of θ-caps

**Lemma 9.1.3.** A convex body `K` is a θ-cap if and only if `K ⊆ P`, `h_K(π/2) = 1`,
`h_K(3π/2) = 0` and `σ_K(S¹ ∖ N) = 0`. Consequently the θ-caps form a convex domain.

Here `0 < θ ≤ π/2` (Part II), a θ-cap is `Acute.IsCapθ θ θ K` (Definition 5.3.1 with `ω = θ`),
`P = {0 ≤ p₂ ≤ 1}` (`Hstrip`), `N = J ∪ {3π/2}` with `J = capJ θ θ = [α(0), β(θ)]`, and
`σ_K` is sofa-formal's surface area measure `Sofa.sigmaK K`, a measure on `ℝ` that is
`2π`-periodic. We read `S¹` as the window `(−π/2, 3π/2]`, so `σ_K(S¹ ∖ N) = 0` is
`σ_K((−π/2, 3π/2] ∖ N) = 0`. The convex domain statement is `isCapθ_mix`: Minkowski combinations
`(1 − λ)K + λL` (`Sofa.mix`) of θ-caps are θ-caps.

## Proof (as printed)

The floor and the directions in `J` leave two gaps, `(β(θ), 3π/2)` and `(−π/2, α(0))`, of length
`π − θ < π`. By Lemma 2.3.4 the intersection condition holds exactly when `σ_K` gives no mass to
the gaps. Here we use the two halves of Lemma 2.3.4 that are needed:

* If the support lines at the ends of a gap meet at a point of `K`, then `σ_K` vanishes on the
  gap (`Acute.Conc96.sigmaK_Ioo_eq_zero_of_wedge`). For a θ-cap the two lower corners are such
  points (`Acute.Conc96.sigmaK_Ioo_be_three_pi_div_two`, `sigmaK_Ioo_neg_pi_div_two_al`).
* If `σ_K` vanishes on a gap `(a, b)`, then `v⁺_K` is constant on `[a, b)`
  (Proposition 2.3.2, `Sofa.vtxP_sub_eq_setIntegral`), so the end inequalities imply every
  inequality in the gap (`le_supportFn_of_gap`).

For the convex domain, `K ⊆ P` is preserved since `P` is convex, and `h` and `σ` are affine
under Minkowski combinations (Lemma 9.1.2: `Sofa.supportFn_mix`, `Sofa.sigmaK_mix`).

## Main statements

* `Acute.le_supportFn_of_gap`: the gap half of Lemma 2.3.4.
* `Acute.lem913`: Lemma 9.1.3.
* `Acute.isCapθ_mix`: the θ-caps form a convex domain.
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ : ℝ} {K : Set ℝ²}

/-! ## A gap without mass -/

/-- **Lemma 2.3.4** (one direction). If `σ_K((a, b)) = 0` with `a < b < a + π`, every point
satisfying the support inequalities at `a` and `b` satisfies those at all `ψ ∈ [a, b]`. -/
theorem le_supportFn_of_gap (hK : IsCompact K) (hne : K.Nonempty) {a b : ℝ} (hab : a < b)
    (hba : b - a < π) (hσ : sigmaK K (Ioo a b) = 0) {p : ℝ²} (ha : ⟪p, u a⟫ ≤ supportFn K a)
    (hb : ⟪p, u b⟫ ≤ supportFn K b) {ψ : ℝ} (hψ : ψ ∈ Icc a b) :
    ⟪p, u ψ⟫ ≤ supportFn K ψ := by
  set V := vtxP K a with hV
  -- `v⁺` is constant on `[a, b)`
  have hconst : ∀ t ∈ Ico a b, vtxP K t = V := by
    intro t ht
    have h := vtxP_sub_eq_setIntegral hK hne ht.1
    have h0 : sigmaK K (Ioc a t) = 0 :=
      measure_mono_null (fun x (hx : x ∈ Ioc a t) => (⟨hx.1, hx.2.trans_lt ht.2⟩ : x ∈ Ioo a b)) hσ
    rw [setIntegral_measure_zero _ h0] at h
    exact sub_eq_zero.1 h
  -- hence `h_K = ⟪V, u_·⟫` on `[a, b]`
  have hsupp : ∀ t ∈ Icc a b, supportFn K t = ⟪V, u t⟫ := by
    have hcl : IsClosed {t | supportFn K t = ⟪V, u t⟫} :=
      isClosed_eq (continuous_supportFn hK hne) (continuous_const.inner continuous_u)
    have hsub : Ico a b ⊆ {t | supportFn K t = ⟪V, u t⟫} := fun t ht => by
      show supportFn K t = ⟪V, u t⟫
      rw [← hconst t ht, inner_vtxP_u]
    have := closure_minimal hsub hcl
    rwa [closure_Ico hab.ne] at this
  rw [hsupp a ⟨le_rfl, hab.le⟩] at ha
  rw [hsupp b ⟨hab.le, le_rfl⟩] at hb
  rw [hsupp ψ hψ]
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) hba
  have h1 : 0 ≤ sin (b - ψ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.2]) (by linarith [hψ.1])
  have h2 : 0 ≤ sin (ψ - a) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hψ.1]) (by linarith [hψ.2])
  have e1 := Conc96.sin_mul_inner_u p a b ψ
  have e2 := Conc96.sin_mul_inner_u V a b ψ
  have : sin (b - a) * ⟪p, u ψ⟫ ≤ sin (b - a) * ⟪V, u ψ⟫ := by
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_left ha h1, mul_le_mul_of_nonneg_left hb h2]
  exact le_of_mul_le_mul_left this hs

/-! ## Periodicity -/

theorem u_toIcoMod (t : ℝ) : u (toIcoMod two_pi_pos (-(π / 2)) t) = u t := by
  have e := toIcoMod_add_toIcoDiv_zsmul two_pi_pos (-(π / 2)) t
  set k := toIcoDiv two_pi_pos (-(π / 2)) t
  set t' := toIcoMod two_pi_pos (-(π / 2)) t
  have hc : cos (t' + k • (2 * π)) = cos t' := (cos_periodic.zsmul k) t'
  have hs : sin (t' + k • (2 * π)) = sin t' := (sin_periodic.zsmul k) t'
  rw [e] at hc hs
  ext i; fin_cases i
  · simp [u, hc]
  · simp [u, hs]

theorem supportFn_toIcoMod (S : Set ℝ²) (t : ℝ) :
    supportFn S (toIcoMod two_pi_pos (-(π / 2)) t) = supportFn S t := by
  unfold supportFn proj; rw [u_toIcoMod]

/-! ## Lemma 9.1.3 -/

/-- `J = [α(0), β(θ)]` for a full turn. -/
theorem capJ_self_eq (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) : capJ θ θ = Icc (al θ 0) (be θ) := by
  refine Subset.antisymm (capJ_subset_Icc ⟨hθ0, hθ1, hθ0, le_rfl⟩) ?_
  rintro ψ ⟨h1, h2⟩
  simp only [al, be] at h1 h2
  rcases le_or_gt ψ (π / 2) with h | h
  · exact Or.inl ⟨ψ - (π / 2 - θ), ⟨by linarith, by linarith⟩, by simp only [al]; ring⟩
  · exact Or.inr ⟨ψ - π / 2, ⟨by linarith, by linarith⟩, by simp only [be]; ring⟩

/-- The two gaps of `N` in the window `(−π/2, 3π/2]`. -/
theorem window_sdiff_N (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) :
    Ioc (-(π / 2)) (3 * π / 2) \ (capJ θ θ ∪ {3 * π / 2}) =
      Ioo (-(π / 2)) (al θ 0) ∪ Ioo (be θ) (3 * π / 2) := by
  rw [capJ_self_eq hθ0 hθ1]
  ext ψ
  simp only [Set.mem_sdiff, mem_Ioc, mem_union, mem_Icc, mem_singleton_iff, mem_Ioo]
  have hab : al θ 0 < be θ := by simp only [al, be]; linarith
  have hpa : -(π / 2) < al θ 0 := by simp only [al]; linarith
  have hpb : be θ < 3 * π / 2 := by simp only [be]; linarith
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases h4 : ψ < al θ 0
    · exact Or.inl ⟨h1, h4⟩
    · right
      refine ⟨?_, lt_of_le_of_ne h2 fun h => h3 (Or.inr h)⟩
      by_contra h5
      exact h3 (Or.inl ⟨not_lt.1 h4, not_lt.1 h5⟩)
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨⟨h1, by linarith⟩, ?_⟩
      rintro (⟨h3, -⟩ | h3) <;> linarith
    · refine ⟨⟨by linarith, h2.le⟩, ?_⟩
      rintro (⟨-, h3⟩ | h3) <;> linarith

/-- **Lemma 9.1.3.** Let `0 < θ ≤ π/2`. A convex body `K` is a θ-cap if and only if `K ⊆ P`,
`h_K(π/2) = 1`, `h_K(3π/2) = 0` and `σ_K(S¹ ∖ N) = 0`, with `N = J ∪ {3π/2}` and `S¹` the
window `(−π/2, 3π/2]`. -/
theorem lem913 (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) (hconv : Convex ℝ K) (hKc : IsCompact K)
    (hne : K.Nonempty) :
    IsCapθ θ θ K ↔ K ⊆ Hstrip ∧ supportFn K (π / 2) = 1 ∧ supportFn K (3 * π / 2) = 0 ∧
      sigmaK K (Ioc (-(π / 2)) (3 * π / 2) \ (capJ θ θ ∪ {3 * π / 2})) = 0 := by
  have hS : Setup θ θ := ⟨hθ0, hθ1, hθ0, le_rfl⟩
  rw [window_sdiff_N hθ0 hθ1]
  constructor
  · intro hK
    refine ⟨by simpa using hK.subset_Pθ, hK.supp_top, hK.supp_floor, ?_⟩
    exact measure_union_null (Conc96.sigmaK_Ioo_neg_pi_div_two_al hθ0 hθ1 hK)
      (Conc96.sigmaK_Ioo_be_three_pi_div_two hθ0 hθ1 hK)
  · rintro ⟨hsub, htop, hfloor, hσ⟩
    have hσ1 : sigmaK K (Ioo (-(π / 2)) (al θ 0)) = 0 :=
      measure_mono_null subset_union_left hσ
    have hσ2 : sigmaK K (Ioo (be θ) (3 * π / 2)) = 0 :=
      measure_mono_null subset_union_right hσ
    have hneg : supportFn K (-(π / 2)) = 0 := by
      have h2 := supportFn_add_two_pi K (-(π / 2))
      rwa [show -(π / 2) + 2 * π = 3 * π / 2 by ring, hfloor, eq_comm] at h2
    rw [isCapθ_iff hS]
    refine ⟨hconv, hKc, hne, by simpa using hsub, htop, by rw [al_self]; exact htop, ?_⟩
    apply Subset.antisymm
    · exact subset_inter (by simpa using hsub) (subset_iInter₂ fun φ _ =>
        subset_hpLe_supportFn hKc φ)
    · rintro p ⟨hpP, hpJ⟩
      have hpJ' : ∀ φ ∈ Icc (al θ 0) (be θ), ⟪p, u φ⟫ ≤ supportFn K φ := by
        intro φ hφ
        rw [← capJ_self_eq hθ0 hθ1] at hφ
        exact mem_iInter₂.1 hpJ φ hφ
      rw [Pθ_self] at hpP
      have hp1 : 0 ≤ p 1 := hpP.1
      have hfl : ⟪p, u (3 * π / 2)⟫ ≤ supportFn K (3 * π / 2) := by
        rw [inner_u_three_pi_div_two, hfloor]; linarith
      have hfl' : ⟪p, u (-(π / 2))⟫ ≤ supportFn K (-(π / 2)) := by
        rw [hneg, inner_eq, u_coord_zero, u_coord_one, cos_neg, sin_neg, cos_pi_div_two,
          sin_pi_div_two]
        linarith
      have hal : al θ 0 ∈ Icc (al θ 0) (be θ) := ⟨le_rfl, by simp only [al, be]; linarith⟩
      have hbe : be θ ∈ Icc (al θ 0) (be θ) := ⟨by simp only [al, be]; linarith, le_rfl⟩
      refine mem_of_forall_inner_le_supportFn hKc hconv hne fun t => ?_
      rw [← u_toIcoMod t, ← supportFn_toIcoMod K t]
      set t' := toIcoMod two_pi_pos (-(π / 2)) t
      have ht' : t' ∈ Ico (-(π / 2)) (-(π / 2) + 2 * π) := toIcoMod_mem_Ico _ _ _
      rcases le_or_gt t' (al θ 0) with h1 | h1
      · exact le_supportFn_of_gap hKc hne (by simp only [al]; linarith)
          (by simp only [al]; linarith) hσ1 hfl' (hpJ' _ hal) ⟨ht'.1, h1⟩
      rcases le_or_gt t' (be θ) with h2 | h2
      · exact hpJ' _ ⟨h1.le, h2⟩
      · exact le_supportFn_of_gap hKc hne (by simp only [be]; linarith)
          (by simp only [be]; linarith) hσ2 (hpJ' _ hbe) hfl ⟨h2.le, by linarith [ht'.2]⟩

/-- **Lemma 9.1.3**, last assertion: the θ-caps form a convex domain. For `0 ≤ λ ≤ 1` the
Minkowski combination `(1 − λ)K + λL` of two θ-caps is a θ-cap. -/
theorem isCapθ_mix (hθ0 : 0 < θ) (hθ1 : θ ≤ π / 2) {K L : Set ℝ²} (hK : IsCapθ θ θ K)
    (hL : IsCapθ θ θ L) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) : IsCapθ θ θ (mix l K L) := by
  have hKc := hK.isCompact
  have hLc := hL.isCompact
  have hKn := hK.nonempty
  have hLn := hL.nonempty
  obtain ⟨hKs, hKt, hKf, hKσ⟩ := (lem913 hθ0 hθ1 hK.convex hKc hKn).1 hK
  obtain ⟨hLs, hLt, hLf, hLσ⟩ := (lem913 hθ0 hθ1 hL.convex hLc hLn).1 hL
  refine (lem913 hθ0 hθ1 (convex_mix hK.convex hL.convex) (isCompact_mix hKc hLc)
    (nonempty_mix hKn hLn)).2 ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mix.1 hq
    have h := convex_Hstrip (hKs ha) (hLs hb) (sub_nonneg.2 hl1) hl0 (by ring)
    exact h
  · rw [supportFn_mix hKc hKn hLc hLn hl0 hl1, hKt, hLt]; ring
  · rw [supportFn_mix hKc hKn hLc hLn hl0 hl1, hKf, hLf]; ring
  · rw [sigmaK_mix hKc hKn hLc hLn hl0 hl1, Measure.add_apply, Measure.smul_apply,
      Measure.smul_apply, hKσ, hLσ]
    simp

end AngledSofa.Acute
