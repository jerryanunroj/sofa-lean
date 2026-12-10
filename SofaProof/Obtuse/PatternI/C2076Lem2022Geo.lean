import SofaProof.Obtuse.PatternI.C2076Props
import SofaProof.Obtuse.PatternI.C2076Len1
import Sofa.CapHalf
import Sofa.Hausdorff

/-!
# Lemma 20.2.2: plane geometry for the persistence of exposed length

Auxiliary facts for the proof of Lemma 20.2.2 (`C2076Lem2022.lean`).

* `edge_add_int_mul`, `supportFn_add_int_mul`: `2π`-periodicity in integer multiples.
* `exists_int_add_mem_Ico`: reduction of an angle to `[0, 2π)`.
* `badC V`: the normals in `[0, 2π]` none of whose translates by multiples of `2π` lies in `V`;
  it is compact for `V` open (`isCompact_badC`).
* `isCompact_normPre`: the part of `∂K` with normals in a compact set is compact.
* `countable_corners`: for a convex body, the points with two normals that are not congruent
  modulo `2π` form a countable set.
* `exists_mem_edge_of_not_mem_interior`: a point of a compact convex set off its interior lies on
  a supporting line.
* `exists_gap`: a uniform gap in the supporting inequality over compact sets of points and
  normals.
* `exists_close_wedge`: the niche of a nearby cap lies near the niche of `K`.
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.L2022

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {K : Set ℝ²}

/-! ## Periodicity -/

theorem u_add_int_mul (t : ℝ) (k : ℤ) : u (t + k * (2 * π)) = u t := by
  refine ext_two ?_ ?_
  · simp only [u_coord_zero, Real.cos_add_int_mul_two_pi]
  · simp only [u_coord_one, Real.sin_add_int_mul_two_pi]

theorem supportFn_add_int_mul (S : Set ℝ²) (t : ℝ) (k : ℤ) :
    supportFn S (t + k * (2 * π)) = supportFn S t := by
  unfold supportFn proj; rw [u_add_int_mul]

theorem edge_add_int_mul (S : Set ℝ²) (t : ℝ) (k : ℤ) : edge S (t + k * (2 * π)) = edge S t := by
  ext p
  simp only [C2076.mem_edge_iff, u_add_int_mul, supportFn_add_int_mul]

theorem exists_int_add_mem_Ico (ψ : ℝ) : ∃ k : ℤ, ψ + k * (2 * π) ∈ Ico 0 (2 * π) := by
  refine ⟨-toIcoDiv two_pi_pos 0 ψ, ?_⟩
  have h := toIcoMod_mem_Ico two_pi_pos 0 ψ
  rw [toIcoMod, zsmul_eq_mul, zero_add] at h
  have e : ψ + ((-toIcoDiv two_pi_pos 0 ψ : ℤ) : ℝ) * (2 * π) =
      ψ - (toIcoDiv two_pi_pos 0 ψ : ℝ) * (2 * π) := by push_cast; ring
  rw [e]; exact h

theorem exists_int_add_mem_Ioc (ψ : ℝ) : ∃ k : ℤ, ψ + k * (2 * π) ∈ Ioc (-π) π := by
  refine ⟨-toIocDiv two_pi_pos (-π) ψ, ?_⟩
  have h := toIocMod_mem_Ioc two_pi_pos (-π) ψ
  rw [toIocMod, zsmul_eq_mul, show -π + 2 * π = π by ring] at h
  have e : ψ + ((-toIocDiv two_pi_pos (-π) ψ : ℤ) : ℝ) * (2 * π) =
      ψ - (toIocDiv two_pi_pos (-π) ψ : ℝ) * (2 * π) := by push_cast; ring
  rw [e]; exact h

/-! ## The bad normals -/

/-- The normals in `[0, 2π]` none of whose translates by multiples of `2π` lies in `V`. -/
def badC (V : Set ℝ) : Set ℝ := Icc 0 (2 * π) ∩ {ψ | ∀ k : ℤ, ψ + k * (2 * π) ∉ V}

theorem isCompact_badC {V : Set ℝ} (hV : IsOpen V) : IsCompact (badC V) := by
  refine isCompact_Icc.inter_right ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun k =>
    hV.isClosed_compl.preimage (continuous_id.add continuous_const)

/-- A normal outside `badC V` in `[0, 2π]` has a translate in `V`. -/
theorem exists_translate_mem {V : Set ℝ} {ψ : ℝ} (hψ : ψ ∈ Icc 0 (2 * π)) (hb : ψ ∉ badC V) :
    ∃ k : ℤ, ψ + k * (2 * π) ∈ V := by
  by_contra h
  push Not at h
  exact hb ⟨hψ, h⟩

/-- A point on a face with normal outside `badC V` (reduced to `[0, 2π]`) has a normal in `V`. -/
theorem mem_normPre_of_not_badC {S : Set ℝ²} {V : Set ℝ} {p : ℝ²} {ψ : ℝ}
    (hψ : ψ ∈ Icc 0 (2 * π)) (hb : ψ ∉ badC V) (hp : p ∈ edge S ψ) : p ∈ normPre S V := by
  obtain ⟨k, hk⟩ := exists_translate_mem hψ hb
  exact mem_iUnion₂.2 ⟨_, hk, by rwa [edge_add_int_mul]⟩

/-! ## Compact pieces of the boundary -/

/-- `⋃_{ψ ∈ C} e_K(ψ)` is compact for compact `C`. -/
theorem isCompact_normPre (hK : IsCompact K) (hne : K.Nonempty) {C : Set ℝ} (hC : IsCompact C) :
    IsCompact (normPre K C) := by
  set T : Set (ℝ² × ℝ) := (K ×ˢ C) ∩ {q | ⟪q.1, u q.2⟫ = supportFn K q.2}
  have hT : IsCompact T := by
    refine (hK.prod hC).inter_right (isClosed_eq ?_ ?_)
    · exact continuous_fst.inner (continuous_u.comp continuous_snd)
    · exact (continuous_supportFn hK hne).comp continuous_snd
  have e : normPre K C = Prod.fst '' T := by
    ext p
    constructor
    · intro hp
      obtain ⟨ψ, hψ, hpe⟩ := mem_iUnion₂.1 hp
      exact ⟨(p, ψ), ⟨⟨hpe.1, hψ⟩, hpe.2⟩, rfl⟩
    · rintro ⟨q, ⟨⟨hq1, hq2⟩, hq3⟩, rfl⟩
      exact mem_iUnion₂.2 ⟨q.2, hq2, hq1, hq3⟩
  rw [e]
  exact hT.image continuous_fst

/-! ## Corners are countable -/

/-- Two normals at an angle in `(0, π)` determine the point. -/
theorem eq_of_mem_edge_two {p q : ℝ²} {a b : ℝ} (hp : p ∈ edge K a) (hp' : p ∈ edge K b)
    (hq : q ∈ edge K a) (hq' : q ∈ edge K b) (h0 : 0 < b - a) (h1 : b - a < π) : p = q := by
  have hs : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi h0 h1
  have ea : ⟪p, u a⟫ = ⟪q, u a⟫ := hp.2.trans hq.2.symm
  have eb : ⟪p, u b⟫ = ⟪q, u b⟫ := hp'.2.trans hq'.2.symm
  rw [inner_eq, inner_eq, u_coord_zero, u_coord_one] at ea eb
  rw [sin_sub] at hs
  have k0 : (p 0 - q 0) * (sin b * cos a - cos b * sin a) = 0 := by
    linear_combination sin b * ea - sin a * eb
  have k1 : (p 1 - q 1) * (sin b * cos a - cos b * sin a) = 0 := by
    linear_combination cos b * ea * (-1) + cos a * eb
  rcases mul_eq_zero.1 k0 with h | h
  · rcases mul_eq_zero.1 k1 with h' | h'
    · exact ext_two (by linarith) (by linarith)
    · linarith
  · linarith

/-- The pieces `e(q₁) ∩ e(q₂)`, `q₁ < q₂ < q₁ + π` rational, cover the corners. -/
def cornerPiece (K : Set ℝ²) (q : ℚ × ℚ) : Set ℝ² :=
  {p | p ∈ edge K q.1 ∧ p ∈ edge K q.2 ∧ 0 < (q.2 : ℝ) - q.1 ∧ (q.2 : ℝ) - q.1 < π}

theorem subsingleton_cornerPiece (q : ℚ × ℚ) : (cornerPiece K q).Subsingleton := by
  rintro p ⟨h1, h2, h3, h4⟩ p' ⟨h1', h2', -, -⟩
  exact eq_of_mem_edge_two h1 h2 h1' h2' h3 h4

theorem mem_iUnion_cornerPiece (hK : IsCompact K) {p : ℝ²} {lo hi : ℝ} (hlo : p ∈ edge K lo)
    (hhi : p ∈ edge K hi) (h0 : lo < hi) (h1 : hi - lo < π) :
    p ∈ ⋃ q : ℚ × ℚ, cornerPiece K q := by
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn h0
  obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn hq₁'
  refine mem_iUnion.2 ⟨(q₁, q₂), ?_, ?_, ?_, ?_⟩
  · exact C2076.mem_edge_of_mem_two hK hlo hhi hq₁.le (hq₁'.le) h1
  · exact C2076.mem_edge_of_mem_two hK hlo hhi (hq₁.trans hq₂).le hq₂'.le h1
  · simp only; linarith
  · simp only; linarith

/-- **Corners are countable**: the points of a convex body with two normals that are not
congruent modulo `2π`. -/
theorem countable_corners (hK : IsCompact K) (hint : (interior K).Nonempty) :
    {p | ∃ a b : ℝ, p ∈ edge K a ∧ p ∈ edge K b ∧ ∀ k : ℤ, b + k * (2 * π) ≠ a}.Countable := by
  refine (countable_iUnion fun q => (subsingleton_cornerPiece (K := K) q).countable).mono ?_
  rintro p ⟨a, b, ha, hb, hne⟩
  obtain ⟨k, hk⟩ := exists_int_add_mem_Ioc (b - a)
  set b' := b + k * (2 * π) with hb'
  have hb'e : p ∈ edge K b' := by rw [hb', edge_add_int_mul]; exact hb
  have hk' : b' - a ∈ Ioc (-π) π := by rw [hb']; convert hk using 1; ring
  have hne' : b' ≠ a := hne k
  rcases lt_trichotomy (b' - a) 0 with h | h | h
  · exact mem_iUnion_cornerPiece hK hb'e ha (by linarith) (by linarith [hk'.1])
  · exact (hne' (by linarith)).elim
  · rcases eq_or_lt_of_le hk'.2 with h' | h'
    · exact (C2076.not_mem_edge_add_pi hK hint ha (by rwa [show a + π = b' by linarith])).elim
    · exact mem_iUnion_cornerPiece hK ha hb'e (by linarith) h'

/-! ## Supporting lines through boundary points -/

/-- A point of a compact convex set that is not an interior point lies on a supporting line. -/
theorem exists_mem_edge_of_not_mem_interior (hK : IsCompact K) (hcv : Convex ℝ K)
    {z : ℝ²} (hz : z ∈ K) (hzi : z ∉ interior K) : ∃ ψ, z ∈ edge K ψ := by
  have hne : K.Nonempty := ⟨z, hz⟩
  by_contra hno
  push Not at hno
  have hlt : ∀ ψ, ⟪z, u ψ⟫ < supportFn K ψ := fun ψ =>
    lt_of_le_of_ne (le_supportFn hK hz ψ) fun he => hno ψ ⟨hz, he⟩
  have hcont : ContinuousOn (fun ψ => supportFn K ψ - ⟪z, u ψ⟫) (Icc 0 (2 * π)) :=
    ((continuous_supportFn hK hne).sub (continuous_const.inner continuous_u)).continuousOn
  obtain ⟨ψ₀, hψ₀, hmin⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * π))).exists_isMinOn
    ⟨0, by constructor <;> linarith [pi_pos]⟩ hcont
  set ε := supportFn K ψ₀ - ⟪z, u ψ₀⟫
  have hε : 0 < ε := by linarith [hlt ψ₀]
  have hgap : ∀ t, ε ≤ supportFn K t - ⟪z, u t⟫ := by
    intro t
    obtain ⟨k, hk⟩ := exists_int_add_mem_Ico t
    have := hmin (Ico_subset_Icc_self hk)
    simp only [mem_ofPred_eq, supportFn_add_int_mul, u_add_int_mul] at this
    exact this
  have hball : ball z ε ⊆ K := by
    intro p hp
    rw [mem_ball, dist_eq_norm] at hp
    refine mem_of_forall_inner_le_supportFn hK hcv hne fun t => ?_
    have h1 : ⟪p - z, u t⟫ ≤ ‖p - z‖ := by
      have := real_inner_le_norm (p - z) (u t); rwa [norm_u, mul_one] at this
    rw [inner_sub_left] at h1
    linarith [hgap t]
  exact hzi (mem_interior.2 ⟨ball z ε, hball, isOpen_ball, mem_ball_self hε⟩)

/-! ## A uniform gap -/

/-- If no point of a compact `D ⊆ K` lies on a face with normal in a compact `C`, the
supporting inequality has a uniform gap. -/
theorem exists_gap (hK : IsCompact K) (hne : K.Nonempty) {D : Set ℝ²} {C : Set ℝ}
    (hD : IsCompact D) (hC : IsCompact C) (hDK : D ⊆ K) (h : ∀ x ∈ D, ∀ ψ ∈ C, x ∉ edge K ψ) :
    ∃ m > 0, ∀ x ∈ D, ∀ ψ ∈ C, ⟪x, u ψ⟫ + m ≤ supportFn K ψ := by
  rcases (D ×ˢ C).eq_empty_or_nonempty with he | hne'
  · refine ⟨1, one_pos, fun x hx ψ hψ => ?_⟩
    have : (x, ψ) ∈ D ×ˢ C := ⟨hx, hψ⟩
    rw [he] at this; exact this.elim
  have hcont : ContinuousOn (fun q : ℝ² × ℝ => supportFn K q.2 - ⟪q.1, u q.2⟫) (D ×ˢ C) :=
    (((continuous_supportFn hK hne).comp continuous_snd).sub
      (continuous_fst.inner (continuous_u.comp continuous_snd))).continuousOn
  obtain ⟨q₀, hq₀, hmin⟩ := (hD.prod hC).exists_isMinOn hne' hcont
  have hq₀pos : 0 < supportFn K q₀.2 - ⟪q₀.1, u q₀.2⟫ := by
    have h1 := le_supportFn hK (hDK hq₀.1) q₀.2
    have h2 : ⟪q₀.1, u q₀.2⟫ ≠ supportFn K q₀.2 := fun he => h _ hq₀.1 _ hq₀.2 ⟨hDK hq₀.1, he⟩
    exact sub_pos.2 (lt_of_le_of_ne h1 h2)
  refine ⟨_, hq₀pos, fun x hx ψ hψ => ?_⟩
  have := hmin (show (x, ψ) ∈ D ×ˢ C from ⟨hx, hψ⟩)
  simp only [mem_ofPred_eq] at this
  linarith

/-! ## Nearby niches -/

theorem mem_Icc_of_mem_meshO {θ : ℝ} (hθ : 0 ≤ θ) {n : ℕ} {t : ℝ} (ht : t ∈ meshO θ n) :
    t ∈ Icc 0 θ := by
  simp only [meshO, uniformAngles, Finset.mem_image, Finset.mem_Ioo] at ht
  obtain ⟨i, ⟨hi0, hin⟩, rfl⟩ := ht
  have hn : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le i) hin)
  have hin' : (i : ℝ) ≤ n := by exact_mod_cast hin.le
  constructor
  · positivity
  · rw [div_le_iff₀ hn]; nlinarith

theorem norm_wθ_le {θ : ℝ} (hc : 0 < 1 + cos θ) (t : ℝ) : ‖wθ θ t‖ ≤ 2 / (1 + cos θ) := by
  rw [wθ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hc.le
  calc ‖u (al θ t) + u (be t)‖ ≤ ‖u (al θ t)‖ + ‖u (be t)‖ := norm_add_le _ _
    _ = 2 := by rw [norm_u, norm_u]; norm_num

/-- **The niche of a nearby set lies near the niche of `K`**: a point of the closure of
`N_n(K')` is within `η + 2 d_H(K', K)/(1 + cos θ)` of `N(K)`, for every `η > 0`. -/
theorem exists_close_wedge {θ : ℝ} (hθ : 0 ≤ θ) (hc : 0 < 1 + cos θ) {K' : Set ℝ²}
    (hK : IsCompact K) (hne : K.Nonempty) (hK' : IsCompact K') (hne' : K'.Nonempty) {n : ℕ}
    {z : ℝ²} (hz : z ∈ closure (nicheN θ n K')) {η : ℝ} (hη : 0 < η) :
    ∃ w ∈ nicheI θ K, dist z w < η + 2 / (1 + cos θ) * hausdorffDist K' K := by
  obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz η hη
  obtain ⟨t, ht, hwt⟩ := mem_iUnion₂.1 hw
  set d := hausdorffDist K' K
  have hd0 : 0 ≤ d := hausdorffDist_nonneg
  have htI := mem_Icc_of_mem_meshO hθ ht
  refine ⟨w - d • wθ θ t, mem_iUnion₂.2 ⟨t, htI, ?_, ?_⟩, ?_⟩
  · have h1 := hwt.1
    simp only [hpLt, mem_ofPred_eq] at h1 ⊢
    have h2 := (abs_le.1 (abs_supportFn_sub_le_hausdorffDist hK' hK hne' hne (al θ t))).2
    rw [inner_sub_left, inner_smul_left, inner_wθ_u_al hc.ne']
    simp only [conj_trivial, mul_one]
    linarith
  · have h1 := hwt.2
    simp only [hpLt, mem_ofPred_eq] at h1 ⊢
    have h2 := (abs_le.1 (abs_supportFn_sub_le_hausdorffDist hK' hK hne' hne (be t))).2
    rw [inner_sub_left, inner_smul_left, inner_wθ_u_be hc.ne']
    simp only [conj_trivial, mul_one]
    linarith
  · calc dist z (w - d • wθ θ t) ≤ dist z w + dist w (w - d • wθ θ t) := dist_triangle _ _ _
      _ = dist z w + d * ‖wθ θ t‖ := by
        rw [dist_eq_norm w, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
      _ < η + 2 / (1 + cos θ) * d := by
        have := mul_le_mul_of_nonneg_left (norm_wθ_le hc t) hd0
        linarith

end AngledSofa.Obtuse.PatternI.C2076.L2022
