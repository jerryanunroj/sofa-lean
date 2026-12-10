import SofaProof.Acute.Eq12Defect
import SofaProof.Acute.MaxCap
import SofaProof.Acute.PolyBalance
import Sofa.CapHalf

/-!
# Penalized selection: basic facts (Section 12.2.2)

Tools for Lemma 12.2.3 and Proposition 12.2.4:

* `penaltyθ_nonneg`, `penaltyθ_polyCapθ`: `P_n ≥ 0`, and the comparison polygon `C_n` of `K*` has
  `P_n(C_n) = 0` (proof of Lemma 12.2.3, "Comparison polygon");
* `uniformAngles_four_subset`, `polyCapθ_anti`: refinement only adds constraints, so
  `K* ⊆ C_n ⊆ C_4`;
* `quarter_le_areaθ_of_isMaxCapθ`: `µ_ω ≥ 1/4 > 0` (a weak form of Lemma 12.2.2(a));
* `exists_closedBall_subset`: a convex body of positive area contains a disc;
* `closedBall_subset_of_hausdorffDist`: a disc in `K*` of radius `r` gives a disc of radius `r/2`
  in every convex body within Hausdorff distance `r/2` of `K*`;
* `eq_zero_of_tendsto_meshSum`: a continuous nonnegative function whose dyadic mesh sums
  `δ_n ∑_{t ∈ Θ_n} g(t)` tend to zero vanishes on `[0, ω]` (proof of Lemma 12.2.3,
  "Identification").
-/

noncomputable section

namespace AngledSofa.Acute

open Real Set Sofa MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {θ ω : ℝ}

/-! ## The penalty -/

theorem penaltyθ_nonneg (hω : 0 ≤ ω) (n : ℕ) (Kstar K : Set ℝ²) :
    0 ≤ penaltyθ θ ω n Kstar K :=
  mul_nonneg (div_nonneg hω (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The penalty depends only on the sampled supports. -/
theorem penaltyθ_congr {n : ℕ} {Kstar K K' : Set ℝ²}
    (h : ∀ t ∈ uniformAngles ω n, supportFn K (al θ t) = supportFn K' (al θ t) ∧
      supportFn K (be t) = supportFn K' (be t)) :
    penaltyθ θ ω n Kstar K = penaltyθ θ ω n Kstar K' := by
  unfold penaltyθ
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [(h t ht).1, (h t ht).2]

/-- **Comparison polygon** (proof of Lemma 12.2.3): `P_n(C_n) = 0`. -/
theorem penaltyθ_polyCapθ {n : ℕ} (hP : PolySetupθ θ ω (uniformAngles ω n)) {Kstar : Set ℝ²}
    (hK : IsCapθ θ ω Kstar) :
    penaltyθ θ ω n Kstar (polyCapθ θ ω (uniformAngles ω n) Kstar) = 0 := by
  unfold penaltyθ
  rw [Finset.sum_eq_zero, mul_zero]
  intro t ht
  rw [supportFn_polyCapθ hP hK (al_mem_diamondθFin ht),
    supportFn_polyCapθ hP hK (be_mem_diamondθFin ht)]
  ring

/-! ## Refinement -/

theorem uniformAngles_four_subset (ω : ℝ) (k : ℕ) :
    uniformAngles ω 4 ⊆ uniformAngles ω (2 ^ (k + 2)) :=
  uniformAngles_mono (by norm_num) (by positivity)
    ⟨2 ^ k, by rw [pow_add]; ring⟩

theorem polyCapθ_anti {Θ Θ' : Finset ℝ} (h : Θ ⊆ Θ') (K : Set ℝ²) :
    polyCapθ θ ω Θ' K ⊆ polyCapθ θ ω Θ K := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  have := hp.2
  simp only [mem_iInter₂] at this ⊢
  exact fun t ht => this t (h ht)

theorem polySetup_dyadic (hs : Setup θ ω) (k : ℕ) :
    PolySetupθ θ ω (uniformAngles ω (2 ^ (k + 2))) :=
  ⟨hs, uniformAngles_isAngleSet hs.ω_pos (Nat.one_lt_two_pow (by omega))⟩

/-! ## `µ_ω > 0` -/

/-- A weak form of **Lemma 12.2.2(a)**: every maximizing ω-cap has `A(K*) ≥ 1/4`. -/
theorem quarter_le_areaθ_of_isMaxCapθ (hs : Setup θ ω) {Kstar : Set ℝ²}
    (hmax : IsMaxCapθ θ ω Kstar) : (1 : ℝ) / 4 ≤ areaθ θ ω Kstar := by
  obtain ⟨Kb, hcap, n, Ks, hmono, hn, hKs, hlim⟩ := exists_isBalancedMaxCapθ hs
  have hP : ∀ i, PolySetupθ θ ω (uniformAngles ω (n i)) :=
    fun i => ⟨hs, uniformAngles_isAngleSet hs.ω_pos (hn i).1⟩
  have htend := tendsto_polyAreaθ hs hcap hmono (fun i => (hn i).1) hKs hlim
  have hq : ∀ i, (1 : ℝ) / 4 ≤ polyAreaθ θ ω (uniformAngles ω (n i)) (Ks i) := fun i =>
    le_trans (quarter_le_polyArea_oneθ (hP i)) ((hKs i).2.2 _ (isPolyCap_oneθ (hP i)))
  have h1 : (1 : ℝ) / 4 ≤ areaθ θ ω Kb := ge_of_tendsto' htend hq
  exact h1.trans (hmax.2 Kb hcap)

/-! ## Discs -/

/-- A convex compact set of positive area contains a closed disc of positive radius. -/
theorem exists_closedBall_subset {L : Set ℝ²} (hLconv : Convex ℝ L) (hLvol : volume L ≠ 0) :
    ∃ z : ℝ², ∃ r > 0, Metric.closedBall z r ⊆ L := by
  have hint : (interior L).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hspan : affineSpan ℝ L ≠ ⊤ := by
      intro hh
      rw [← Set.not_nonempty_iff_eq_empty] at hemp
      exact hemp (hLconv.interior_nonempty_iff_affineSpan_eq_top.2 hh)
    exact hLvol (measure_mono_null (subset_affineSpan ℝ L)
      (Measure.addHaar_affineSubspace volume _ hspan))
  obtain ⟨q, hq⟩ := hint
  obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hq
  refine ⟨q, δ / 2, half_pos hδ0, fun x hx => interior_subset (hball ?_)⟩
  rw [Metric.mem_closedBall] at hx
  rw [Metric.mem_ball]
  linarith

/-- A closed disc about `z` in `L` has its margin in every direction. -/
theorem inner_add_le_supportFn {L : Set ℝ²} (hLc : IsCompact L) {z : ℝ²} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall z r ⊆ L) (s : ℝ) : ⟪z, u s⟫ + r ≤ supportFn L s := by
  have hmem : z + r • u s ∈ L := by
    refine hball ?_
    rw [Metric.mem_closedBall, dist_eq_norm, show z + r • u s - z = r • u s by abel,
      norm_smul, norm_u, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have hle := le_supportFn hLc hmem s
  rw [inner_add_left, real_inner_smul_left, inner_u_u_eq_cos, sub_self, cos_zero,
    mul_one] at hle
  exact hle

/-- A disc of radius `r` in `L` gives a disc of radius `r/2` in every convex body within
Hausdorff distance `r/2` of `L`. -/
theorem closedBall_subset_of_hausdorffDist {L K : Set ℝ²} (hLc : IsCompact L) (hLne : L.Nonempty)
    (hKc : IsCompact K) (hKconv : Convex ℝ K) (hKne : K.Nonempty) {z : ℝ²} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall z r ⊆ L) (hd : Metric.hausdorffDist K L ≤ r / 2) :
    Metric.closedBall z (r / 2) ⊆ K := by
  intro y hy
  refine mem_of_forall_inner_le_supportFn hKc hKconv hKne fun s => ?_
  have h1 := inner_add_le_supportFn hLc hr hball s
  have h2 := abs_le.1 (abs_supportFn_sub_le_hausdorffDist hKc hLc hKne hLne s)
  have h3 : ⟪y - z, u s⟫ ≤ r / 2 := by
    calc ⟪y - z, u s⟫ ≤ ‖y - z‖ * ‖u s‖ := real_inner_le_norm _ _
      _ = dist y z := by rw [norm_u, mul_one, dist_eq_norm]
      _ ≤ r / 2 := Metric.mem_closedBall.1 hy
  rw [inner_sub_left] at h3
  linarith [h2.1]

/-! ## Mesh sums -/

/-- The mesh points of `Θ_n` in an interval `(a, b) ⊆ [0, ω]` number at least
`(b − a) n / ω − 1`, so `δ_n ∑_{t ∈ Θ_n} g(t) ≥ c ((b − a) − δ_n)` when `g ≥ 0` everywhere and
`g ≥ c` on `(a, b)`. -/
theorem meshSum_ge (hω : 0 < ω) {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg0 : ∀ t, 0 ≤ g t)
    {a b c : ℝ} (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ ω) (hc : 0 ≤ c)
    (hgc : ∀ t ∈ Ioo a b, c ≤ g t) :
    c * ((b - a) - ω / n) ≤ ω / n * ∑ t ∈ uniformAngles ω n, g t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set f : ℕ → ℝ := fun i => (i : ℝ) * ω / n with hf
  have hinj : Set.InjOn f (Finset.Ioo 0 n : Set ℕ) := by
    intro i _ j _ h
    simp only [hf] at h
    field_simp at h
    exact_mod_cast h
  have hsum : ∑ t ∈ uniformAngles ω n, g t = ∑ i ∈ Finset.Ioo 0 n, g (f i) := by
    rw [uniformAngles, Finset.sum_image hinj]
  set x : ℝ := a * n / ω with hx
  set y : ℝ := b * n / ω with hy
  set I : Finset ℕ := Finset.Ioo ⌊x⌋₊ ⌈y⌉₊ with hI
  have hmemI : ∀ i ∈ I, x < i ∧ (i : ℝ) < y := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hi
    exact ⟨Nat.lt_of_floor_lt h1, Nat.lt_ceil.1 h2⟩
  have hfI : ∀ i ∈ I, f i ∈ Ioo a b := by
    intro i hi
    obtain ⟨h1, h2⟩ := hmemI i hi
    simp only [hf, mem_Ioo]
    constructor
    · rw [lt_div_iff₀ hn']
      rw [hx, div_lt_iff₀ hω] at h1
      linarith
    · rw [div_lt_iff₀ hn']
      rw [hy, lt_div_iff₀ hω] at h2
      linarith
  have hIsub : I ⊆ Finset.Ioo 0 n := by
    intro i hi
    obtain ⟨h1, h2⟩ := hmemI i hi
    have hx0 : 0 ≤ x := by rw [hx]; positivity
    have hyn : y ≤ n := by
      rw [hy, div_le_iff₀ hω]
      nlinarith
    refine Finset.mem_Ioo.2 ⟨?_, ?_⟩
    · exact_mod_cast (lt_of_le_of_lt hx0 h1)
    · exact_mod_cast (lt_of_lt_of_le h2 hyn)
  have hcard : y - x - 1 ≤ (I.card : ℝ) := by
    rw [hI, Nat.card_Ioo]
    have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by rw [hx]; positivity)
    have h2 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
    rcases le_or_gt (⌊x⌋₊ + 1) ⌈y⌉₊ with hle | hlt
    · rw [show ⌈y⌉₊ - ⌊x⌋₊ - 1 = ⌈y⌉₊ - (⌊x⌋₊ + 1) by omega, Nat.cast_sub hle]
      push_cast
      linarith
    · have : (⌈y⌉₊ : ℝ) < ⌊x⌋₊ + 1 := by exact_mod_cast hlt
      have : (0 : ℝ) ≤ ((⌈y⌉₊ - ⌊x⌋₊ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hlow : c * I.card ≤ ∑ i ∈ Finset.Ioo 0 n, g (f i) := by
    calc c * I.card = ∑ _i ∈ I, c := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ I, g (f i) := Finset.sum_le_sum fun i hi => hgc _ (hfI i hi)
      _ ≤ ∑ i ∈ Finset.Ioo 0 n, g (f i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hIsub fun i _ _ => hg0 _
  rw [hsum]
  have hδ : 0 < ω / n := div_pos hω hn'
  have key : (b - a) - ω / n = ω / n * (y - x - 1) := by
    rw [hx, hy]; field_simp
  rw [key]
  calc c * (ω / n * (y - x - 1)) = ω / n * (c * (y - x - 1)) := by ring
    _ ≤ ω / n * (c * I.card) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard hc) hδ.le
    _ ≤ ω / n * ∑ i ∈ Finset.Ioo 0 n, g (f i) := mul_le_mul_of_nonneg_left hlow hδ.le

/-- **Identification** (proof of Lemma 12.2.3): a continuous nonnegative function whose mesh
sums `δ_n ∑_{t ∈ Θ_n} g(t)` tend to zero along meshes with `n → ∞` vanishes on `[0, ω]`. -/
theorem eq_zero_of_tendsto_meshSum (hω : 0 < ω) {g : ℝ → ℝ} (hgc : Continuous g)
    (hg0 : ∀ t, 0 ≤ g t) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hlim : Tendsto (fun i => ω / n i * ∑ t ∈ uniformAngles ω (n i), g t) atTop (𝓝 0)) :
    ∀ t ∈ Icc 0 ω, g t = 0 := by
  -- first on the open interval
  have hopen : ∀ t ∈ Ioo 0 ω, g t = 0 := by
    intro t₀ ht₀
    by_contra hne
    have hpos : 0 < g t₀ := lt_of_le_of_ne (hg0 t₀) (Ne.symm hne)
    have hev : ∀ᶠ t in 𝓝 t₀, g t₀ / 2 < g t :=
      hgc.continuousAt.eventually (lt_mem_nhds (by linarith))
    obtain ⟨ρ, hρ0, hρ⟩ := Metric.eventually_nhds_iff.1 hev
    set ρ' := min (ρ / 2) (min (t₀ / 2) ((ω - t₀) / 2)) with hρ'
    have hρ'0 : 0 < ρ' := lt_min (half_pos hρ0) (lt_min (by linarith [ht₀.1])
      (by linarith [ht₀.2]))
    have hρ'1 : ρ' ≤ ρ / 2 := min_le_left _ _
    have hρ'2 : ρ' ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ'3 : ρ' ≤ (ω - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hgab : ∀ t ∈ Ioo (t₀ - ρ') (t₀ + ρ'), g t₀ / 2 ≤ g t := by
      intro t ht
      refine (hρ ?_).le
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    -- the mesh sums stay above `g(t₀) ρ' / 2` eventually
    have hδ : Tendsto (fun i => ω / (n i : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
    have hev1 : ∀ᶠ i in atTop, ω / (n i : ℝ) < ρ' := hδ.eventually (gt_mem_nhds hρ'0)
    have hev2 : ∀ᶠ i in atTop, 0 < n i := hn.eventually (eventually_gt_atTop 0)
    have hev3 : ∀ᶠ i in atTop, g t₀ / 2 * ρ' ≤ ω / n i * ∑ t ∈ uniformAngles ω (n i), g t := by
      filter_upwards [hev1, hev2] with i hi1 hi2
      have := meshSum_ge hω hi2 hg0 (a := t₀ - ρ') (b := t₀ + ρ') (c := g t₀ / 2)
        (by linarith) (by linarith) (by linarith) (by linarith) hgab
      have h2 : g t₀ / 2 * ρ' ≤ g t₀ / 2 * (t₀ + ρ' - (t₀ - ρ') - ω / n i) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hle : g t₀ / 2 * ρ' ≤ 0 := ge_of_tendsto hlim hev3
    have : 0 < g t₀ / 2 * ρ' := mul_pos (by linarith) hρ'0
    linarith
  -- then on the closure
  intro t ht
  have hcl : t ∈ closure (Ioo 0 ω) := by rw [closure_Ioo hω.ne]; exact ht
  have hzero : EqOn g (fun _ => (0 : ℝ)) (Ioo 0 ω) := fun s hs => hopen s hs
  have := (hzero.closure hgc continuous_const) hcl
  exact this

end AngledSofa.Acute
