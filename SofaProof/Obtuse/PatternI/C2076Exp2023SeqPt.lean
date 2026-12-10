import SofaProof.Obtuse.PatternI.C2076Exp2023Unif

/-!
# Theorem 20.2.3(b): the pointwise limit along the approximating sequence

Fix a time `z ∈ (0, θ)` at which both faces `e_K(α(z))` and `e_K(β(z))` of the limit cap are
degenerate (this holds for almost every `z`). Take the node `t_i` of `Θ_{n_i}` next to `z`:
`⌊z/δ_i⌋ δ_i` for the `α`-sides and `⌈z/δ_i⌉ δ_i` for the `β`-sides. Under Lemma 20.2.1 the
node masses are eventually at most `(ρ(z) + η) δ_i`, with `ρ` the pointwise bound of
Theorem 20.2.3(b).
-/

noncomputable section

namespace AngledSofa.Obtuse.PatternI.C2076.E2023

open Real Set Sofa MeasureTheory AngledSofa.Acute AngledSofa.Obtuse Filter Topology Metric
open scoped RealInnerProductSpace ENNReal

variable {θ : ℝ} {K : Set ℝ²} {k : ℕ → ℕ} {Ks : ℕ → Set ℝ²} {εs : ℕ → ℝ}

namespace SeqData

variable (hS : SeqData θ K k Ks εs)
include hS

omit hS in
theorem cast_pow_mul_dl (i : ℕ) : ((2 ^ (k i + 2) : ℕ) : ℝ) * dl θ k i = θ := by
  unfold dl; push_cast; field_simp

omit hS in
theorem lt_pow_of {i j : ℕ} (h : (j : ℝ) * dl θ k i < θ) (hδ : 0 < dl θ k i) :
    j < 2 ^ (k i + 2) := by
  have h' := cast_pow_mul_dl (θ := θ) (k := k) i
  have : (j : ℝ) < ((2 ^ (k i + 2) : ℕ) : ℝ) := lt_of_mul_lt_mul_right (h.trans_eq h'.symm) hδ.le
  exact_mod_cast this

/-- The `α`-node next to `z`. -/
def jA (θ : ℝ) (k : ℕ → ℕ) (z : ℝ) (i : ℕ) : ℕ := ⌊z / dl θ k i⌋₊

/-- The `β`-node next to `z`. -/
def jB (θ : ℝ) (k : ℕ → ℕ) (z : ℝ) (i : ℕ) : ℕ := ⌈z / dl θ k i⌉₊

theorem jA_bounds {z : ℝ} (hz : 0 < z) (i : ℕ) :
    z - dl θ k i < jA θ k z i * dl θ k i ∧ (jA θ k z i : ℝ) * dl θ k i ≤ z := by
  have hδ := hS.dl_pos i
  have h1 := Nat.floor_le (div_nonneg hz.le hδ.le)
  have h2 := Nat.lt_floor_add_one (z / dl θ k i)
  unfold jA
  constructor
  · rw [div_lt_iff₀ hδ] at h2; nlinarith
  · rwa [le_div_iff₀ hδ] at h1

theorem jB_bounds {z : ℝ} (hz : 0 < z) (i : ℕ) :
    z ≤ jB θ k z i * dl θ k i ∧ (jB θ k z i : ℝ) * dl θ k i < z + dl θ k i := by
  have hδ := hS.dl_pos i
  have h1 := Nat.le_ceil (z / dl θ k i)
  have h2 := Nat.ceil_lt_add_one (div_nonneg hz.le hδ.le)
  unfold jB
  constructor
  · rwa [div_le_iff₀ hδ] at h1
  · have h3 : (⌈z / dl θ k i⌉₊ : ℝ) < (z + dl θ k i) / dl θ k i := by
      rw [add_div, div_self hδ.ne']; exact h2
    rwa [lt_div_iff₀ hδ] at h3

theorem tendsto_nodeA {z : ℝ} (hz : 0 < z) :
    Tendsto (fun i => node θ (2 ^ (k i + 2)) (jA θ k z i)) atTop (𝓝 z) := by
  have hlo : Tendsto (fun i => z - dl θ k i) atTop (𝓝 z) := by
    have := hS.tendsto_dl'.const_sub z; rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun i => ?_)
    (fun i => ?_)
  · rw [node_pow_eq]; exact (hS.jA_bounds hz i).1.le
  · rw [node_pow_eq]; exact (hS.jA_bounds hz i).2

theorem tendsto_nodeB {z : ℝ} (hz : 0 < z) :
    Tendsto (fun i => node θ (2 ^ (k i + 2)) (jB θ k z i)) atTop (𝓝 z) := by
  have hhi : Tendsto (fun i => z + dl θ k i) atTop (𝓝 z) := by
    have := hS.tendsto_dl'.const_add z; rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi (fun i => ?_)
    (fun i => ?_)
  · rw [node_pow_eq]; exact (hS.jB_bounds hz i).1
  · rw [node_pow_eq]; exact (hS.jB_bounds hz i).2.le

/-- Eventually both neighbors of the `α`-node next to `z` are nodes. -/
theorem eventually_jA {z : ℝ} (hz : 0 < z) (hzθ : z < θ) :
    ∀ᶠ i in atTop, 2 ≤ jA θ k z i ∧ jA θ k z i + 1 < 2 ^ (k i + 2) := by
  filter_upwards [hS.tendsto_dl'.eventually (ge_mem_nhds (half_pos hz)),
    hS.tendsto_dl'.eventually (gt_mem_nhds (sub_pos.2 hzθ))] with i h1 h2
  have hδ := hS.dl_pos i
  obtain ⟨b1, b2⟩ := hS.jA_bounds hz i
  constructor
  · unfold jA
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ]; push_cast; linarith
  · have : ((jA θ k z i + 1 : ℕ) : ℝ) * dl θ k i < θ := by push_cast; nlinarith
    exact lt_pow_of this hδ

/-- Eventually both neighbors of the `β`-node next to `z` are nodes. -/
theorem eventually_jB {z : ℝ} (hz : 0 < z) (hzθ : z < θ) :
    ∀ᶠ i in atTop, 2 ≤ jB θ k z i ∧ jB θ k z i + 1 < 2 ^ (k i + 2) := by
  filter_upwards [hS.tendsto_dl'.eventually (gt_mem_nhds hz),
    hS.tendsto_dl'.eventually (gt_mem_nhds (half_pos (sub_pos.2 hzθ)))] with i h1 h2
  have hδ := hS.dl_pos i
  obtain ⟨b1, b2⟩ := hS.jB_bounds hz i
  constructor
  · unfold jB
    have : 1 < ⌈z / dl θ k i⌉₊ := by
      rw [Nat.lt_ceil]; push_cast; rw [lt_div_iff₀ hδ]; linarith
    omega
  · have : ((jB θ k z i + 1 : ℕ) : ℝ) * dl θ k i < θ := by push_cast; nlinarith
    exact lt_pow_of this hδ

variable (hL : Lem2021)
include hL

/-- **The pointwise bound** for the `α`-sides. -/
theorem ptA {z : ℝ} (hz : 0 < z) (hzθ : z < θ) (hdA : edgeLength K (al θ z) = 0)
    (hdB : edgeLength K (be z) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, mA θ k Ks i (jA θ k z i) ≤ ENNReal.ofReal
      ((lawRaw (sGr θ K z / sin θ) (sFl θ K z / sin θ) (cornerH θ K z) + η) * dl θ k i) := by
  have hs := hS.sin_pos
  have ht := hS.tendsto_nodeA hz
  have hKs := hS.compact
  have hKsne := hS.nonempty
  have hK := hS.cap.isCompact
  have hne := hS.cap.nonempty
  have hlim := hS.lim
  set ts := fun i => node θ (2 ^ (k i + 2)) (jA θ k z i) with hts
  -- The data of the nodes.
  have hev : ∀ᶠ i in atTop, ts i ∈ meshO θ (2 ^ (k i + 2)) ∧
      ts i - θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) ∧
      ts i + θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) ∧
      0 < sin (θ / 2 ^ (k i + 2)) ∧ 0 < sin (θ + θ / 2 ^ (k i + 2)) ∧
      0 < sin (θ - θ / 2 ^ (k i + 2)) := by
    filter_upwards [hS.eventually_jA hz hzθ, hS.eventually_small] with i ⟨h1, h2⟩
      ⟨_, e2, e3, e4, _⟩
    refine ⟨node_mem (by omega) (by omega), ?_, ?_, e4, lt_of_lt_of_le (half_pos hs) e2,
      lt_of_lt_of_le (half_pos hs) e3⟩
    · simp only [hts]; rw [node_pow_pred _ _ _ (by omega)]
      exact node_mem (by omega) (by omega)
    · simp only [hts]; rw [node_pow_succ]; exact node_mem (by omega) h2
  refine eventually_mass_le (l := atTop) (δ := dl θ k) (ε := εs)
    (Xr := fun i => sGr θ (Ks i) (ts i)) (Xl := fun i => sGl θ (Ks i) (ts i))
    (Y := fun i => sFr θ (Ks i) (ts i)) (q := fun i => cornerH θ (Ks i) (ts i))
    hS.tendsto_dl hs hS.epslim
    (tendsto_sGr hKs hKsne hK hne hlim ht hdB) (tendsto_sGl hKs hKsne hK hne hlim ht hdB)
    (tendsto_sFr hKs hKsne hK hne hlim ht hdA) (tendsto_cornerH hKs hKsne hK hne hlim ht)
    ?_ ?_ ?_ ?_ hη
  · filter_upwards [hev] with i ⟨h1, h2, h3, h4, h5, h6⟩
    exact node_al_both hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 h4 h5 h2 h3 h6
  · filter_upwards [hev] with i ⟨h1, h2, h3, h4, h5, h6⟩ hb
    exact node_al_plus hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 h4 h5 h2 h3 h6
      hb
  · filter_upwards [hev] with i ⟨h1, h2, h3, h4, h5, h6⟩ hb
    exact node_al_minus hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 h4 h5 h3 hb
  · filter_upwards [hev] with i ⟨h1, _⟩ hq
    exact node_al_low hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 hq

/-- **The pointwise bound** for the `β`-sides. -/
theorem ptB {z : ℝ} (hz : 0 < z) (hzθ : z < θ) (hdA : edgeLength K (al θ z) = 0)
    (hdB : edgeLength K (be z) = 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, mB θ k Ks i (jB θ k z i) ≤ ENNReal.ofReal
      ((lawRaw (sFl θ K z / sin θ) (sGr θ K z / sin θ) (cornerH θ K z) + η) * dl θ k i) := by
  have hs := hS.sin_pos
  have ht := hS.tendsto_nodeB hz
  have hKs := hS.compact
  have hKsne := hS.nonempty
  have hK := hS.cap.isCompact
  have hne := hS.cap.nonempty
  have hlim := hS.lim
  set ts := fun i => node θ (2 ^ (k i + 2)) (jB θ k z i) with hts
  have hev : ∀ᶠ i in atTop, ts i ∈ meshO θ (2 ^ (k i + 2)) ∧
      ts i - θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) ∧
      ts i + θ / 2 ^ (k i + 2) ∈ meshO θ (2 ^ (k i + 2)) ∧
      0 < sin (θ / 2 ^ (k i + 2)) ∧ 0 < sin (θ + θ / 2 ^ (k i + 2)) ∧
      0 < sin (θ - θ / 2 ^ (k i + 2)) := by
    filter_upwards [hS.eventually_jB hz hzθ, hS.eventually_small] with i ⟨h1, h2⟩
      ⟨_, e2, e3, e4, _⟩
    refine ⟨node_mem (by omega) (by omega), ?_, ?_, e4, lt_of_lt_of_le (half_pos hs) e2,
      lt_of_lt_of_le (half_pos hs) e3⟩
    · simp only [hts]; rw [node_pow_pred _ _ _ (by omega)]
      exact node_mem (by omega) (by omega)
    · simp only [hts]; rw [node_pow_succ]; exact node_mem (by omega) h2
  refine eventually_mass_le (l := atTop) (δ := dl θ k) (ε := εs)
    (Xr := fun i => sFl θ (Ks i) (ts i)) (Xl := fun i => sFr θ (Ks i) (ts i))
    (Y := fun i => sGl θ (Ks i) (ts i)) (q := fun i => cornerH θ (Ks i) (ts i))
    hS.tendsto_dl hs hS.epslim
    (tendsto_sFl hKs hKsne hK hne hlim ht hdA) (tendsto_sFr hKs hKsne hK hne hlim ht hdA)
    (tendsto_sGl hKs hKsne hK hne hlim ht hdB) (tendsto_cornerH hKs hKsne hK hne hlim ht)
    ?_ ?_ ?_ ?_ hη
  · filter_upwards [hev] with i ⟨h1, h2, h3, h4, h5, h6⟩
    exact node_be_both hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 h4 h5 h2 h3 h6
  · filter_upwards [hev] with i ⟨h1, h2, h3, h4, h5, h6⟩ hb
    exact node_be_plus hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 h4 h5 h2 h3 h6
      hb
  · filter_upwards [hev] with i ⟨h1, h2, h3, h4, h5, h6⟩ hb
    exact node_be_minus hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 h4 h5 h2 hb
  · filter_upwards [hev] with i ⟨h1, _⟩ hq
    exact node_be_low hL hS.h0 hS.h1 hS.hπ (hS.poly i) (hS.eps0 i) (hS.fv i) h1 hq

end SeqData

end AngledSofa.Obtuse.PatternI.C2076.E2023
