/-
  Geometric Prime Square (GPS) Framework — Paper III Standalone Verified Lean 4.36.0 Companion
  Part VI: Gnomon Domino Chains, Cross-Chamber & Three-Pillar Sieves, and Discrete Phase Atlas
  Zero external dependencies (Init-only), zero sorry statements, zero custom axioms.
-/
set_option linter.unusedVariables false
notation "ℕ" => Nat
notation "ℤ" => Int

/- === Module: GPS_Gnomon_Chains.lean === -/
/-
  GPS_Gnomon_Chains.lean
  Lean 4.36.0 — Core Init only (zero Mathlib, zero Classical, zero set, zero by_contra, zero sorry).

  Formalizes the Gnomon Pyramid odd-composite straight-line bijection,
  exact m <-> x slope-factor duality, the Universal Telescoping Domino Chain
  theorem n_d(S_k) = x_k * x_{k+1} with constant second difference 2m,
  permanent quadratic non-residue column immunity, and the Forbidden-Slope
  mod 25 theorem for d = -1 (plus Euler's d = +41 immunity through p = 37).
-/

namespace GPS.GnomonChains

/-! ## Section 0: Elementary Parity & Inequality Helpers -/

theorem odd_factors_of_odd_mul {u v : Nat} (h : (u * v) % 2 = 1) :
    u % 2 = 1 ∧ v % 2 = 1 := by
  rw [Nat.mul_mod] at h
  have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp [hu, hv] at h ⊢

theorem four_mul_le_add_sq {x y : Nat} (hxy : x ≤ y) :
    4 * (x * y) ≤ (x + y) * (x + y) := by
  have hy : y = x + (y - x) := by omega
  rw [hy]
  have hsq :
      (x + (x + (y - x))) * (x + (x + (y - x))) =
        4 * (x * (x + (y - x))) + (y - x) * (y - x) := by
    simp only [Nat.mul_add, Nat.add_mul]
    have hc : (y - x) * x = x * (y - x) := Nat.mul_comm (y - x) x
    omega
  omega

/-! ## Section 1: Gnomon Odd-Composite Straight-Line Bijection -/

/-- Exact integer identity placing every product `(S - a)(S + 1 + a + m)`
    on the straight ray `d = m * S - a * (a + m + 1)` from the oblong spine `S(S + 1)`. -/
theorem gnomon_line_identity (S a m : Int) :
    (S - a) * (S + 1 + a + m) = S * (S + 1) + (m * S - a * (a + m + 1)) := by
  simp only [Int.mul_add, Int.sub_mul, Int.mul_one]
  have h1 : S * a = a * S := Int.mul_comm S a
  have h2 : S * m = m * S := Int.mul_comm S m
  omega

/-- Every odd composite on a Gnomon ray must have an odd slope `m`. -/
theorem gnomon_odd_slope_of_odd_prod {S a m : Nat} (ha : a ≤ S)
    (hodd : ((S - a) * (S + 1 + a + m)) % 2 = 1) :
    (S - a) % 2 = 1 ∧ (S + 1 + a + m) % 2 = 1 ∧ m % 2 = 1 := by
  have hfac := odd_factors_of_odd_mul hodd
  exact ⟨hfac.1, hfac.2, by omega⟩

/-- Forward map of the Gnomon bijection: every odd composite `n = x * y`
    in `(S^2, (S + 1)^2)` with `3 ≤ x ≤ y` maps to a unique straight ray `(a, m)`
    with `m ≥ 1` odd, `x = S - a`, `y = S + 1 + a + m`, and exact signed spine offset
    `n - S(S + 1) = m * S - a * (a + m + 1)`. -/
theorem gnomon_odd_composite_bijection {S x y : Nat}
    (hx3 : 3 ≤ x) (hxy : x ≤ y)
    (hlo : S * S < x * y) (hhi : x * y < (S + 1) * (S + 1))
    (hodd : (x * y) % 2 = 1) :
    let a := S - x
    let m := (x + y) - (2 * S + 1)
    a + 3 ≤ S ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      x = S - a ∧ y = S + 1 + a + m ∧
      ((x * y : Nat) : Int) - (S : Int) * ((S : Int) + 1) =
        (m : Int) * (S : Int) - (a : Int) * ((a : Int) + (m : Int) + 1) := by
  have hfac := odd_factors_of_odd_mul hodd
  have hx_le_S : x ≤ S := by
    rcases Nat.lt_or_ge x (S + 1) with h | h
    · omega
    · have hsq : (S + 1) * (S + 1) ≤ x * y := Nat.mul_le_mul h (by omega)
      omega
  have hS1_le_y : S + 1 ≤ y := by
    rcases Nat.lt_or_ge y (S + 1) with h | h
    · have hsq : x * y ≤ S * S := Nat.mul_le_mul hx_le_S (by omega)
      omega
    · exact h
  have hxy_ge : 2 * S + 2 ≤ x + y := by
    rcases Nat.lt_or_ge (x + y) (2 * S + 2) with h | h
    · have hle : x + y ≤ 2 * S := by omega
      have hsq1 : (x + y) * (x + y) ≤ (2 * S) * (2 * S) := Nat.mul_le_mul hle hle
      have hsq2 : 4 * (x * y) ≤ (x + y) * (x + y) := four_mul_le_add_sq hxy
      have h2S : (2 * S) * (2 * S) = 4 * (S * S) := by
        calc (2 * S) * (2 * S) = 2 * (S * (2 * S)) := Nat.mul_assoc 2 S (2 * S)
        _ = 2 * (S * 2 * S) := by rw [← Nat.mul_assoc S 2 S]
        _ = 2 * (2 * S * S) := by rw [Nat.mul_comm S 2]
        _ = 2 * (2 * (S * S)) := by rw [Nat.mul_assoc 2 S S]
        _ = 4 * (S * S) := by omega
      omega
    · exact h
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  have h_xy_int : ((x * y : Nat) : Int) = (x : Int) * (y : Int) := Int.natCast_mul x y
  have h_x_int : (x : Int) = (S : Int) - ((S - x : Nat) : Int) := by omega
  have h_y_int :
      (y : Int) = (S : Int) + 1 + ((S - x : Nat) : Int) + (((x + y) - (2 * S + 1) : Nat) : Int) := by
    omega
  rw [h_xy_int, h_x_int, h_y_int,
      gnomon_line_identity (S : Int) ((S - x : Nat) : Int) (((x + y) - (2 * S + 1) : Nat) : Int)]
  omega

/-- Exact mutual-inverse roundtrip proving the forward map `(x, y) ↦ (S - x, (x + y) - (2S + 1))`
    and reverse map `(a, m) ↦ (S - a, S + 1 + a + m)` form a bijection on odd factorizations. -/
theorem gnomon_line_bijection_roundtrip {S a m : Nat}
    (ha : a + 3 ≤ S) (hm : 1 ≤ m) (hmodd : m % 2 = 1) (hxodd : (S - a) % 2 = 1) :
    let x := S - a
    let y := S + 1 + a + m
    3 ≤ x ∧ x ≤ y ∧ (x * y) % 2 = 1 ∧
      S - x = a ∧ (x + y) - (2 * S + 1) = m := by
  dsimp only
  have hyodd : (S + 1 + a + m) % 2 = 1 := by omega
  have hprod_odd : ((S - a) * (S + 1 + a + m)) % 2 = 1 := by
    rw [Nat.mul_mod, hxodd, hyodd]
  exact ⟨by omega, by omega, hprod_odd, by omega, by omega⟩

/-! ## Section 2: Master Crossing Equation & Exact `m ↔ x` Slope–Factor Duality -/

/-- Master Crossing Equation: whenever `m * x = a^2 + a + d`, the ring `S = a + x`
    produces the exact factorization `S(S + 1) + d = x * (m + x + 2a + 1)`. -/
theorem master_crossing_identity (d a m x : Int) (h : m * x = a * a + a + d) :
    (a + x) * (a + x + 1) + d = x * (m + x + 2 * a + 1) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_one]
  have h1 : x * a = a * x := Int.mul_comm x a
  have h2 : x * m = m * x := Int.mul_comm x m
  have h3 : x * (2 * a) = 2 * (a * x) := by
    calc x * (2 * a) = x * 2 * a := (Int.mul_assoc x 2 a).symm
    _ = 2 * x * a := by rw [Int.mul_comm x 2]
    _ = 2 * (x * a) := Int.mul_assoc 2 x a
    _ = 2 * (a * x) := by rw [Int.mul_comm x a]
  omega

/-- Exact `m ↔ x` Slope–Factor Duality: swapping slope `m` and smaller factor `x`
    yields a twin crossing on the same column `d` sharing the identical large factor
    `y = m + x + 2a + 1`, with exact straight-line offsets in both directions. -/
theorem slope_factor_duality (d a m x : Int) (h : m * x = a * a + a + d) :
    let y := m + x + 2 * a + 1
    (a + x) * (a + x + 1) + d = x * y ∧
      (a + m) * (a + m + 1) + d = m * y ∧
      m * (a + x) - a * (a + m + 1) = d ∧
      x * (a + m) - a * (a + x + 1) = d := by
  dsimp only
  have h1 := master_crossing_identity d a m x h
  have hswap : x * m = a * a + a + d := by rw [Int.mul_comm]; exact h
  have h2 := master_crossing_identity d a x m hswap
  have hy_eq : x + m + 2 * a + 1 = m + x + 2 * a + 1 := by omega
  rw [hy_eq] at h2
  have hoff1 : m * (a + x) - a * (a + m + 1) = d := by
    simp only [Int.mul_add, Int.mul_one]
    have hc : m * a = a * m := Int.mul_comm m a
    omega
  have hoff2 : x * (a + m) - a * (a + x + 1) = d := by
    simp only [Int.mul_add, Int.mul_one]
    have hc : x * a = a * x := Int.mul_comm x a
    omega
  exact ⟨h1, h2, hoff1, hoff2⟩

/-! ## Section 3: Universal Telescoping Domino Chain & Constant Second Difference -/

def chainA (m r k : Int) : Int := m * k + r
def chainX (m r c k : Int) : Int := m * (k * k) + (2 * r + 1) * k + c
def chainS (m r c k : Int) : Int := chainA m r k + chainX m r c k

/-- Every step `k` along branch `a ≡ r (mod m)` satisfies the Master Crossing Equation. -/
theorem chain_master_eq (d m r c k : Int) (hroot : r * r + r + d = m * c) :
    m * chainX m r c k = chainA m r k * chainA m r k + chainA m r k + d := by
  unfold chainA chainX
  simp only [Int.mul_add, Int.add_mul, Int.one_mul]
  have h_mk2 : m * k * (m * k) = m * (m * (k * k)) := by
    calc m * k * (m * k) = m * (k * (m * k)) := Int.mul_assoc m k (m * k)
    _ = m * (k * m * k) := by rw [← Int.mul_assoc k m k]
    _ = m * (m * k * k) := by rw [Int.mul_comm k m]
    _ = m * (m * (k * k)) := by rw [Int.mul_assoc m k k]
  have h_mrk1 : m * k * r = m * (r * k) := by
    rw [Int.mul_assoc, Int.mul_comm k r]
  have h_mrk2 : r * (m * k) = m * (r * k) := by
    rw [← Int.mul_assoc, Int.mul_comm r m, Int.mul_assoc]
  have h_2mrk : m * (2 * r * k) = 2 * (m * (r * k)) := by
    calc m * (2 * r * k) = m * (2 * (r * k)) := by rw [Int.mul_assoc 2 r k]
    _ = m * 2 * (r * k) := (Int.mul_assoc m 2 (r * k)).symm
    _ = 2 * m * (r * k) := by rw [Int.mul_comm m 2]
    _ = 2 * (m * (r * k)) := Int.mul_assoc 2 m (r * k)
  omega

/-- Exact Domino Step: the larger factor `y_k = m + x_k + 2a_k + 1` equals `x_{k+1}` identically. -/
theorem chain_domino_step (m r c k : Int) :
    chainX m r c (k + 1) = m + chainX m r c k + 2 * chainA m r k + 1 := by
  unfold chainA chainX
  simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
  omega

/-- Universal Telescoping Domino Chain Theorem:
    for ANY column `d` and ANY slope `m` with `r^2 + r + d = m * c`,
    `n_d(S_k) = S_k(S_k + 1) + d = x_k * x_{k+1}` for all `k : Int`. -/
theorem universal_telescoping_chain (d m r c k : Int) (hroot : r * r + r + d = m * c) :
    chainS m r c k * (chainS m r c k + 1) + d = chainX m r c k * chainX m r c (k + 1) := by
  unfold chainS
  rw [master_crossing_identity d (chainA m r k) m (chainX m r c k)
        (chain_master_eq d m r c k hroot)]
  rw [← chain_domino_step m r c k]

/-- Exact linear first difference of crossing rings along any fixed slope `m`. -/
theorem chain_first_diff (m r c k : Int) :
    chainS m r c (k + 1) - chainS m r c k = 2 * (m * k) + 2 * m + 2 * r + 1 := by
  have hx := chain_domino_step m r c k
  unfold chainS chainA at hx ⊢
  simp only [Int.mul_add, Int.mul_one] at hx ⊢
  omega

/-- Exact constant second difference `Δ² S_k = 2m` along every crossing branch. -/
theorem chain_second_diff (m r c k : Int) :
    chainS m r c (k + 2) - 2 * chainS m r c (k + 1) + chainS m r c k = 2 * m := by
  have h1 := chain_first_diff m r c k
  have h2 := chain_first_diff m r c (k + 1)
  have hk : k + 1 + 1 = k + 2 := by omega
  rw [hk] at h2
  simp only [Int.mul_add, Int.mul_one] at h2
  omega

/-! ## Section 4: Quadratic Non-Residue Column Immunity & Forbidden-Slope Theorems -/

/-- General Quadratic Non-Residue Immunity Theorem:
    if `Δ = 1 - 4d` is never a square modulo `p`, then `p` can NEVER divide `S(S + 1) + d`. -/
theorem quadratic_nonresidue_immunity (p : Nat) (d : Int)
    (hno : ∀ t : Int, (t * t - (1 - 4 * d)) % (p : Int) ≠ 0) :
    ∀ S : Int, (S * S + S + d) % (p : Int) ≠ 0 := by
  intro S hdiv
  have h4 : (4 * (S * S + S + d)) % (p : Int) = 0 := by
    rw [Int.mul_emod, hdiv, Int.mul_zero, Int.zero_emod]
  have hid : 4 * (S * S + S + d) = (2 * S + 1) * (2 * S + 1) - (1 - 4 * d) := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    have h2S : 2 * S * (2 * S) = 4 * (S * S) := by
      calc 2 * S * (2 * S) = 2 * (S * (2 * S)) := Int.mul_assoc 2 S (2 * S)
      _ = 2 * (S * 2 * S) := by rw [← Int.mul_assoc S 2 S]
      _ = 2 * (2 * S * S) := by rw [Int.mul_comm S 2]
      _ = 2 * (2 * (S * S)) := by rw [Int.mul_assoc 2 S S]
      _ = 4 * (S * S) := by omega
    omega
  rw [hid] at h4
  exact hno (2 * S + 1) h4

theorem poly_emod_eq (S r m d : Int) (h : S % m = r % m) :
    (S * S + S + d) % m = (r * r + r + d) % m := by
  rw [Int.add_emod (S * S + S) d m, Int.add_emod (S * S) S m, Int.mul_emod S S m]
  rw [Int.add_emod (r * r + r) d m, Int.add_emod (r * r) r m, Int.mul_emod r r m]
  rw [h]

/-- Finite-residue lifting theorem: verifying `(r^2 + r + d) % m ≠ 0` on `Fin m`
    establishes `(S^2 + S + d) % m ≠ 0` for all `S : Int`. -/
theorem gnomon_mod_check (m : Nat) (hm : 0 < m) (d : Int)
    (hfin : ∀ r : Fin m, (((r.val : Int) * (r.val : Int) + (r.val : Int) + d) % (m : Int)) ≠ 0) :
    ∀ S : Int, (S * S + S + d) % (m : Int) ≠ 0 := by
  intro S
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hnonneg : 0 ≤ S % (m : Int) := Int.emod_nonneg S hm_ne
  have hlt : S % (m : Int) < (m : Int) := Int.emod_lt_of_pos S hm_pos
  have hr_eq : ((S % (m : Int)).toNat : Int) = S % (m : Int) := Int.toNat_of_nonneg hnonneg
  have hr_lt : (S % (m : Int)).toNat < m := Int.ofNat_lt.mp (by rw [hr_eq]; exact hlt)
  have hmod_eq : S % (m : Int) = ((S % (m : Int)).toNat : Int) % (m : Int) := by
    rw [hr_eq, Int.emod_emod]
  rw [poly_emod_eq S ((S % (m : Int)).toNat : Int) (m : Int) d hmod_eq]
  exact hfin ⟨(S % (m : Int)).toNat, hr_lt⟩

/-- Bridge from column immunity to Forbidden Slopes:
    if `k` never divides `a^2 + a + d`, then `k` can NEVER divide any ray slope `m`
    crossing column `d`. -/
theorem forbidden_slope_of_col_immunity (d a m x : Int) (k : Nat)
    (hcross : m * x = a * a + a + d)
    (himm : (a * a + a + d) % (k : Int) ≠ 0) :
    m % (k : Int) ≠ 0 := by
  intro hm
  apply himm
  rw [← hcross, Int.mul_emod, hm, Int.zero_mul, Int.zero_emod]

/-- Mod-25 Column Immunity for `d = -1`: `25` NEVER divides `a^2 + a - 1`. -/
theorem col_d_neg1_mod25 (a : Int) : (a * a + a - 1) % 25 ≠ 0 := by
  have h := gnomon_mod_check 25 (by decide) (-1) (by decide) a
  have hsub : a * a + a - 1 = a * a + a + (-1) := by omega
  rw [hsub]
  exact h

/-- Forbidden-Slope Mod-25 Theorem for Highway `d = -1`:
    no ray of slope divisible by `25` can ever intersect column `d = -1`. -/
theorem forbidden_slope_mod25_d_neg1 (a m x : Int) (hcross : m * x = a * a + a - 1) :
    m % 25 ≠ 0 := by
  have hsub : a * a + a - 1 = a * a + a + (-1) := by omega
  rw [hsub] at hcross
  exact forbidden_slope_of_col_immunity (-1) a m x 25 hcross
    (gnomon_mod_check 25 (by decide) (-1) (by decide) a)

/-- Complete small Forbidden-Slope bans on Highway `d = -1`:
    every crossing slope `m` is permanently immune to `3, 7, 13, 17, 23, 25`. -/
theorem forbidden_slopes_d_neg1 (a m x : Int) (hcross : m * x = a * a + a - 1) :
    m % 3 ≠ 0 ∧ m % 7 ≠ 0 ∧ m % 13 ≠ 0 ∧ m % 17 ≠ 0 ∧ m % 23 ≠ 0 ∧ m % 25 ≠ 0 := by
  have hsub : a * a + a - 1 = a * a + a + (-1) := by omega
  rw [hsub] at hcross
  exact ⟨
    forbidden_slope_of_col_immunity (-1) a m x 3  hcross (gnomon_mod_check 3  (by decide) (-1) (by decide) a),
    forbidden_slope_of_col_immunity (-1) a m x 7  hcross (gnomon_mod_check 7  (by decide) (-1) (by decide) a),
    forbidden_slope_of_col_immunity (-1) a m x 13 hcross (gnomon_mod_check 13 (by decide) (-1) (by decide) a),
    forbidden_slope_of_col_immunity (-1) a m x 17 hcross (gnomon_mod_check 17 (by decide) (-1) (by decide) a),
    forbidden_slope_of_col_immunity (-1) a m x 23 hcross (gnomon_mod_check 23 (by decide) (-1) (by decide) a),
    forbidden_slope_of_col_immunity (-1) a m x 25 hcross (gnomon_mod_check 25 (by decide) (-1) (by decide) a)
  ⟩

/-- Euler's Highway `d = +41` (`Δ = -163`): permanent immunity to all 11 odd primes `3..37`
    for both column values `S(S + 1) + 41` and every crossing slope `m`. -/
theorem immune_euler41_column (S : Int) :
    (S * S + S + 41) % 3 ≠ 0 ∧ (S * S + S + 41) % 5 ≠ 0 ∧ (S * S + S + 41) % 7 ≠ 0 ∧
    (S * S + S + 41) % 11 ≠ 0 ∧ (S * S + S + 41) % 13 ≠ 0 ∧ (S * S + S + 41) % 17 ≠ 0 ∧
    (S * S + S + 41) % 19 ≠ 0 ∧ (S * S + S + 41) % 23 ≠ 0 ∧ (S * S + S + 41) % 29 ≠ 0 ∧
    (S * S + S + 41) % 31 ≠ 0 ∧ (S * S + S + 41) % 37 ≠ 0 :=
  ⟨gnomon_mod_check 3  (by decide) 41 (by decide) S,
   gnomon_mod_check 5  (by decide) 41 (by decide) S,
   gnomon_mod_check 7  (by decide) 41 (by decide) S,
   gnomon_mod_check 11 (by decide) 41 (by decide) S,
   gnomon_mod_check 13 (by decide) 41 (by decide) S,
   gnomon_mod_check 17 (by decide) 41 (by decide) S,
   gnomon_mod_check 19 (by decide) 41 (by decide) S,
   gnomon_mod_check 23 (by decide) 41 (by decide) S,
   gnomon_mod_check 29 (by decide) 41 (by decide) S,
   gnomon_mod_check 31 (by decide) 41 (by decide) S,
   gnomon_mod_check 37 (by decide) 41 (by decide) S⟩

theorem forbidden_slopes_euler41 (a m x : Int) (hcross : m * x = a * a + a + 41) :
    m % 3 ≠ 0 ∧ m % 5 ≠ 0 ∧ m % 7 ≠ 0 ∧ m % 11 ≠ 0 ∧ m % 13 ≠ 0 ∧ m % 17 ≠ 0 ∧
    m % 19 ≠ 0 ∧ m % 23 ≠ 0 ∧ m % 29 ≠ 0 ∧ m % 31 ≠ 0 ∧ m % 37 ≠ 0 := by
  have himm := immune_euler41_column a
  exact ⟨
    forbidden_slope_of_col_immunity 41 a m x 3  hcross himm.1,
    forbidden_slope_of_col_immunity 41 a m x 5  hcross himm.2.1,
    forbidden_slope_of_col_immunity 41 a m x 7  hcross himm.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 11 hcross himm.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 13 hcross himm.2.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 17 hcross himm.2.2.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 19 hcross himm.2.2.2.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 23 hcross himm.2.2.2.2.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 29 hcross himm.2.2.2.2.2.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 31 hcross himm.2.2.2.2.2.2.2.2.2.1,
    forbidden_slope_of_col_immunity 41 a m x 37 hcross himm.2.2.2.2.2.2.2.2.2.2
  ⟩

/-! ## Section 5: Concrete Instantiations Verified by Kernel -/

/-- `S = 14, d = -1`: `14 * 15 - 1 = 209 = 11 * 19` from the `m = 1` domino chain at `k = 3`. -/
theorem witness_S14_d_neg1 :
    chainS 1 0 (-1) 3 = 14 ∧
    chainX 1 0 (-1) 3 = 11 ∧
    chainX 1 0 (-1) 4 = 19 ∧
    chainS 1 0 (-1) 3 * (chainS 1 0 (-1) 3 + 1) + (-1) = 11 * 19 := by
  decide

/-- `S = 41, d = +41`: `41 * 42 + 41 = 41 * 43` from Euler's `m = 1` domino chain at `k = 0`. -/
theorem witness_euler41_chain :
    chainS 1 0 41 0 = 41 ∧
    chainX 1 0 41 0 = 41 ∧
    chainX 1 0 41 1 = 43 ∧
    chainS 1 0 41 0 * (chainS 1 0 41 0 + 1) + 41 = 41 * 43 := by
  decide

/-- Twin Duality Witness at `a = 14, d = -1`: `S = 25 (649 = 11 * 59)` and `S = 33 (1121 = 19 * 59)`
    share the exact same large factor `y = 59`. -/
theorem witness_duality_a14 :
    (14 + 11) * (14 + 11 + 1) + (-1) = 11 * 59 ∧
    (14 + 19) * (14 + 19 + 1) + (-1) = 19 * 59 := by
  have h := slope_factor_duality (-1) 14 19 11 (by decide)
  exact ⟨h.1, h.2.1⟩

/-! ## Section 6: Square-Completion & Global Lower-Chamber Slope-Repellence Theorems -/

theorem sq_sub_sq_eq (a h : Int) :
    (a + h) * (a + h) - h * h = a * (a + 2 * h) := by
  simp only [Int.mul_add, Int.add_mul]
  have hc : h * a = a * h := Int.mul_comm h a
  have h2a : a * (2 * h) = 2 * (a * h) := by
    calc a * (2 * h) = (2 * h) * a := Int.mul_comm a (2 * h)
    _ = 2 * (h * a) := Int.mul_assoc 2 h a
    _ = 2 * (a * h) := by rw [hc]
  omega

/-- Pure-integer Square-Completion Identity for any odd slope `m = 2h - 1`:
    `(2h - 1) * S - a * (a + (2h - 1) + 1) = d  ↔  (2h - 1) * S = (a + h)^2 - h^2 + d`. -/
theorem gnomon_square_completion (S a h d : Int) :
    (2 * h - 1) * S - a * (a + (2 * h - 1) + 1) = d ↔
      (2 * h - 1) * S = (a + h) * (a + h) - h * h + d := by
  have hlin : a + (2 * h - 1) + 1 = a + 2 * h := by omega
  rw [hlin, sq_sub_sq_eq a h]
  omega

/-- Same-Slope Difference-of-Squares Cancellation: two columns `d1, d2` sharing odd slope
    `m = 2h - 1` on the same ring `S` satisfy `A1^2 - A2^2 = d2 - d1`. -/
theorem same_slope_diff_squares (S h A1 A2 d1 d2 : Int)
    (h1 : (2 * h - 1) * S = A1 * A1 - h * h + d1)
    (h2 : (2 * h - 1) * S = A2 * A2 - h * h + d2) :
    A1 * A1 - A2 * A2 = d2 - d1 := by
  omega

theorem int_sq_mod4 (A : Int) : (A * A) % 4 = 0 ∨ (A * A) % 4 = 1 := by
  rw [Int.mul_emod]
  have hm0 : 0 ≤ A % 4 := Int.emod_nonneg A (by decide)
  have hm4 : A % 4 < 4 := Int.emod_lt_of_pos A (by decide)
  have hcases : A % 4 = 0 ∨ A % 4 = 1 ∨ A % 4 = 2 ∨ A % 4 = 3 := by omega
  rcases hcases with r | r | r | r <;> simp [r]

/-- Zero Same-Slope Overlap for Gap ≡ 2 (mod 4) (including all adjacent odd columns `(d, d + 2)`). -/
theorem no_same_slope_gap_2_mod_4 (A1 A2 d1 d2 : Int)
    (hdiff : A1 * A1 - A2 * A2 = d2 - d1) :
    (d2 - d1) % 4 ≠ 2 := by
  rw [← hdiff, Int.sub_emod]
  rcases int_sq_mod4 A1 with h1 | h1 <;> rcases int_sq_mod4 A2 with h2 | h2 <;> simp [h1, h2]

theorem same_slope_adjacent_impossible (S h A1 A2 d : Int)
    (h1 : (2 * h - 1) * S = A1 * A1 - h * h + d)
    (h2 : (2 * h - 1) * S = A2 * A2 - h * h + (d + 2)) :
    False := by
  have hdiff : A1 * A1 - A2 * A2 = (d + 2) - d :=
    same_slope_diff_squares S h A1 A2 d (d + 2) h1 h2
  have hmod := no_same_slope_gap_2_mod_4 A1 A2 d (d + 2) hdiff
  omega

theorem int_sq_mod2 (A : Int) : (A * A) % 2 = A % 2 := by
  rw [Int.mul_emod]
  have hm0 : 0 ≤ A % 2 := Int.emod_nonneg A (by decide)
  have hm2 : A % 2 < 2 := Int.emod_lt_of_pos A (by decide)
  have hcases : A % 2 = 0 ∨ A % 2 = 1 := by omega
  rcases hcases with r | r <;> simp [r]

theorem parity_step_of_even_sq_diff {A1 A2 : Int} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2)
    (hlt : A2 * A2 < A1 * A1) (heven : (A1 * A1 - A2 * A2) % 2 = 0) :
    A2 + 2 ≤ A1 := by
  have hA2_lt_A1 : A2 < A1 := by
    have hdisj : A2 < A1 ∨ A1 ≤ A2 := by omega
    rcases hdisj with h | h
    · exact h
    · have hsq : A1 * A1 ≤ A2 * A2 := Int.mul_le_mul h h hA1 (by omega)
      omega
  have hm1 : (A1 * A1) % 2 = A1 % 2 := int_sq_mod2 A1
  have hm2 : (A2 * A2) % 2 = A2 % 2 := int_sq_mod2 A2
  have h01 : 0 ≤ A1 % 2 ∧ A1 % 2 < 2 := ⟨Int.emod_nonneg A1 (by decide), Int.emod_lt_of_pos A1 (by decide)⟩
  have h02 : 0 ≤ A2 % 2 ∧ A2 % 2 < 2 := ⟨Int.emod_nonneg A2 (by decide), Int.emod_lt_of_pos A2 (by decide)⟩
  have hsub : ((A1 * A1) % 2 - (A2 * A2) % 2) % 2 = 0 := by
    rw [← Int.sub_emod]; exact heven
  have hpeq : A1 % 2 = A2 % 2 := by
    rw [hm1, hm2] at hsub
    have ha : A1 % 2 = 0 ∨ A1 % 2 = 1 := by omega
    have hb : A2 % 2 = 0 ∨ A2 % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hsub <;> omega
  omega

theorem four_linear_le_diff_sq {A1 A2 : Int} (hA2 : 0 ≤ A2) (hstep : A2 + 2 ≤ A1) :
    4 * A2 + 4 ≤ A1 * A1 - A2 * A2 := by
  have hsq : (A2 + 2) * (A2 + 2) ≤ A1 * A1 :=
    Int.mul_le_mul hstep hstep (by omega) (by omega)
  have hexp : (A2 + 2) * (A2 + 2) = A2 * A2 + 4 * A2 + 4 := by
    simp only [Int.mul_add, Int.add_mul]
    have hc : 2 * A2 = A2 * 2 := Int.mul_comm 2 A2
    omega
  omega

/-- Zero Same-Slope Overlap for Gap 4: `A1^2 - A2^2 = 4` has no solution with `A2 ≥ 1`. -/
theorem no_same_slope_gap_4 (A1 A2 : Int) (hA1 : 0 ≤ A1) (hA2 : 1 ≤ A2)
    (heq : A1 * A1 - A2 * A2 = 4) : False := by
  have hstep : A2 + 2 ≤ A1 := parity_step_of_even_sq_diff hA1 (by omega) (by omega) (by rw [heq]; decide)
  have hlin := four_linear_le_diff_sq (by omega) hstep
  omega

/-- Exact finite overlap classification for Euler's pair `(+17, +41)` (`gap = 24`):
    only `(A1, A2) ∈ {(7, 5), (5, 1)}` can ever occur. -/
theorem euler_17_41_finite_overlaps (A1 A2 : Int) (hA1 : 0 ≤ A1) (hA2 : 1 ≤ A2)
    (heq : A1 * A1 - A2 * A2 = 24) :
    (A1 = 7 ∧ A2 = 5) ∨ (A1 = 5 ∧ A2 = 1) := by
  have hstep : A2 + 2 ≤ A1 := parity_step_of_even_sq_diff hA1 (by omega) (by omega) (by rw [heq]; decide)
  have hlin := four_linear_le_diff_sq (by omega) hstep
  have hA2_le : A2 ≤ 5 := by omega
  have hA1_lt : A1 ≤ 7 := by
    have hdisj : 7 < A1 ∨ A1 ≤ 7 := by omega
    rcases hdisj with h | h
    · have h8 : 8 ≤ A1 := by omega
      have h64 : 8 * 8 ≤ A1 * A1 := Int.mul_le_mul h8 h8 (by decide) (by omega)
      have h25 : A2 * A2 ≤ 5 * 5 := Int.mul_le_mul hA2_le hA2_le (by omega) (by decide)
      omega
    · exact h
  have h2 : A2 = 1 ∨ A2 = 2 ∨ A2 = 3 ∨ A2 = 4 ∨ A2 = 5 := by omega
  have h1 : A1 = 0 ∨ A1 = 1 ∨ A1 = 2 ∨ A1 = 3 ∨ A1 = 4 ∨ A1 = 5 ∨ A1 = 6 ∨ A1 = 7 := by omega
  rcases h2 with r2 | r2 | r2 | r2 | r2 <;> rcases h1 with r1 | r1 | r1 | r1 | r1 | r1 | r1 | r1 <;>
    simp [r1, r2] at heq ⊢

/-- Global Lower-Chamber Slope-Repellence Theorem (pure integer form of `4√(mS + h² + 1) + 4`):
    any two odd columns `d1 < d2 ≤ -1` sharing odd slope `m = 2h - 1` at ring `S`
    must satisfy `4 * A2 + 4 ≤ d2 - d1` and `16 * ((2h - 1)*S + h² + 1) ≤ (d2 - d1 - 4)²`. -/
theorem lower_chamber_slope_repellence (S h a1 a2 d1 d2 : Int)
    (_hh : 1 ≤ h) (_hS : 1 ≤ S)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hd12 : d1 < d2) (hd2 : d2 ≤ -1) (heven : (d2 - d1) % 2 = 0)
    (h1 : (2 * h - 1) * S = (a1 + h) * (a1 + h) - h * h + d1)
    (h2 : (2 * h - 1) * S = (a2 + h) * (a2 + h) - h * h + d2) :
    let A2 := a2 + h
    4 * A2 + 4 ≤ d2 - d1 ∧
      16 * ((2 * h - 1) * S + h * h + 1) ≤ (d2 - d1 - 4) * (d2 - d1 - 4) := by
  dsimp only
  have hdiff : (a1 + h) * (a1 + h) - (a2 + h) * (a2 + h) = d2 - d1 :=
    same_slope_diff_squares S h (a1 + h) (a2 + h) d1 d2 h1 h2
  have hstep : (a2 + h) + 2 ≤ a1 + h :=
    parity_step_of_even_sq_diff (by omega) (by omega) (by omega) (by rw [hdiff]; exact heven)
  have hlin := four_linear_le_diff_sq (by omega) hstep
  have hlin2 : 4 * (a2 + h) + 4 ≤ d2 - d1 := by omega
  have h4le : 4 * (a2 + h) ≤ d2 - d1 - 4 := by omega
  have hsq : (4 * (a2 + h)) * (4 * (a2 + h)) ≤ (d2 - d1 - 4) * (d2 - d1 - 4) :=
    Int.mul_le_mul h4le h4le (by omega) (by omega)
  have h16 : (4 * (a2 + h)) * (4 * (a2 + h)) = 16 * ((a2 + h) * (a2 + h)) := by
    calc (4 * (a2 + h)) * (4 * (a2 + h))
        = 4 * ((a2 + h) * (4 * (a2 + h))) := Int.mul_assoc 4 (a2 + h) (4 * (a2 + h))
      _ = 4 * ((a2 + h) * 4 * (a2 + h)) := by rw [← Int.mul_assoc (a2 + h) 4 (a2 + h)]
      _ = 4 * (4 * (a2 + h) * (a2 + h)) := by rw [Int.mul_comm (a2 + h) 4]
      _ = 4 * (4 * ((a2 + h) * (a2 + h))) := by rw [Int.mul_assoc 4 (a2 + h) (a2 + h)]
      _ = 16 * ((a2 + h) * (a2 + h)) := by omega
  have hA2_lb : (2 * h - 1) * S + h * h + 1 ≤ (a2 + h) * (a2 + h) := by omega
  exact ⟨hlin2, by omega⟩

/-- Single-Hit Large-Slope Injectivity in `(-S, 0)`:
    any odd slope `m = 2h - 1` with `S ≤ 16 * m` hits AT MOST ONE odd column in `(-S, 0)`. -/
theorem single_hit_large_slope_lower_chamber (S h a1 a2 d1 d2 : Int)
    (hh : 1 ≤ h) (hS : 1 ≤ S)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2)
    (hd1_lo : -S < d1) (hd12 : d1 < d2) (hd2 : d2 ≤ -1) (heven : (d2 - d1) % 2 = 0)
    (h1 : (2 * h - 1) * S = (a1 + h) * (a1 + h) - h * h + d1)
    (h2 : (2 * h - 1) * S = (a2 + h) * (a2 + h) - h * h + d2)
    (hlarge : S ≤ 16 * (2 * h - 1)) : False := by
  have hrep := lower_chamber_slope_repellence S h a1 a2 d1 d2 hh hS ha1 ha2 hd12 hd2 heven h1 h2
  have hgap_ub : d2 - d1 - 4 ≤ S := by omega
  have hgap_nonneg : 0 ≤ d2 - d1 - 4 := by omega
  have hsq_ub : (d2 - d1 - 4) * (d2 - d1 - 4) ≤ S * S :=
    Int.mul_le_mul hgap_ub hgap_ub hgap_nonneg (by omega)
  have hS2_le : S * S ≤ 16 * ((2 * h - 1) * S) := by
    have hmul := Int.mul_le_mul_of_nonneg_right hlarge (by omega : 0 ≤ S)
    rw [Int.mul_assoc] at hmul
    exact hmul
  have hh2 : 1 ≤ h * h := Int.mul_le_mul hh hh (by decide) (by omega)
  omega

/-- Column coordinate formula along a fixed slope `m = 2h - 1` stepping by `A_j = A_0 + 2j`. -/
def slopeHitD (m S h A0 j : Int) : Int :=
  m * S + h * h - (A0 + 2 * j) * (A0 + 2 * j)

/-- First difference between consecutive same-slope hits in `(-S, 0)`. -/
theorem slope_hit_first_diff (m S h A0 j : Int) :
    slopeHitD m S h A0 (j + 1) - slopeHitD m S h A0 j = -(4 * (A0 + 2 * j) + 4) := by
  unfold slopeHitD
  simp only [Int.mul_add, Int.add_mul]
  have hc1 : A0 * (2 * j) = (2 * j) * A0 := Int.mul_comm A0 (2 * j)
  have hc2 : A0 * 2 = 2 * A0 := Int.mul_comm A0 2
  have hc3 : (2 * j) * 2 = 2 * (2 * j) := Int.mul_comm (2 * j) 2
  omega

/-- Constant Second Difference `Δ² d = -8` along EVERY slope `m` (independent of `S` and `m`). -/
theorem slope_hit_const_second_diff (m S h A0 j : Int) :
    slopeHitD m S h A0 (j + 2) - 2 * slopeHitD m S h A0 (j + 1) + slopeHitD m S h A0 j = -8 := by
  have h1 := slope_hit_first_diff m S h A0 j
  have h2 := slope_hit_first_diff m S h A0 (j + 1)
  have hj : j + 1 + 1 = j + 2 := by omega
  rw [hj] at h2
  simp only [Int.mul_add, Int.mul_one] at h2
  omega

/-! ## Section 7: 3-World Unification, Column Self-Multiplication, Autonomous Prime-Birth, & Twin-Echo Symmetry -/

/-- Column quadratic polynomial `f_d(S) = S * (S + 1) + d` along Gnomon column `d`. -/
def colF (d S : Int) : Int :=
  S * (S + 1) + d

/-- Exact vertical difference between ring `b` and ring `a` on column `d`:
    `f_d(b) - f_d(a) = (b - a) * (b + a + 1)`. -/
theorem colF_diff (d a b : Int) :
    colF d b - colF d a = (b - a) * (b + a + 1) := by
  unfold colF
  simp only [Int.mul_add, Int.sub_mul, Int.mul_one]
  have h1 : b * a = a * b := Int.mul_comm b a
  omega

private theorem two_mul_sq (x : Int) : (2 * x) * (2 * x) = 4 * (x * x) := by
  have h22 : (2 : Int) * 2 = 4 := rfl
  calc (2 * x) * (2 * x) = (2 * 2) * (x * x) := by ac_rfl
    _ = 4 * (x * x) := by rw [h22]

/-- 3-World Unification (Gnomon Pyramid ↔ Fermat Shells ↔ 2D Hyperbola):
    when `x = S + t - v`, `q = S + t + v`, and `x * q = f_d(S)`, the Gnomon slope
    equals `m = 2t - 1` (`h = t`), square-completion `a + t` equals `v`,
    `4 * f_d(S) = (2S + 1)^2 - (1 - 4d)`, and `(2t - 1)(4S + 2t + 1) = (2v)^2 - (1 - 4d)`. -/
theorem three_world_unification (S x q d t v : Int)
    (hx : x = S + t - v) (hq : q = S + t + v) (hprod : colF d S = x * q) :
    let a := S - x
    let m := x + q - (2 * S + 1)
    m = 2 * t - 1 ∧
      a + t = v ∧
      (S - a) * (S + 1 + a + m) = x * q ∧
      4 * colF d S = (2 * S + 1) * (2 * S + 1) - (1 - 4 * d) ∧
      (2 * t - 1) * (4 * S + 2 * t + 1) = (2 * v) * (2 * v) - (1 - 4 * d) := by
  dsimp only
  have hsq_4n : 4 * colF d S = (2 * S + 1) * (2 * S + 1) - (1 - 4 * d) := by
    unfold colF
    simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
    have hc : S * 2 = 2 * S := Int.mul_comm S 2
    have h4S2 : (2 * S) * (2 * S) = 4 * (S * S) := two_mul_sq S
    omega
  have hdiff_sq : x * q = (S + t) * (S + t) - v * v := by
    rw [hx, hq]
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul]
    have hc1 : S * v = v * S := Int.mul_comm S v
    have hc2 : t * v = v * t := Int.mul_comm t v
    omega
  have hmaster : (2 * t - 1) * (4 * S + 2 * t + 1) = (2 * v) * (2 * v) - (1 - 4 * d) := by
    have h4n_t : 4 * colF d S = 4 * ((S + t) * (S + t)) - 4 * (v * v) := by
      rw [hprod, hdiff_sq]; omega
    have hSt_exp : 4 * ((S + t) * (S + t)) = 4 * (S * S) + 8 * (S * t) + 4 * (t * t) := by
      simp only [Int.add_mul, Int.mul_add]
      have hc : t * S = S * t := Int.mul_comm t S
      omega
    have hlhs_exp : (2 * t - 1) * (4 * S + 2 * t + 1) =
        8 * (S * t) + 4 * (t * t) - 4 * S - 1 := by
      simp only [Int.sub_mul, Int.mul_add, Int.one_mul]
      have hts : 2 * t * (4 * S) = 8 * (S * t) := by
        calc 2 * t * (4 * S) = 2 * (t * (4 * S)) := Int.mul_assoc 2 t (4 * S)
          _ = 2 * (t * 4 * S) := by rw [← Int.mul_assoc t 4 S]
          _ = 2 * (4 * t * S) := by rw [Int.mul_comm t 4]
          _ = 2 * (4 * (t * S)) := by rw [Int.mul_assoc 4 t S]
          _ = 8 * (S * t) := by rw [Int.mul_comm t S]; omega
      have htt : 2 * t * (2 * t) = 4 * (t * t) := by
        calc 2 * t * (2 * t) = 2 * (t * (2 * t)) := Int.mul_assoc 2 t (2 * t)
          _ = 2 * (t * 2 * t) := by rw [← Int.mul_assoc t 2 t]
          _ = 2 * (2 * t * t) := by rw [Int.mul_comm t 2]
          _ = 2 * (2 * (t * t)) := by rw [Int.mul_assoc 2 t t]
          _ = 4 * (t * t) := by omega
      omega
    have h2v : (2 * v) * (2 * v) = 4 * (v * v) := by
      calc (2 * v) * (2 * v) = 2 * (v * (2 * v)) := Int.mul_assoc 2 v (2 * v)
        _ = 2 * (v * 2 * v) := by rw [← Int.mul_assoc v 2 v]
        _ = 2 * (2 * v * v) := by rw [Int.mul_comm v 2]
        _ = 2 * (2 * (v * v)) := by rw [Int.mul_assoc 2 v v]
        _ = 4 * (v * v) := by omega
    have hcol : 4 * colF d S = 4 * (S * S) + 4 * S + 4 * d := by
      unfold colF; simp only [Int.mul_add]; omega
    omega
  have hgn : (S - (S - x)) * (S + 1 + (S - x) + (x + q - (2 * S + 1))) = x * q := by
    have hs1 : S - (S - x) = x := by omega
    have hs2 : S + 1 + (S - x) + (x + q - (2 * S + 1)) = q := by omega
    rw [hs1, hs2]
  exact ⟨by omega, by omega, hgn, hsq_4n, hmaster⟩

/-- Column Self-Multiplication Law:
    for ANY factorization `f_d(S) = x * q` with `m = x + q - (2S + 1)`,
    `a1 = S - x`, and `a2 = q - 1 - S = a1 + m`, BOTH factors satisfy the exact same
    column law `f_d(a1) = m * x` and `f_d(a2) = m * q`, giving
    `f_d(a1) * f_d(a1 + m) = m^2 * f_d(S)`. -/
theorem column_self_multiplication (d S x q : Int) (hprod : colF d S = x * q) :
    let m := x + q - (2 * S + 1)
    let a1 := S - x
    let a2 := q - 1 - S
    a2 - a1 = m ∧
      colF d a1 = m * x ∧
      colF d a2 = m * q ∧
      colF d a1 * colF d a2 = (m * m) * colF d S := by
  dsimp only
  have ha1 : colF d (S - x) = (x + q - (2 * S + 1)) * x := by
    have hdiff := colF_diff d S (S - x)
    have hlin : (S - x - S) * (S - x + S + 1) = (-x) * (2 * S - x + 1) := by
      have hl1 : S - x - S = -x := by omega
      have hl2 : S - x + S + 1 = 2 * S - x + 1 := by omega
      rw [hl1, hl2]
    have hfac : x * q + (-x) * (2 * S - x + 1) = (x + q - (2 * S + 1)) * x := by
      simp only [Int.neg_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_one]
      have hqx : x * q = q * x := Int.mul_comm x q
      have h2Sx : x * (2 * S) = 2 * S * x := Int.mul_comm x (2 * S)
      omega
    omega
  have ha2 : colF d (q - 1 - S) = (x + q - (2 * S + 1)) * q := by
    have hdiff := colF_diff d S (q - 1 - S)
    have hlin : (q - 1 - S - S) * (q - 1 - S + S + 1) = (q - (2 * S + 1)) * q := by
      have hl1 : q - 1 - S - S = q - (2 * S + 1) := by omega
      have hl2 : q - 1 - S + S + 1 = q := by omega
      rw [hl1, hl2]
    have hfac : x * q + (q - (2 * S + 1)) * q = (x + q - (2 * S + 1)) * q := by
      rw [← Int.add_mul]
      have hl : x + (q - (2 * S + 1)) = x + q - (2 * S + 1) := by omega
      rw [hl]
    omega
  have hmul : colF d (S - x) * colF d (q - 1 - S) =
      ((x + q - (2 * S + 1)) * (x + q - (2 * S + 1))) * colF d S := by
    rw [ha1, ha2, hprod]
    ac_rfl
  exact ⟨by omega, ha1, ha2, hmul⟩

/-- Band-1 Mirror Parent Bounds:
    if `x ≤ S < q ≤ 2 * S` and `2 * S + 2 ≤ x + q`, BOTH parent rings
    `a1 = S - x` and `a2 = q - 1 - S` lie strictly above ring `S` (`0 ≤ a1 < a2 < S`). -/
theorem band1_both_parents_above (S x q : Int)
    (hx : x ≤ S) (_hq_lo : S < q) (hq_hi : q ≤ 2 * S) (hm : 2 * S + 2 ≤ x + q) :
    let a1 := S - x
    let a2 := q - 1 - S
    0 ≤ a1 ∧ a1 < a2 ∧ a2 < S := by
  dsimp only
  omega

/-- Half-Period Symmetry on Column `d`:
    for ANY `d, a, p`, `f_d(p - 1 - a) - f_d(a) = p * (p - 2a - 1)` and
    `f_d(p + a) - f_d(a) = p * (p + 2a + 1)`. -/
theorem half_period_mirror (d a p : Int) :
    colF d (p - 1 - a) - colF d a = p * (p - 2 * a - 1) := by
  rw [colF_diff d a (p - 1 - a)]
  have h1 : p - 1 - a - a = p - 2 * a - 1 := by omega
  have h2 : p - 1 - a + a + 1 = p := by omega
  rw [h1, h2, Int.mul_comm]

theorem right_echo_diff (d a p : Int) :
    colF d (p + a) - colF d a = p * (p + 2 * a + 1) := by
  rw [colF_diff d a (p + a)]
  have h1 : p + a - a = p := by omega
  have h2 : p + a + a + 1 = p + 2 * a + 1 := by omega
  rw [h1, h2]

/-- Twin-Echo Symmetry Around Ring `p`:
    whenever ring `a` satisfies `f_d(a) = k * p`, the left mirror echo at `p - 1 - a`
    and right echo at `p + a` hit exact cofactors `c_left = p + k - (2a + 1)` and
    `c_right = p + k + (2a + 1)`, with sum `2 * (p + k)` and gap `2 * (2a + 1)`. -/
theorem twin_echo_symmetry (d a p k : Int) (hfa : colF d a = k * p) :
    let c_left := p + k - (2 * a + 1)
    let c_right := p + k + (2 * a + 1)
    colF d (p - 1 - a) = p * c_left ∧
      colF d (p + a) = p * c_right ∧
      c_left + c_right = 2 * (p + k) ∧
      c_right - c_left = 2 * (2 * a + 1) := by
  dsimp only
  have hm := half_period_mirror d a p
  have hr := right_echo_diff d a p
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one] at hm hr
  have hleft : colF d (p - 1 - a) = p * (p + k - (2 * a + 1)) := by
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
    have hpk : p * k = k * p := Int.mul_comm p k
    omega
  have hright : colF d (p + a) = p * (p + k + (2 * a + 1)) := by
    simp only [Int.mul_add, Int.mul_one]
    have hpk : p * k = k * p := Int.mul_comm p k
    omega
  exact ⟨hleft, hright, by omega, by omega⟩

/-- Every prime root `r ∈ [0, p)` on column `d` pairs with its mirror root
    `r' = p - 1 - r ∈ [0, p)`, and at least one obeys `2 * r ≤ p - 1`. -/
theorem smaller_root_le_half (d r p k : Int) (hr0 : 0 ≤ r) (hrp : r < p)
    (hdiv : colF d r = k * p) :
    let r' := p - 1 - r
    0 ≤ r' ∧ r' < p ∧
      colF d r' = (k + p - 2 * r - 1) * p ∧
      (2 * r ≤ p - 1 ∨ 2 * r' ≤ p - 1) := by
  dsimp only
  have hm := half_period_mirror d r p
  simp only [Int.mul_sub, Int.mul_one] at hm
  have hr' : colF d (p - 1 - r) = (k + p - 2 * r - 1) * p := by
    simp only [Int.sub_mul, Int.add_mul, Int.one_mul]
    have hp2r : p * (2 * r) = (2 * r) * p := Int.mul_comm p (2 * r)
    omega
  exact ⟨by omega, by omega, hr', by omega⟩

/-- If no root of `p` occurred before ring `a` (`a ≤ r1` and `a ≤ r2` for `r1 + r2 = p - 1`),
    then necessarily `2 * a + 1 ≤ p`. -/
theorem min_root_implies_ge_two_a_plus_one (a p r1 r2 : Int)
    (hsum : r1 + r2 = p - 1) (hr1 : a ≤ r1) (hr2 : a ≤ r2) :
    2 * a + 1 ≤ p := by
  omega

/-- Autonomous Column Prime-Birth Theorem (pure 3-line integer proof):
    for ANY column `d ≤ 3*a^2 + 3*a` and `a ≥ 1`, two undiscovered primes `p, q ≥ 2a + 1`
    CANNOT both divide the same remaining cofactor `rem ≤ f_d(a)` — their product
    `(2a + 1)^2 = 4a^2 + 4a + 1` strictly exceeds `f_d(a) = a^2 + a + d`! -/
theorem autonomous_column_no_composite_cofactor (d a rem p q : Int)
    (ha : 1 ≤ a) (hd : d ≤ 3 * a * a + 3 * a)
    (hrem : rem ≤ colF d a) (hprod : rem = p * q)
    (hp : 2 * a + 1 ≤ p) (hq : 2 * a + 1 ≤ q) : False := by
  have hsq_le : (2 * a + 1) * (2 * a + 1) ≤ p * q :=
    Int.mul_le_mul hp hq (by omega) (by omega)
  have hexp : (2 * a + 1) * (2 * a + 1) = 4 * (a * a) + 4 * a + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have hc : 2 * a * (2 * a) = 4 * (a * a) := two_mul_sq a
    omega
  have hcol : colF d a = a * a + a + d := by
    unfold colF; simp only [Int.mul_add, Int.mul_one]
  have h3a : 3 * a * a = 3 * (a * a) := Int.mul_assoc 3 a a
  omega

/-- Universal Lower-Wing & Small-`d` Corollary:
    for EVERY `d ≤ 6` (including EVERY Lower-Chamber column `d < 0`, plus `d = 1, 3, 5`),
    at EVERY ring `a ≥ 1`, dividing out primes born at rings `< a` can NEVER leave
    a composite cofactor of undiscovered primes `p, q ≥ 2a + 1`. -/
theorem autonomous_column_lower_d_le_6 (d a rem p q : Int)
    (ha : 1 ≤ a) (hd : d ≤ 6)
    (hrem : rem ≤ colF d a) (hprod : rem = p * q)
    (hp : 2 * a + 1 ≤ p) (hq : 2 * a + 1 ≤ q) : False := by
  have haa : 1 ≤ a * a := Int.mul_le_mul ha ha (by decide) (by omega)
  have h3a : 3 * a * a = 3 * (a * a) := Int.mul_assoc 3 a a
  exact autonomous_column_no_composite_cofactor d a rem p q ha (by omega) hrem hprod hp hq

/-- Helper: if `0 < m` and `p ∣ m` with `0 ≤ p`, then `p ≤ m`. -/
private theorem pos_dvd_le {p m : Int} (hp : 0 ≤ p) (hm : 0 < m) (hdvd : p ∣ m) : p ≤ m := by
  rcases hdvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    have hdisj : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hdisj with hk0 | hk1
    · have hmul := Int.mul_le_mul_of_nonneg_left hk0 hp
      omega
    · exact hk1
  have hmul := Int.mul_le_mul_of_nonneg_left hk_pos hp
  omega

/-- Vertical Distinctness Above `2S`:
    no prime `p > 2S` (satisfying Euclid's lemma `p ∣ u * v → p ∣ u ∨ p ∣ v`)
    can appear in TWO distinct rings `0 ≤ a1 < a2 ≤ S` along column `d`. -/
theorem distinct_primes_gt_2S_on_column (d S a1 a2 p : Int)
    (ha1 : 0 ≤ a1) (h12 : a1 < a2) (ha2 : a2 ≤ S) (hp_gt : 2 * S < p)
    (hp_prime : ∀ u v : Int, p ∣ u * v → p ∣ u ∨ p ∣ v)
    (hd1 : p ∣ colF d a1) (hd2 : p ∣ colF d a2) : False := by
  have hdiff_div : p ∣ colF d a2 - colF d a1 := Int.dvd_sub hd2 hd1
  rw [colF_diff] at hdiff_div
  rcases hp_prime (a2 - a1) (a2 + a1 + 1) hdiff_div with hdiv1 | hdiv2
  · have hle := pos_dvd_le (by omega) (by omega : 0 < a2 - a1) hdiv1
    omega
  · have hle := pos_dvd_le (by omega) (by omega : 0 < a2 + a1 + 1) hdiv2
    omega

end GPS.GnomonChains

/- === Module: GPS_CrossChamber_Pigeonhole_Formal.lean === -/
/-!
# GPS: Cross-Chamber Pigeonhole Exclusion & Even-Shell Parity Lock
# (Formal Verification across the Doubled Legendre Interval [S^2 - S, S^2 + S])

Author: Udaybhansinh Rathod (2026)
ORCID: 0009-0005-5042-4586
Framework: Geometric Prime Square (GPS) Programme
Verification Target: Lean 4.36.0 Core Kernel (0 external imports, 0 custom axioms, 0 sorry)

This standalone module formally certifies:
  1. `cross_chamber_odd_pigeonhole`:
     Across the entire doubled interval [S^2 - S, S^2 + S] (span 2*S), no odd integer
     q2 > S can divide two distinct odd integers x1 < x2.
  2. `cross_chamber_balanced_semiprime_injective`:
     Every balanced semiprime x = q1 * q2 (q2 > S odd) in [S^2 - S, S^2 + S] maps
     injectively to its large prime cofactor q2.
  3. `even_shell_parity_lock` & `shifted_fermat_identity`:
     In (S - a)(S + a + t) + (a^2 - t*(S - a)) = S^2, whenever S - a and S + a + t
     are both odd, t must be even (t = 2*r).
  4. `base10_constant_position_ladder`:
     Stepping cofactor q by +10 advances product p*q by +10*p, preserving the Base-10
     unit-digit position while shifting the decade index by +p.
-/

namespace GPSCrossChamber

/-- Doubled Legendre interval [S^2 - S, S^2 + S] for S ≥ 1. -/
def InDoubledChamber (S x : Nat) : Prop :=
  S * S - S ≤ x ∧ x ≤ S * S + S

/-- Theorem 1 (Cross-Chamber Odd Gap Bound):
    Any two distinct odd integers x1 < x2 in [S^2 - S, S^2 + S] differ by at most 2*S. -/
theorem doubled_chamber_span_bound (S x1 x2 : Nat)
    (h1 : InDoubledChamber S x1) (h2 : InDoubledChamber S x2) (hlt : x1 < x2) :
    x2 - x1 ≤ 2 * S := by
  rcases h1 with ⟨h1lo, _⟩
  rcases h2 with ⟨_, h2hi⟩
  have hS : S ≤ S * S := Nat.le_mul_self S
  omega

/-- Theorem 2 (Odd Multiple Separation):
    If an odd integer q divides two distinct odd integers x1 < x2, then x2 - x1 ≥ 2*q. -/
theorem odd_common_divisor_gap (q x1 x2 : Nat)
    (hq_odd : q % 2 = 1) (hx1_odd : x1 % 2 = 1) (hx2_odd : x2 % 2 = 1)
    (hlt : x1 < x2) (hd1 : q ∣ x1) (hd2 : q ∣ x2) :
    x2 - x1 ≥ 2 * q := by
  have hd_diff : q ∣ (x2 - x1) := Nat.dvd_sub hd2 hd1
  rcases hd_diff with ⟨k, hk⟩
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk; omega
    | succ _ => omega
  have hdiff_even : (x2 - x1) % 2 = 0 := by omega
  have hk_even : k % 2 = 0 := by
    by_cases h0 : k % 2 = 0
    · exact h0
    · have hk1 : k % 2 = 1 := by omega
      have hmul : (q * k) % 2 = 1 := by
        rw [Nat.mul_mod, hq_odd, hk1]
      omega
  have hk2 : k ≥ 2 := by omega
  calc x2 - x1 = q * k := hk
    _ ≥ q * 2 := Nat.mul_le_mul_left q hk2
    _ = 2 * q := Nat.mul_comm q 2

/-- Theorem 3 (Cross-Chamber Pigeonhole Exclusion Theorem):
    Across [S^2 - S, S^2 + S], NO odd integer q2 > S can divide two distinct odd integers.
    Consequently, every prime q2 > S eliminates at most ONE odd slot across both chambers. -/
theorem cross_chamber_odd_pigeonhole (S q2 x1 x2 : Nat)
    (hq_gt : q2 > S) (hq_odd : q2 % 2 = 1)
    (h1 : InDoubledChamber S x1) (h2 : InDoubledChamber S x2)
    (hx1_odd : x1 % 2 = 1) (hx2_odd : x2 % 2 = 1)
    (hlt : x1 < x2) (hd1 : q2 ∣ x1) (hd2 : q2 ∣ x2) : False := by
  have hspan : x2 - x1 ≤ 2 * S := doubled_chamber_span_bound S x1 x2 h1 h2 hlt
  have hgap : x2 - x1 ≥ 2 * q2 :=
    odd_common_divisor_gap q2 x1 x2 hq_odd hx1_odd hx2_odd hlt hd1 hd2
  omega

/-- Theorem 4 (Injectivity of Large Cofactor q2 > S Across Both Chambers):
    If two odd slots x1, x2 in [S^2 - S, S^2 + S] share the same odd cofactor q2 > S,
    then x1 = x2 identically. -/
theorem cross_chamber_cofactor_injective (S q2 x1 x2 : Nat)
    (hq_gt : q2 > S) (hq_odd : q2 % 2 = 1)
    (h1 : InDoubledChamber S x1) (h2 : InDoubledChamber S x2)
    (hx1_odd : x1 % 2 = 1) (hx2_odd : x2 % 2 = 1)
    (hd1 : q2 ∣ x1) (hd2 : q2 ∣ x2) : x1 = x2 := by
  rcases Nat.lt_trichotomy x1 x2 with hlt | heq | hgt
  · exact False.elim (cross_chamber_odd_pigeonhole S q2 x1 x2 hq_gt hq_odd h1 h2 hx1_odd hx2_odd hlt hd1 hd2)
  · exact heq
  · exact False.elim (cross_chamber_odd_pigeonhole S q2 x2 x1 hq_gt hq_odd h2 h1 hx2_odd hx1_odd hgt hd2 hd1)

/-- Theorem 5 (Shifted Fermat (a, t) Identity):
    (S - a)*(S + a + t) + (a^2 - t*(S - a)) = S^2 whenever a ≤ S and t*(S - a) ≤ a^2. -/
theorem shifted_fermat_identity (S a t : Nat) (ha : a ≤ S) (ht : t * (S - a) ≤ a * a) :
    (S - a) * (S + a + t) + (a * a - t * (S - a)) = S * S := by
  have h1 : (S - a) * (S + a + t) = (S - a) * (S + a) + (S - a) * t := by
    rw [Nat.mul_add]
  have h2 : (S - a) * (S + a) + a * a = S * S := by
    have hdiff : S = (S - a) + a := by omega
    calc (S - a) * (S + a) + a * a
        = (S - a) * S + (S - a) * a + a * a := by rw [Nat.mul_add, Nat.add_assoc]
      _ = (S - a) * S + ((S - a) + a) * a := by rw [Nat.add_mul]; omega
      _ = (S - a) * S + S * a := by rw [← hdiff]
      _ = ((S - a) + a) * S := by rw [Nat.add_mul, Nat.mul_comm S a]
      _ = S * S := by rw [← hdiff]
  rw [h1]
  have hcomm : (S - a) * t = t * (S - a) := Nat.mul_comm (S - a) t
  omega

/-- Theorem 6 (Even-Shell Parity Lock, t = 2*r):
    Whenever S - a and S + a + t are both odd, t must be strictly even (t % 2 = 0). -/
theorem even_shell_parity_lock (S a t : Nat) (ha : a ≤ S)
    (h1 : (S - a) % 2 = 1) (h2 : (S + a + t) % 2 = 1) : t % 2 = 0 := by
  omega

/-- Theorem 7 (Base-10 Constant-Position Ladder):
    Stepping cofactor q by +10 advances p*q by +10*p, leaving the unit digit invariant
    while shifting the decade index by +p. -/
theorem base10_constant_position_ladder (p q : Nat) :
    (p * (q + 10)) % 10 = (p * q) % 10 ∧ (p * (q + 10)) / 10 = (p * q) / 10 + p := by
  have h : p * (q + 10) = p * q + p * 10 := Nat.mul_add p q 10
  rw [h]
  constructor
  · omega
  · have hp : p * 10 = 10 * p := Nat.mul_comm p 10
    rw [hp]
    omega

/-- Concrete kernel check: For S = 5, [20, 30] has span 10; odd prime 7 > 5 hits at most once (21). -/
theorem cross_chamber_S5_witness : (21 % 2 = 1) ∧ (7 ∣ 21) ∧ (21 ≤ 30) ∧ (28 % 2 = 0) := by decide

end GPSCrossChamber

/- === Module: GPS_Paper4_Release/lean/GPS_ThreePillar_Threshold_Formal.lean === -/
/-!
# GPS: Three-Pillar Threshold, 2D Hyperbolic Rigidity & 1D Quotient Law
# (Constructive Core for Theorems 1–3 of the GPS Programme)

Author: Udaybhansinh Rathod (2026)
ORCID: 0009-0005-5042-4586
Framework: Geometric Prime Square (GPS) Programme
Verification Target: Lean 4.36.0 Core Kernel (0 external imports, 0 custom axioms, 0 sorry)

This standalone module formally certifies:
  1. `no_square_in_lower_chamber`:
     For S ≥ 2, (S - 1)^2 < S^2 - S, so [S^2 - S, S^2) contains no squares.
  2. `hyperbolic_fiber_disjointness`:
     For 2 ≤ A ≤ S - 2, S^2 * A < (S^2 - S) * (A + 1) (i.e., S^2/(A+1) < (S^2 - S)/A).
  3. `curvature_chord_rigidity`:
     For S ≥ 1 and (A + 1)^2 < S, S * (A + 1)^2 < S^2 (i.e., S/(A+1) < S^2/(A+1)^3).
  4. `gps_high_shell_step_exceeds_chamber`:
     In k = a^2 + 2*r*a - 2*r*S, if 2*(a + r) ≥ S, stepping a ↦ a + 1 increases k by > S.
  5. `quotient_law_1d`:
     On [S^2 - S, S^2 - 1] (S ≥ 1), m * ((S^2 - 1) / m) ≥ S^2 - S ↔ (S^2 - 1) % m < S.
  6. `twin_prime_lock_separation`:
     For odd q with 2*q > S, any two odd multiples x1 < x2 of q in [S^2 - S, S^2 + S]
     satisfy x2 - x1 = 2*q and (x2 / q) - (x1 / q) = 2.
  7. `threshold_implies_prime_existence`:
     Quantitative threshold reduction from rough-survivor lower bound + band caps
     to prime existence (1 ≤ prime_count).
-/

namespace GPSThreePillar

/-- 1. Lower chamber [S^2 - S, S^2) contains no perfect squares for S ≥ 2. -/
theorem no_square_in_lower_chamber (S : Nat) (hS : S ≥ 2) :
    (S - 1) * (S - 1) < S * S - S := by
  have hSm : S = (S - 1) + 1 := by omega
  have h1 : S * S = (S - 1) * (S - 1) + 2 * (S - 1) + 1 := by
    conv => lhs; rw [hSm]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- 2. Theorem 2 (Hyperbolic Fiber Disjointness):
    For 2 ≤ A ≤ S - 2, S^2 / (A + 1) < (S^2 - S) / A in exact cross-multiplied form. -/
theorem hyperbolic_fiber_disjointness (S A : Nat) (_hA2 : A ≥ 2) (hAS : A + 2 ≤ S) :
    S * S * A < (S * S - S) * (A + 1) := by
  have hS_pos : S > 0 := by omega
  have hSm : S = (S - 1) + 1 := by omega
  have hSA : S * A < (S - 1) * (A + 1) := by
    have hL : S * A = (S - 1) * A + A := by
      conv => lhs; rw [hSm]
      rw [Nat.add_mul, Nat.one_mul]
    have hR : (S - 1) * (A + 1) = (S - 1) * A + (S - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hmul : S * (S * A) < S * ((S - 1) * (A + 1)) :=
    Nat.mul_lt_mul_of_pos_left hSA hS_pos
  have hL2 : S * (S * A) = S * S * A := by rw [Nat.mul_assoc]
  have hR2 : S * ((S - 1) * (A + 1)) = (S * S - S) * (A + 1) := by
    rw [← Nat.mul_assoc, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [← hL2, ← hR2]
  exact hmul

/-- 3. Theorem 2 (Curvature Rigidity):
    For S ≥ 1 and (A + 1)^2 < S, the strip thickness S/(A+1) is strictly less than
    the curvature deviation S^2/(A+1)^3, in cross-multiplied form S*(A+1)^2 < S^2. -/
theorem curvature_chord_rigidity (S A : Nat) (hS : S ≥ 1)
    (hcurv : (A + 1) * (A + 1) < S) :
    S * ((A + 1) * (A + 1)) < S * S := by
  exact Nat.mul_lt_mul_of_pos_left hcurv hS

/-- 4. GPS High-Shell Uniqueness:
    When 2 * (a + r) ≥ S, the step (a + 1)^2 + 2*r*(a + 1) - (a^2 + 2*r*a) = 2*(a + r) + 1 > S,
    so a high shell hits [S^2 - S, S^2 - 1] at most once. -/
theorem gps_high_shell_step_exceeds_chamber (S a r : Nat) (hstep : 2 * (a + r) ≥ S) :
    ((a + 1) * (a + 1) + 2 * r * (a + 1)) - (a * a + 2 * r * a) > S := by
  have h1 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have h2 : 2 * r * (a + 1) = 2 * r * a + 2 * r := by
    rw [Nat.mul_add, Nat.mul_one]
  omega

/-- 5. Proposition 1 (Exact 1D Quotient Law):
    On [S^2 - S, S^2 - 1] (S ≥ 1), the largest multiple m * ((S^2 - 1) / m)
    lies in [S^2 - S, S^2 - 1] iff (S^2 - 1) % m < S. -/
theorem quotient_law_1d (S m : Nat) (hS : S ≥ 1) :
    m * ((S * S - 1) / m) ≥ S * S - S ↔ (S * S - 1) % m < S := by
  have hdiv : m * ((S * S - 1) / m) + (S * S - 1) % m = S * S - 1 :=
    Nat.div_add_mod (S * S - 1) m
  have hS2 : S * S ≥ S := Nat.le_mul_self S
  constructor <;> intro h <;> omega

/-- 6. Twin-Prime Lock Separation:
    For odd q with 2*q > S, any two distinct odd multiples x1 < x2 of q in [S^2 - S, S^2 + S]
    must satisfy x2 - x1 = 2*q and (x2 / q) - (x1 / q) = 2. -/
theorem twin_prime_lock_separation (S q x1 x2 : Nat)
    (hq_odd : q % 2 = 1) (hq_half : 2 * q > S)
    (hx1_odd : x1 % 2 = 1) (hx2_odd : x2 % 2 = 1)
    (h1lo : S * S - S ≤ x1) (h2hi : x2 ≤ S * S + S) (hlt : x1 < x2)
    (hd1 : q ∣ x1) (hd2 : q ∣ x2) :
    x2 - x1 = 2 * q ∧ x2 / q - x1 / q = 2 := by
  have hS : S ≤ S * S := Nat.le_mul_self S
  have hspan : x2 - x1 ≤ 2 * S := by omega
  have hd_diff : q ∣ (x2 - x1) := Nat.dvd_sub hd2 hd1
  rcases hd_diff with ⟨k, hk⟩
  have hk_pos : k ≥ 1 := by
    cases k with
    | zero => simp at hk; omega
    | succ _ => omega
  have hdiff_even : (x2 - x1) % 2 = 0 := by omega
  have hk_even : k % 2 = 0 := by
    by_cases h0 : k % 2 = 0
    · exact h0
    · have hk1 : k % 2 = 1 := by omega
      have hmul : (q * k) % 2 = 1 := by
        rw [Nat.mul_mod, hq_odd, hk1]
      omega
  have hk_ge2 : k ≥ 2 := by omega
  have hk_lt4 : k < 4 := by
    by_cases hk4 : k < 4
    · exact hk4
    · have h4 : 4 ≤ k := by omega
      have hmul4 : q * 4 ≤ q * k := Nat.mul_le_mul_left q h4
      omega
  have hk_eq2 : k = 2 := by omega
  have hgap : x2 - x1 = 2 * q := by rw [hk, hk_eq2]; omega
  rcases hd1 with ⟨m1, hm1⟩
  rcases hd2 with ⟨m2, hm2⟩
  have hq_pos : q > 0 := by omega
  have hx1_div : x1 / q = m1 := by rw [hm1, Nat.mul_div_cancel_left m1 hq_pos]
  have hx2_div : x2 / q = m2 := by rw [hm2, Nat.mul_div_cancel_left m2 hq_pos]
  have hq_mul : q * m2 = q * (m1 + 2) := by
    rw [Nat.mul_add, ← hm1, ← hm2]
    omega
  have hm_eq : m2 = m1 + 2 := Nat.eq_of_mul_eq_mul_left hq_pos hq_mul
  exact ⟨hgap, by rw [hx1_div, hx2_div, hm_eq]; omega⟩

/-- 7. Theorem 3 (Quantitative Threshold Reduction):
    If rough survivors exceed the balanced-band cap plus intermediate and multi-factor
    composites, at least one prime exists in the chamber. -/
theorem threshold_implies_prime_existence
    (rough_count bal_count bal_cap inter_count multi_count prime_count : Nat)
    (h_partition : rough_count = prime_count + bal_count + inter_count + multi_count)
    (h_pigeonhole : bal_count ≤ bal_cap)
    (h_threshold : bal_cap + inter_count + multi_count < rough_count) :
    1 ≤ prime_count := by
  omega

end GPSThreePillar

/- === Module: GPS_Phase1_Hyperbola_Counting.lean === -/
namespace GPSPhase1
/-!
# Phase 1 Formal Verification: Exact 2D Hyperbola & Fermat Lattice Counting
# (Zero Logarithms, Zero External Dependencies, Universal Proofs for ALL x ∈ ℕ)
#
# Certifies:
# 1. Universal Dirichlet Hyperbola Counting Theorem:
#      ∀ x s : ℕ, s² ≤ x < (s + 1)² → D_exact x + s² = 2 * D_strip x s
# 2. Universal Odd Fermat (S, T) Lattice Counting Theorem:
#      ∀ x s : ℕ, s² ≤ x < (s + 1)² →
#        D_odd_exact x + ((s + 1) / 2)² = 2 * D_odd_strip x s
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



/-! ## SECTION 1: FINITE 1D & 2D LATTICE SUM COMBINATORICS -/

-- Sum of f(1) + f(2) + ... + f(n)
def sum1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0     => 0
  | n + 1 => sum1 f n + f (n + 1)

-- 2D lattice point count over {1..m} × {1..n} satisfying predicate P
def countGrid (P : ℕ → ℕ → Bool) (m n : ℕ) : ℕ :=
  sum1 (fun a => sum1 (fun b => if P a b then 1 else 0) n) m

-- Lemma 1.1: Linearity of sum1
theorem sum1_add (f g : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => f k + g k) n = sum1 f n + sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sum1
    rw [ih]
    omega

-- Lemma 1.2: Congruence of sum1 on [1..n]
theorem sum1_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sum1 f n = sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sum1
    have hk : f (k + 1) = g (k + 1) := h (k + 1) (by omega) (by omega)
    have hprev : ∀ j, 1 ≤ j → j ≤ k → f j = g j := fun j h1 h2 => h j h1 (by omega)
    rw [ih hprev, hk]

-- Lemma 1.3: Constant sum ∑_{k=1}^n c = n * c
theorem sum1_const (c n : ℕ) :
    sum1 (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    unfold sum1
    rw [ih, Nat.succ_mul]

-- Lemma 1.4: Truncating a filtered sum ∑_{k=1}^n (if k ≤ s then f k else 0) = ∑_{k=1}^s f k
theorem sum1_filter_le (f : ℕ → ℕ) (s n : ℕ) (hsn : s ≤ n) :
    sum1 (fun k => if k ≤ s then f k else 0) n = sum1 f s := by
  induction n with
  | zero =>
    have hs : s = 0 := by omega
    subst hs; rfl
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk
      have hc : sum1 (fun j => if j ≤ k + 1 then f j else 0) k = sum1 f k := by
        apply sum1_congr
        intro j _ hj
        have hle : j ≤ k + 1 := by omega
        simp [hle]
      simp only [sum1, hc, Nat.le_refl, ↓reduceIte]
    · have hle : s ≤ k := by omega
      have hnot : ¬(k + 1 ≤ s) := by omega
      change sum1 (fun j => if j ≤ s then f j else 0) k + (if k + 1 ≤ s then f (k + 1) else 0) = sum1 f s
      rw [ih hle]
      simp [hnot]

-- Lemma 1.5: Double sum swap (Fubini for finite sums)
theorem sum1_swap (F : ℕ → ℕ → ℕ) (m n : ℕ) :
    sum1 (fun a => sum1 (fun b => F a b) n) m =
    sum1 (fun b => sum1 (fun a => F a b) m) n := by
  induction m with
  | zero =>
    change 0 = sum1 (fun b => 0) n
    rw [sum1_const]
    simp
  | succ i ihi =>
    change sum1 (fun a => sum1 (fun b => F a b) n) i + sum1 (fun b => F (i + 1) b) n =
           sum1 (fun b => sum1 (fun a => F a b) (i + 1)) n
    rw [ihi, ← sum1_add]
    apply sum1_congr
    intro b _ _
    rfl

-- Lemma 1.6: Transpose symmetry of countGrid
theorem countGrid_transpose (P : ℕ → ℕ → Bool) (m n : ℕ) :
    countGrid P m n = countGrid (fun b a => P a b) n m := by
  unfold countGrid
  exact sum1_swap (fun a b => if P a b then 1 else 0) m n

-- Lemma 1.7: Counting b ∈ [1..n] with b ≤ q equals q (when q ≤ n)
theorem sum1_le_indicator (q n : ℕ) (hqn : q ≤ n) :
    sum1 (fun b => if b ≤ q then 1 else 0) n = q := by
  rw [sum1_filter_le (fun _ => 1) q n hqn, sum1_const, Nat.mul_one]

-- Lemma 1.8: Counting odd b ∈ [1..q] equals (q + 1) / 2
theorem sum1_odd_count (q : ℕ) :
    sum1 (fun b => if b % 2 = 1 then 1 else 0) q = (q + 1) / 2 := by
  induction q with
  | zero => rfl
  | succ k ih =>
    unfold sum1
    rw [ih]
    by_cases hodd : (k + 1) % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

-- Lemma 1.9: Counting odd b ∈ [1..n] with b ≤ q equals (q + 1) / 2
theorem sum1_odd_le_indicator (q n : ℕ) (hqn : q ≤ n) :
    sum1 (fun b => if b % 2 = 1 ∧ b ≤ q then 1 else 0) n = (q + 1) / 2 := by
  have hc : sum1 (fun b => if b % 2 = 1 ∧ b ≤ q then 1 else 0) n =
            sum1 (fun b => if b ≤ q then (if b % 2 = 1 then 1 else 0) else 0) n := by
    apply sum1_congr; intro b _ _
    by_cases h1 : b % 2 = 1 <;> by_cases h2 : b ≤ q <;> simp [h1, h2]
  rw [hc, sum1_filter_le _ q n hqn, sum1_odd_count]

-- Helper: For a ≥ 1, a * b ≤ x ↔ b ≤ x / a
theorem mul_le_iff_le_div (a b x : ℕ) (ha : 1 ≤ a) :
    a * b ≤ x ↔ b ≤ x / a := by
  constructor
  · intro h
    have h1 : b * a ≤ x := by rw [Nat.mul_comm]; exact h
    exact (Nat.le_div_iff_mul_le ha).mpr h1
  · intro h
    have h1 : b * a ≤ x := (Nat.le_div_iff_mul_le ha).mp h
    rw [Nat.mul_comm]; exact h1

-- Helper: s² ≤ x implies s ≤ x
theorem le_of_sq_le (s x : ℕ) (hs : s^2 ≤ x) : s ≤ x := by
  rw [Nat.pow_two s] at hs
  cases s with
  | zero => omega
  | succ k =>
    have h1 : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
    omega

/-! ## SECTION 2: GENERAL SYMMETRIC HYPERBOLA INCLUSION-EXCLUSION ENGINE -/

-- Theorem 2.1: General Symmetric Hyperbola Split
-- For ANY filter predicate R on coordinates (e.g. R = true for all integers,
-- or R a = (a % 2 = 1) for the Odd Fermat (S, T) lattice), counting pairs (a, b)
-- with R a ∧ R b ∧ a * b ≤ x splits symmetrically around s = ⌊√x⌋:
--   countGrid (R & hyperbola) x x + (count_R s)² = 2 * countGrid (R & hyperbola) s x
theorem symmetric_hyperbola_split (R : ℕ → Bool) (x s : ℕ)
    (hs_le : s^2 ≤ x) (hs_lt : x < (s + 1)^2) :
    let P := fun a b => R a && R b && decide (a * b ≤ x)
    let cR := sum1 (fun a => if R a then 1 else 0) s
    countGrid P x x + cR * cR = 2 * countGrid P s x := by
  intro P cR
  have hsx : s ≤ x := le_of_sq_le s x hs_le
  -- Step 1: Pointwise inclusion-exclusion over [1..x] × [1..x]
  have h_pt :
      sum1 (fun a => sum1 (fun b =>
        (if P a b then 1 else 0) +
        (if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0)) x) x =
      sum1 (fun a => sum1 (fun b =>
        (if (decide (a ≤ s) && P a b) then 1 else 0) +
        (if (decide (b ≤ s) && P a b) then 1 else 0)) x) x := by
    apply sum1_congr; intro a _ _
    apply sum1_congr; intro b _ _
    dsimp [P]
    by_cases hRa : R a = true
    · by_cases hRb : R b = true
      · by_cases hab : a * b ≤ x
        · by_cases ha : a ≤ s <;> by_cases hb : b ≤ s
          · simp [hRa, hRb, hab, ha, hb]
          · simp [hRa, hRb, hab, ha, hb]
          · simp [hRa, hRb, hab, ha, hb]
          · exfalso
            have ha' : s + 1 ≤ a := by omega
            have hb' : s + 1 ≤ b := by omega
            have hmul : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul ha' hb'
            rw [Nat.pow_two (s + 1)] at hs_lt
            omega
        · by_cases ha : a ≤ s <;> by_cases hb : b ≤ s
          · exfalso
            have hmul : a * b ≤ s * s := Nat.mul_le_mul ha hb
            rw [Nat.pow_two s] at hs_le
            omega
          · simp [hRa, hRb, hab, ha, hb]
          · simp [hRa, hRb, hab, ha, hb]
          · simp [hRa, hRb, hab, ha, hb]
      · have hRbf : R b = false := by cases h : R b <;> simp_all
        simp [hRa, hRbf]
    · have hRaf : R a = false := by cases h : R a <;> simp_all
      simp [hRaf]
  -- Step 2: Separate LHS into countGrid P x x + corner square
  have h_lhs :
      sum1 (fun a => sum1 (fun b =>
        (if P a b then 1 else 0) +
        (if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0)) x) x =
      countGrid P x x + cR * cR := by
    have hsplit :
        sum1 (fun a => sum1 (fun b =>
          (if P a b then 1 else 0) +
          (if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0)) x) x =
        countGrid P x x +
        sum1 (fun a => sum1 (fun b =>
          if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0) x) x := by
      unfold countGrid
      rw [← sum1_add]
      apply sum1_congr; intro a _ _
      exact sum1_add _ _ x
    rw [hsplit]
    have hsq :
        sum1 (fun a => sum1 (fun b =>
          if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0) x) x =
        cR * cR := by
      have h1 :
          sum1 (fun a => sum1 (fun b =>
            if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0) x) x =
          sum1 (fun a => if a ≤ s then (if R a then cR else 0) else 0) x := by
        apply sum1_congr; intro a _ _
        by_cases ha : a ≤ s
        · cases hRa : R a
          · have hz : sum1 (fun b => if (false && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0) x =
                      sum1 (fun _ => 0) x := by
              apply sum1_congr; intro b _ _; simp
            rw [hz, sum1_const]; simp [ha]
          · have hr : sum1 (fun b => if (true && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0) x =
                      sum1 (fun b => if b ≤ s then (if R b then 1 else 0) else 0) x := by
              apply sum1_congr; intro b _ _
              by_cases hb : b ≤ s <;> cases R b <;> simp [ha, hb]
            rw [hr, sum1_filter_le _ s x hsx]
            simp [ha, cR]
        · have hz : sum1 (fun b => if (R a && R b && decide (a ≤ s) && decide (b ≤ s)) then 1 else 0) x =
                    sum1 (fun _ => 0) x := by
            apply sum1_congr; intro b _ _; simp [ha]
          rw [hz, sum1_const]; simp [ha]
      rw [h1, sum1_filter_le _ s x hsx]
      have hmul : sum1 (fun a => if R a then cR else 0) s =
                  sum1 (fun a => (if R a then 1 else 0) * cR) s := by
        apply sum1_congr; intro a _ _; cases R a <;> simp
      rw [hmul]
      -- ∑ (f a * c) = (∑ f a) * c
      have hfactor : ∀ (f : ℕ → ℕ) (c m : ℕ), sum1 (fun a => f a * c) m = sum1 f m * c := by
        intro f c m
        induction m with
        | zero => simp [sum1]
        | succ k ih =>
          unfold sum1
          rw [ih, Nat.add_mul]
      exact hfactor (fun a => if R a then 1 else 0) cR s
    rw [hsq]
  -- Step 3: Separate RHS into Left Strip + Bottom Strip = 2 * countGrid P s x
  have h_rhs :
      sum1 (fun a => sum1 (fun b =>
        (if (decide (a ≤ s) && P a b) then 1 else 0) +
        (if (decide (b ≤ s) && P a b) then 1 else 0)) x) x =
      2 * countGrid P s x := by
    have hsplit :
        sum1 (fun a => sum1 (fun b =>
          (if (decide (a ≤ s) && P a b) then 1 else 0) +
          (if (decide (b ≤ s) && P a b) then 1 else 0)) x) x =
        sum1 (fun a => sum1 (fun b => if (decide (a ≤ s) && P a b) then 1 else 0) x) x +
        sum1 (fun a => sum1 (fun b => if (decide (b ≤ s) && P a b) then 1 else 0) x) x := by
      rw [← sum1_add]
      apply sum1_congr; intro a _ _
      exact sum1_add _ _ x
    rw [hsplit]
    -- Left strip = countGrid P s x
    have hleft :
        sum1 (fun a => sum1 (fun b => if (decide (a ≤ s) && P a b) then 1 else 0) x) x =
        countGrid P s x := by
      unfold countGrid
      have h1 :
          sum1 (fun a => sum1 (fun b => if (decide (a ≤ s) && P a b) then 1 else 0) x) x =
          sum1 (fun a => if a ≤ s then sum1 (fun b => if P a b then 1 else 0) x else 0) x := by
        apply sum1_congr; intro a _ _
        by_cases ha : a ≤ s
        · simp [ha]
        · have hz : sum1 (fun b => if (decide (a ≤ s) && P a b) then 1 else 0) x = sum1 (fun _ => 0) x := by
            apply sum1_congr; intro b _ _; simp [ha]
          rw [hz, sum1_const]; simp [ha]
      rw [h1, sum1_filter_le _ s x hsx]
    -- Bottom strip = countGrid P x s = countGrid P s x by symmetry of P
    have hbot :
        sum1 (fun a => sum1 (fun b => if (decide (b ≤ s) && P a b) then 1 else 0) x) x =
        countGrid P s x := by
      have h1 :
          sum1 (fun a => sum1 (fun b => if (decide (b ≤ s) && P a b) then 1 else 0) x) x =
          countGrid P x s := by
        unfold countGrid
        apply sum1_congr; intro a _ _
        have h2 :
            sum1 (fun b => if (decide (b ≤ s) && P a b) then 1 else 0) x =
            sum1 (fun b => if b ≤ s then (if P a b then 1 else 0) else 0) x := by
          apply sum1_congr; intro b _ _
          by_cases hb : b ≤ s <;> simp [hb]
        rw [h2, sum1_filter_le _ s x hsx]
      rw [h1, countGrid_transpose]
      unfold countGrid
      apply sum1_congr; intro b _ _
      apply sum1_congr; intro a _ _
      dsimp only
      have hsym : P a b = P b a := by
        dsimp [P]
        have hmul : a * b = b * a := Nat.mul_comm a b
        rw [hmul]
        cases R a <;> cases R b <;> simp
      simp only [hsym]
    rw [hleft, hbot]
    omega
  rw [← h_lhs, ← h_rhs]
  exact h_pt

/-! ## SECTION 3: UNIVERSAL DIRICHLET HYPERBOLA & ODD FERMAT LATTICE THEOREMS -/

-- Exact 2D divisor count D(x) = ∑_{a=1}^x ⌊x / a⌋
def D_exact (x : ℕ) : ℕ := sum1 (fun a => x / a) x

-- Hyperbola strip count: ∑_{a=1}^s ⌊x / a⌋
def D_strip (x s : ℕ) : ℕ := sum1 (fun a => x / a) s

-- Exact Odd Fermat (S, T) Lattice count: ∑_{a=1, a odd}^x ⌊(⌊x / a⌋ + 1) / 2⌋
def D_odd_exact (x : ℕ) : ℕ :=
  sum1 (fun a => if a % 2 = 1 then (x / a + 1) / 2 else 0) x

-- Odd Fermat strip count: ∑_{a=1, a odd}^s ⌊(⌊x / a⌋ + 1) / 2⌋
def D_odd_strip (x s : ℕ) : ℕ :=
  sum1 (fun a => if a % 2 = 1 then (x / a + 1) / 2 else 0) s

-- Theorem 3.1 (UNIVERSAL): Exact Dirichlet Hyperbola Counting Identity for ALL x ∈ ℕ
theorem dirichlet_hyperbola_counting_universal (x s : ℕ)
    (hs_le : s^2 ≤ x) (hs_lt : x < (s + 1)^2) :
    D_exact x + s^2 = 2 * D_strip x s := by
  have h := symmetric_hyperbola_split (fun _ => true) x s hs_le hs_lt
  dsimp at h
  have hcR : sum1 (fun _ => 1) s = s := by rw [sum1_const, Nat.mul_one]
  have hgrid : ∀ m, countGrid (fun a b => true && true && decide (a * b ≤ x)) m x = sum1 (fun a => x / a) m := by
    intro m
    unfold countGrid
    apply sum1_congr; intro a ha _
    have hdiv : x / a ≤ x := Nat.div_le_self x a
    have hr : sum1 (fun b => if (true && true && decide (a * b ≤ x)) then 1 else 0) x =
              sum1 (fun b => if b ≤ x / a then 1 else 0) x := by
      apply sum1_congr; intro b _ _
      have hiff := mul_le_iff_le_div a b x ha
      by_cases hb : b ≤ x / a
      · have hm : a * b ≤ x := hiff.mpr hb; simp [hb, hm]
      · have hm : ¬(a * b ≤ x) := fun hc => hb (hiff.mp hc); simp [hb, hm]
    rw [hr, sum1_le_indicator (x / a) x hdiv]
  rw [hgrid x, hgrid s] at h
  simp only [hcR] at h
  rw [Nat.pow_two s]
  exact h

-- Theorem 3.2 (UNIVERSAL): Exact Odd Fermat (S, T) Lattice Counting Identity for ALL x ∈ ℕ
theorem fermat_odd_lattice_counting_universal (x s : ℕ)
    (hs_le : s^2 ≤ x) (hs_lt : x < (s + 1)^2) :
    D_odd_exact x + ((s + 1) / 2)^2 = 2 * D_odd_strip x s := by
  have h := symmetric_hyperbola_split (fun a => decide (a % 2 = 1)) x s hs_le hs_lt
  dsimp at h
  have hcR : sum1 (fun a => if decide (a % 2 = 1) then 1 else 0) s = (s + 1) / 2 := by
    have hc : sum1 (fun a => if decide (a % 2 = 1) then 1 else 0) s =
              sum1 (fun a => if a % 2 = 1 then 1 else 0) s := by
      apply sum1_congr; intro a _ _; by_cases ha : a % 2 = 1 <;> simp [ha]
    rw [hc, sum1_odd_count]
  have hgrid : ∀ m, countGrid (fun a b => decide (a % 2 = 1) && decide (b % 2 = 1) && decide (a * b ≤ x)) m x =
      sum1 (fun a => if a % 2 = 1 then (x / a + 1) / 2 else 0) m := by
    intro m
    unfold countGrid
    apply sum1_congr; intro a ha _
    by_cases ha_odd : a % 2 = 1
    · have hdiv : x / a ≤ x := Nat.div_le_self x a
      have hr : sum1 (fun b => if (decide (a % 2 = 1) && decide (b % 2 = 1) && decide (a * b ≤ x)) then 1 else 0) x =
                sum1 (fun b => if b % 2 = 1 ∧ b ≤ x / a then 1 else 0) x := by
        apply sum1_congr; intro b _ _
        have hiff := mul_le_iff_le_div a b x ha
        by_cases hb_odd : b % 2 = 1 <;> by_cases hb : b ≤ x / a
        · have hm : a * b ≤ x := hiff.mpr hb; simp [ha_odd, hb_odd, hb, hm]
        · have hm : ¬(a * b ≤ x) := fun hc => hb (hiff.mp hc); simp [ha_odd, hb_odd, hb, hm]
        · have hm : a * b ≤ x := hiff.mpr hb; simp [ha_odd, hb_odd, hb, hm]
        · have hm : ¬(a * b ≤ x) := fun hc => hb (hiff.mp hc); simp [ha_odd, hb_odd, hb, hm]
      rw [hr, sum1_odd_le_indicator (x / a) x hdiv]
      simp [ha_odd]
    · have hz : sum1 (fun b => if (decide (a % 2 = 1) && decide (b % 2 = 1) && decide (a * b ≤ x)) then 1 else 0) x =
                sum1 (fun _ => 0) x := by
        apply sum1_congr; intro b _ _; simp [ha_odd]
      rw [hz, sum1_const]
      simp [ha_odd]
  rw [hgrid x, hgrid s, hcR] at h
  rw [Nat.pow_two ((s + 1) / 2)]
  exact h
end GPSPhase1

/- === Module: GPS_Phase2_Prime_Sieve_Geometry.lean === -/
namespace GPSPhase2
/-!
# Phase 2 Formal Verification: Discrete Geometry of Primes & Sieves
# (Zero Logarithms, Zero External Dependencies, Universal Proofs for ALL n ∈ ℕ)
#
# Certifies:
# 1. Exact Fermat Boundary-Ray Characterization of Odd Primes (S - T = 1 vs S - T ≥ 3)
# 2. Universal Binary-Carry Dichotomy: ⌊2n/d⌋ - 2⌊n/d⌋ ∈ {0, 1}
# 3. Middle-Prime Exact Carry Theorem: n < p ≤ 2n → ⌊2n/p⌋ - 2⌊n/p⌋ = 1
# 4. Universal Central Binomial Sandwich (Zero Logs):
#      ∀ n : ℕ, 4^n ≤ (2n + 1) * C(2n, n)   AND   ∀ n ≥ 1, C(2n, n) < 4^n
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



/-! ## SECTION 1: FERMAT BOUNDARY-RAY PRIMALITY CHARACTERIZATION -/

-- Helper: Difference of squares on ℕ when T ≤ S
theorem nat_sq_sub_sq (S T : ℕ) (hTS : T ≤ S) :
    S * S - T * T = (S - T) * (S + T) := by
  have h : (S - T) * (S + T) + T * T = S * S := by
    calc
      (S - T) * (S + T) + T * T
          = ((S - T) * S + (S - T) * T) + T * T := by rw [Nat.mul_add]
      _   = (S - T) * S + ((S - T) * T + T * T) := by omega
      _   = (S - T) * S + ((S - T) + T) * T := by rw [Nat.add_mul]
      _   = (S - T) * S + S * T := by rw [Nat.sub_add_cancel hTS]
      _   = (S - T) * S + T * S := by rw [Nat.mul_comm S T]
      _   = ((S - T) + T) * S := by rw [Nat.add_mul]
      _   = S * S := by rw [Nat.sub_add_cancel hTS]
  omega

-- Theorem 1.1: Every odd integer n ≥ 3 lies on the Fermat Boundary Ray S - T = 1
theorem fermat_boundary_ray_exists (n : ℕ) (hn : n ≥ 3) (hodd : n % 2 = 1) :
    let S := (n + 1) / 2
    let T := (n - 1) / 2
    S - T = 1 ∧ S * S - T * T = n := by
  intro S T
  have hTS : T ≤ S := by dsimp [S, T]; omega
  have hsub : S - T = 1 := by dsimp [S, T]; omega
  have hadd : S + T = n := by dsimp [S, T]; omega
  constructor
  · exact hsub
  · rw [nat_sq_sub_sq S T hTS, hsub, hadd, Nat.one_mul]

-- Theorem 1.2: Interior Rail Equivalence
-- An odd integer n ≥ 3 has a non-trivial odd factorization (3 ≤ a ≤ b, a * b = n)
-- if and only if it lies on an interior Fermat rail (S - T ≥ 3, S² - T² = n)
theorem fermat_interior_rail_iff_odd_composite (n : ℕ) (hodd : n % 2 = 1) :
    (∃ a b : ℕ, 3 ≤ a ∧ a ≤ b ∧ a * b = n) ↔
    (∃ S T : ℕ, T ≤ S ∧ 3 ≤ S - T ∧ S * S - T * T = n) := by
  constructor
  · rintro ⟨a, b, ha3, hab, hprod⟩
    have ha_odd : a % 2 = 1 := by
      by_cases h : a % 2 = 1
      · exact h
      · have ha_even : a % 2 = 0 := by omega
        have hprod_even : (a * b) % 2 = 0 := by
          rw [Nat.mul_mod, ha_even]; simp
        omega
    have hb_odd : b % 2 = 1 := by
      by_cases h : b % 2 = 1
      · exact h
      · have hb_even : b % 2 = 0 := by omega
        have hprod_even : (a * b) % 2 = 0 := by
          rw [Nat.mul_mod, hb_even]; simp
        omega
    refine ⟨(a + b) / 2, (b - a) / 2, ?_, ?_, ?_⟩
    · omega
    · omega
    · have hTS : (b - a) / 2 ≤ (a + b) / 2 := by omega
      rw [nat_sq_sub_sq _ _ hTS]
      have h1 : (a + b) / 2 - (b - a) / 2 = a := by omega
      have h2 : (a + b) / 2 + (b - a) / 2 = b := by omega
      rw [h1, h2, hprod]
  · rintro ⟨S, T, hTS, hrail, hsq⟩
    refine ⟨S - T, S + T, hrail, by omega, ?_⟩
    rw [← nat_sq_sub_sq S T hTS, hsq]

/-! ## SECTION 2: UNIVERSAL BINARY-CARRY DICHOTOMY (CHEBYSHEV ENGINE) -/

-- Theorem 2.1: Binary Carry Dichotomy
-- For every n ∈ ℕ and divisor d > 0, ⌊2n / d⌋ is either 2⌊n / d⌋ or 2⌊n / d⌋ + 1
theorem binary_carry_dichotomy (n d : ℕ) (hd : 0 < d) :
    (2 * n) / d = 2 * (n / d) ∨ (2 * n) / d = 2 * (n / d) + 1 := by
  have hmod := Nat.div_add_mod n d
  have hlt : n % d < d := Nat.mod_lt n hd
  have h2n : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by
    calc
      2 * n = 2 * (d * (n / d) + n % d) := by rw [hmod]
      _     = 2 * (d * (n / d)) + 2 * (n % d) := by rw [Nat.mul_add]
      _     = d * (2 * (n / d)) + 2 * (n % d) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 2 d, Nat.mul_assoc]
  by_cases h : 2 * (n % d) < d
  · left
    rw [h2n, Nat.mul_add_div hd, Nat.div_eq_of_lt h]
    omega
  · right
    have hge : d ≤ 2 * (n % d) := by omega
    have hrem : 2 * (n % d) - d < d := by omega
    have h2n' : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by
      rw [h2n, Nat.mul_add, Nat.mul_one]
      omega
    rw [h2n', Nat.mul_add_div hd, Nat.div_eq_of_lt hrem]

-- Theorem 2.2: Every Prime-Power Carry in C(2n, n) is Strictly ≤ 1
theorem binary_carry_le_one (n d : ℕ) (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) ≤ 1 := by
  rcases binary_carry_dichotomy n d hd with h | h <;> omega

-- Theorem 2.3: Middle-Prime Exact Carry Theorem
-- Every prime (or integer) p ∈ (n, 2n] has exact carry 1 in C(2n, n)
theorem binary_carry_middle_prime (n p : ℕ) (h1 : n < p) (h2 : p ≤ 2 * n) :
    (2 * n) / p - 2 * (n / p) = 1 := by
  have hp : 0 < p := by omega
  have hlow : n / p = 0 := Nat.div_eq_of_lt h1
  have h2lt : 2 * n - p < p := by omega
  have hdecomp : 2 * n = p * 1 + (2 * n - p) := by omega
  have hhigh : (2 * n) / p = 1 := by
    rw [hdecomp, Nat.mul_add_div hp, Nat.div_eq_of_lt h2lt]
  rw [hlow, hhigh]

/-! ## SECTION 3: UNIVERSAL LOG-FREE CENTRAL BINOMIAL SANDWICH -/

-- Pascal's triangle binomial coefficient C(m, k)
def binom : ℕ → ℕ → ℕ
  | _, 0         => 1
  | 0, _ + 1     => 0
  | m + 1, k + 1 => binom m k + binom m (k + 1)

-- Sum from k = 0 to n inclusive: f(0) + f(1) + ... + f(n)
def sum0 (f : ℕ → ℕ) : ℕ → ℕ
  | 0     => f 0
  | n + 1 => sum0 f n + f (n + 1)

-- Lemma 3.1: Boundary properties of binom
theorem binom_zero_right (m : ℕ) : binom m 0 = 1 := by
  cases m <;> rfl

theorem binom_eq_zero_of_lt (m k : ℕ) (h : m < k) : binom m k = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      unfold binom
      rw [ih j (by omega), ih (j + 1) (by omega)]

theorem binom_self (m : ℕ) : binom m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold binom
    rw [ih, binom_eq_zero_of_lt m (m + 1) (by omega)]

-- Lemma 3.2: Pascal Row Sum = 2^m
theorem sum0_add (f g : ℕ → ℕ) (n : ℕ) :
    sum0 (fun k => f k + g k) n = sum0 f n + sum0 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum0 (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sum0 f k + f (k + 1)) + (sum0 g k + g (k + 1))
    omega

theorem sum0_shift (f : ℕ → ℕ) (n : ℕ) :
    sum0 f (n + 1) = f 0 + sum0 (fun k => f (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum0 f (k + 1) + f (k + 2) = f 0 + (sum0 (fun j => f (j + 1)) k + f (k + 2))
    rw [ih]
    omega

theorem binom_row_sum (m : ℕ) :
    sum0 (fun k => binom m k) m = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum0_shift]
    have h0 : binom (m + 1) 0 = 1 := rfl
    rw [h0]
    have hstep : sum0 (fun k => binom (m + 1) (k + 1)) m =
                 sum0 (fun k => binom m k) m + sum0 (fun k => binom m (k + 1)) m := by
      have hc : sum0 (fun k => binom (m + 1) (k + 1)) m =
                sum0 (fun k => binom m k + binom m (k + 1)) m := rfl
      rw [hc, sum0_add]
    rw [hstep, ih]
    have htail : 1 + sum0 (fun k => binom m (k + 1)) m = sum0 (fun k => binom m k) (m + 1) := by
      rw [sum0_shift, binom_zero_right]
    have htail2 : sum0 (fun k => binom m k) (m + 1) = 2^m := by
      change sum0 (fun k => binom m k) m + binom m (m + 1) = 2^m
      rw [ih, binom_eq_zero_of_lt m (m + 1) (by omega), Nat.add_zero]
    rw [Nat.pow_succ]
    omega

-- Lemma 3.3: Pointwise domination in sum0
theorem le_sum0 (f : ℕ → ℕ) (k n : ℕ) (h : k ≤ n) :
    f k ≤ sum0 f n := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact Nat.le_refl _
  | succ m ih =>
    change f k ≤ sum0 f m + f (m + 1)
    by_cases hk : k = m + 1
    · subst hk; omega
    · have hle : k ≤ m := by omega
      have h1 := ih hle
      omega

theorem sum0_le_const (f : ℕ → ℕ) (M n : ℕ) (h : ∀ k, k ≤ n → f k ≤ M) :
    sum0 f n ≤ (n + 1) * M := by
  induction n with
  | zero =>
    change f 0 ≤ 1 * M
    have h0 := h 0 (Nat.le_refl 0)
    omega
  | succ m ih =>
    change sum0 f m + f (m + 1) ≤ (m + 2) * M
    have h1 : sum0 f m ≤ (m + 1) * M := ih (fun k hk => h k (by omega))
    have h2 : f (m + 1) ≤ M := h (m + 1) (Nat.le_refl _)
    have hmul : (m + 2) * M = (m + 1) * M + M := by rw [Nat.succ_mul]
    omega

-- Lemma 3.4: Absorption Identity: (k + 1) * C(m, k + 1) = (m - k) * C(m, k)
theorem binom_absorption (m k : ℕ) :
    (k + 1) * binom m (k + 1) = (m - k) * binom m k := by
  induction m generalizing k with
  | zero =>
    simp [binom]
  | succ m ih =>
    by_cases hk : m < k
    · rw [binom_eq_zero_of_lt (m + 1) (k + 1) (by omega)]
      have hsub : m + 1 - k = 0 := by omega
      rw [hsub]; simp
    · have hkm : k ≤ m := by omega
      cases k with
      | zero =>
        change 1 * binom (m + 1) 1 = (m + 1 - 0) * binom (m + 1) 0
        rw [binom_zero_right, Nat.sub_zero, Nat.mul_one, Nat.one_mul]
        -- binom (m + 1) 1 = m + 1
        clear ih hkm hk
        induction m with
        | zero => rfl
        | succ r ihr =>
          change binom (r + 1) 0 + binom (r + 1) 1 = r + 2
          rw [binom_zero_right, ihr]
          omega
      | succ j =>
        have h1 := ih (j + 1)
        have h2 := ih j
        change (j + 2) * (binom m (j + 1) + binom m (j + 2)) =
               (m + 1 - (j + 1)) * (binom m j + binom m (j + 1))
        have hsub1 : m + 1 - (j + 1) = m - j := by omega
        rw [hsub1, Nat.mul_add, Nat.mul_add]
        have hsplit : (j + 2) * binom m (j + 1) = (j + 1) * binom m (j + 1) + binom m (j + 1) := by
          rw [Nat.succ_mul]
        have hsplit2 : (m - j) * binom m (j + 1) = (m - (j + 1)) * binom m (j + 1) + binom m (j + 1) := by
          have hs : m - j = (m - (j + 1)) + 1 := by omega
          rw [hs, Nat.add_mul, Nat.one_mul]
        rw [hsplit, hsplit2, h1, h2]
        omega

-- Lemma 3.5: Unimodality of Row 2n (Central Binomial C(2n, n) is the Row Maximum)
theorem binom_le_central_left (n k : ℕ) (hk : k ≤ n) :
    binom (2 * n) k ≤ binom (2 * n) n := by
  have hstep : ∀ j, j < n → binom (2 * n) j ≤ binom (2 * n) (j + 1) := by
    intro j hj
    have habs := binom_absorption (2 * n) j
    have hcoeff : j + 1 ≤ 2 * n - j := by omega
    have hmul : (j + 1) * binom (2 * n) j ≤ (2 * n - j) * binom (2 * n) j :=
      Nat.mul_le_mul_right _ hcoeff
    rw [← habs] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  -- Induction on d = n - k
  have hgen : ∀ d, d ≤ n → binom (2 * n) (n - d) ≤ binom (2 * n) n := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have h1 : n - (r + 1) < n := by omega
      have h2 : n - (r + 1) + 1 = n - r := by omega
      have hs := hstep (n - (r + 1)) h1
      rw [h2] at hs
      exact Nat.le_trans hs (ih (by omega))
  have heq : n - (n - k) = k := by omega
  have hres := hgen (n - k) (by omega)
  rw [heq] at hres
  exact hres

theorem binom_le_central_right (n k : ℕ) (hk1 : n ≤ k) (hk2 : k ≤ 2 * n) :
    binom (2 * n) k ≤ binom (2 * n) n := by
  have hstep : ∀ j, n ≤ j → j < 2 * n → binom (2 * n) (j + 1) ≤ binom (2 * n) j := by
    intro j hj1 hj2
    have habs := binom_absorption (2 * n) j
    have hcoeff : 2 * n - j ≤ j + 1 := by omega
    have hmul : (2 * n - j) * binom (2 * n) j ≤ (j + 1) * binom (2 * n) j :=
      Nat.mul_le_mul_right _ hcoeff
    rw [← habs] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hgen : ∀ d, d ≤ n → binom (2 * n) (n + d) ≤ binom (2 * n) n := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hs := hstep (n + r) (by omega) (by omega)
      have heq : n + r + 1 = n + (r + 1) := by omega
      rw [heq] at hs
      exact Nat.le_trans hs (ih (by omega))
  have heq : n + (k - n) = k := by omega
  have hres := hgen (k - n) (by omega)
  rw [heq] at hres
  exact hres

theorem central_binom_is_max (n k : ℕ) (hk : k ≤ 2 * n) :
    binom (2 * n) k ≤ binom (2 * n) n := by
  by_cases h : k ≤ n
  · exact binom_le_central_left n k h
  · exact binom_le_central_right n k (by omega) hk

-- Helper: 2^(2n) = 4^n
theorem two_pow_two_mul (n : ℕ) : 2^(2 * n) = 4^n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]
    omega

-- Theorem 3.1 (UNIVERSAL LOWER BOUND): 4^n ≤ (2n + 1) * C(2n, n) for ALL n ∈ ℕ
theorem four_pow_le_central_binom_mul (n : ℕ) :
    4^n ≤ (2 * n + 1) * binom (2 * n) n := by
  rw [← two_pow_two_mul n, ← binom_row_sum (2 * n)]
  exact sum0_le_const (fun k => binom (2 * n) k) (binom (2 * n) n) (2 * n)
    (fun k hk => central_binom_is_max n k hk)

-- Theorem 3.2 (UNIVERSAL STRICT UPPER BOUND): C(2n, n) < 4^n for ALL n ≥ 1
theorem central_binom_lt_four_pow (n : ℕ) (hn : 1 ≤ n) :
    binom (2 * n) n < 4^n := by
  rw [← two_pow_two_mul n, ← binom_row_sum (2 * n)]
  have h2n : 2 * n = (2 * n - 1) + 1 := by omega
  rw [h2n, sum0_shift, binom_zero_right]
  have hle : binom ((2 * n - 1) + 1) n ≤ sum0 (fun k => binom ((2 * n - 1) + 1) (k + 1)) (2 * n - 1) := by
    have hn' : n = (n - 1) + 1 := by omega
    have hidx : n - 1 ≤ 2 * n - 1 := by omega
    have hsub := le_sum0 (fun k => binom ((2 * n - 1) + 1) (k + 1)) (n - 1) (2 * n - 1) hidx
    rw [← hn'] at hsub
    exact hsub
  rw [← h2n] at hle
  rw [← h2n]
  omega
end GPSPhase2

/- === Module: GPS_Phase3_Mobius_Liouville_Bridge.lean === -/
namespace GPSPhase3
/-!
# Phase 3 Formal Verification: Möbius Origin Collapse & UNIVERSAL Square-Scaling Bridge
# (Zero Logarithms, Zero External Dependencies, Universal Proofs for ALL x ∈ ℕ!)
#
# Certifies UNIVERSALLY:
# 1. Single-Prime & Multi-Prime Möbius Origin Collapse:
#      ∏_i (∑_{j=0}^{e_i} μ(p_i^j)) = 1 ↔ ∀ i, e_i = 0
# 2. Universal Square-Free Decomposition (Existence AND Uniqueness — WITHOUT Prime Factorization!):
#      ∀ n ≥ 1, ∃! (m, k), isSquareFree m ∧ n = m * k²
# 3. UNIVERSAL SQUARE-SCALING BRIDGE (∀ x ∈ ℕ, for ANY square-invariant λ with λ(m*k²) = μ(m)):
#      ∑_{n=1}^x λ(n) = ∑_{k=1}^x ∑_{m=1}^{⌊x / k²⌋} μ(m)
#    i.e. L(x) = ∑_{k ≤ √x} M(⌊x / k²⌋) universally for ALL x ∈ ℕ!
# 4. Universal Parity Preservation Across Square Shells: Ω(m * k²) % 2 = Ω(m) % 2
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




/-! ## SECTION 1: UNIVERSAL SQUARE-FREE DECOMPOSITION (EXISTENCE + UNIQUENESS) -/

def isSquareFree (m : ℕ) : Prop :=
  1 ≤ m ∧ ∀ d : ℕ, 2 ≤ d → ¬ (d * d ∣ m)

-- Helper: Coprimality lifts to squares: gcd(a, b) = 1 → gcd(a², b²) = 1
theorem coprime_sq (a b : ℕ) (h : Nat.gcd a b = 1) :
    Nat.gcd (a * a) (b * b) = 1 := by
  have h1 : Nat.gcd a (b * b) = 1 := Nat.Coprime.mul_right h h
  exact Nat.Coprime.mul_left h1 h1

-- Theorem 1.1 (UNIVERSAL UNIQUENESS OF SQUARE-FREE DECOMPOSITION n = m * k²):
-- If m1 * k1² = m2 * k2² with both m1, m2 square-free and k1, k2 ≥ 1, then m1 = m2 ∧ k1 = k2!
theorem squarefree_decomp_unique (m1 k1 m2 k2 : ℕ)
    (hsf1 : isSquareFree m1) (hsf2 : isSquareFree m2)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (heq : m1 * (k1 * k1) = m2 * (k2 * k2)) :
    m1 = m2 ∧ k1 = k2 := by
  let g := Nat.gcd k1 k2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k2 (by omega)
  have hd1 : g ∣ k1 := Nat.gcd_dvd_left k1 k2
  have hd2 : g ∣ k2 := Nat.gcd_dvd_right k1 k2
  let a := k1 / g
  let b := k2 / g
  have hk1_eq : g * a = k1 := Nat.mul_div_cancel' hd1
  have hk2_eq : g * b = k2 := Nat.mul_div_cancel' hd2
  have hcop : Nat.gcd a b = 1 := by
    have hmul : g * Nat.gcd a b = g * 1 := by
      rw [← Nat.gcd_mul_left, hk1_eq, hk2_eq, Nat.mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  -- Cancel g² from both sides: m1 * a² = m2 * b²
  have hcancel : m1 * (a * a) = m2 * (b * b) := by
    have hg2_pos : 0 < g * g := Nat.mul_pos hg_pos hg_pos
    have hL : (g * g) * (m1 * (a * a)) = m1 * (k1 * k1) := by
      rw [← hk1_eq]
      calc (g * g) * (m1 * (a * a)) = m1 * ((g * g) * (a * a)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (g * g) m1, Nat.mul_assoc]
        _ = m1 * ((g * a) * (g * a)) := by
              have hsq : (g * g) * (a * a) = (g * a) * (g * a) := by
                calc (g * g) * (a * a) = g * (g * (a * a)) := Nat.mul_assoc g g (a * a)
                  _ = g * ((g * a) * a) := by rw [← Nat.mul_assoc g a a]
                  _ = g * ((a * g) * a) := by rw [Nat.mul_comm g a]
                  _ = g * (a * (g * a)) := by rw [Nat.mul_assoc a g a]
                  _ = (g * a) * (g * a) := by rw [← Nat.mul_assoc g a (g * a)]
              rw [hsq]
    have hR : (g * g) * (m2 * (b * b)) = m2 * (k2 * k2) := by
      rw [← hk2_eq]
      calc (g * g) * (m2 * (b * b)) = m2 * ((g * g) * (b * b)) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (g * g) m2, Nat.mul_assoc]
        _ = m2 * ((g * b) * (g * b)) := by
              have hsq : (g * g) * (b * b) = (g * b) * (g * b) := by
                calc (g * g) * (b * b) = g * (g * (b * b)) := Nat.mul_assoc g g (b * b)
                  _ = g * ((g * b) * b) := by rw [← Nat.mul_assoc g b b]
                  _ = g * ((b * g) * b) := by rw [Nat.mul_comm g b]
                  _ = g * (b * (g * b)) := by rw [Nat.mul_assoc b g b]
                  _ = (g * b) * (g * b) := by rw [← Nat.mul_assoc g b (g * b)]
              rw [hsq]
    have hboth : (g * g) * (m1 * (a * a)) = (g * g) * (m2 * (b * b)) := by
      rw [hL, hR, heq]
    exact Nat.eq_of_mul_eq_mul_left hg2_pos hboth
  -- Since gcd(a², b²) = 1 and a² | m2 * b², we get a² | m2, forcing a = 1!
  have hcop2 : Nat.gcd (a * a) (b * b) = 1 := coprime_sq a b hcop
  have ha2_dvd : a * a ∣ m2 := by
    have h1 : a * a ∣ m2 * (b * b) := by rw [← hcancel]; exact Nat.dvd_mul_left (a * a) m1
    have h2 : a * a ∣ (b * b) * m2 := by rw [Nat.mul_comm (b * b) m2]; exact h1
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop2 h2
  have hb2_dvd : b * b ∣ m1 := by
    have hcop2' : Nat.gcd (b * b) (a * a) = 1 := by rw [Nat.gcd_comm]; exact hcop2
    have h1 : b * b ∣ m1 * (a * a) := by rw [hcancel]; exact Nat.dvd_mul_left (b * b) m2
    have h2 : b * b ∣ (a * a) * m1 := by rw [Nat.mul_comm (a * a) m1]; exact h1
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop2' h2
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0
    · have hk0 : g * 0 = k1 := by rw [← h0]; exact hk1_eq
      rw [Nat.mul_zero] at hk0; omega
    · exact Nat.pos_of_ne_zero h0
  have hb_pos : 1 ≤ b := by
    by_cases h0 : b = 0
    · have hk0 : g * 0 = k2 := by rw [← h0]; exact hk2_eq
      rw [Nat.mul_zero] at hk0; omega
    · exact Nat.pos_of_ne_zero h0
  have ha1 : a = 1 := by
    by_cases h2 : 2 ≤ a
    · exact absurd ha2_dvd (hsf2.2 a h2)
    · omega
  have hb1 : b = 1 := by
    by_cases h2 : 2 ≤ b
    · exact absurd hb2_dvd (hsf1.2 b h2)
    · omega
  have hk_eq : k1 = k2 := by rw [← hk1_eq, ← hk2_eq, ha1, hb1]
  have hm_eq : m1 = m2 := by rw [ha1, hb1, Nat.mul_one, Nat.mul_one] at hcancel; exact hcancel
  exact ⟨hm_eq, hk_eq⟩

-- Decidable check for whether n has a square divisor d² (2 ≤ d ≤ n)
def findSqDivAux (n : ℕ) : ℕ → Option ℕ
  | 0     => none
  | 1     => none
  | d + 2 =>
    let cand := d + 2
    if n % (cand * cand) = 0 then some cand else findSqDivAux n (d + 1)

theorem findSqDivAux_some (n limit d : ℕ) (h : findSqDivAux n limit = some d) :
    2 ≤ d ∧ d * d ∣ n := by
  induction limit with
  | zero => cases h
  | succ k ih =>
    cases k with
    | zero => cases h
    | succ r =>
      unfold findSqDivAux at h
      by_cases hdiv : n % ((r + 2) * (r + 2)) = 0
      · simp [hdiv] at h
        subst h
        exact ⟨by omega, Nat.dvd_of_mod_eq_zero hdiv⟩
      · simp [hdiv] at h
        exact ih h

theorem findSqDivAux_none (n limit : ℕ) (h : findSqDivAux n limit = none) :
    ∀ d, 2 ≤ d → d ≤ limit → ¬ (d * d ∣ n) := by
  induction limit with
  | zero => intro d h1 h2; omega
  | succ k ih =>
    cases k with
    | zero => intro d h1 h2; omega
    | succ r =>
      unfold findSqDivAux at h
      by_cases hdiv : n % ((r + 2) * (r + 2)) = 0
      · simp [hdiv] at h
      · simp [hdiv] at h
        intro d hd1 hd2
        by_cases heq : d = r + 2
        · subst heq
          intro hdvd
          exact hdiv (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih h d hd1 (by omega)

-- Theorem 1.2 (UNIVERSAL EXISTENCE OF SQUARE-FREE DECOMPOSITION n = m * k²):
-- Every positive integer n ≥ 1 factors as n = m * k² with m square-free and k ≥ 1!
theorem squarefree_decomp_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ m k : ℕ, isSquareFree m ∧ 1 ≤ k ∧ n = m * (k * k) :=
  match hfind : findSqDivAux n n with
  | none =>
    ⟨n, 1, ⟨hn, fun d hd2 hdvd => by
      have hdle : d ≤ n := by
        have hdd : d * d ≤ n := Nat.le_of_dvd (by omega) hdvd
        have h1 : d ≤ d * d := Nat.le_mul_self d
        omega
      exact findSqDivAux_none n n hfind d hd2 hdle hdvd⟩, by omega, by simp⟩
  | some d =>
    have ⟨hd2, hdvd⟩ := findSqDivAux_some n n d hfind
    have hdd_ge : 4 ≤ d * d := Nat.mul_le_mul hd2 hd2
    have hq_pos : 1 ≤ n / (d * d) := by
      have hle : d * d ≤ n := Nat.le_of_dvd (by omega) hdvd
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hq_lt : n / (d * d) < n := Nat.div_lt_self (by omega) (by omega)
    let ⟨m, k, hsf, hk1, hrec⟩ := squarefree_decomp_exists (n / (d * d)) hq_pos
    ⟨m, k * d, hsf, Nat.mul_pos hk1 (by omega), by
      have hn_eq : n = (n / (d * d)) * (d * d) := by
        rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hdvd).symm
      rw [hn_eq, hrec]
      calc m * (k * k) * (d * d) = m * ((k * k) * (d * d)) := Nat.mul_assoc m _ _
        _ = m * ((k * d) * (k * d)) := by
          have hsq : (k * k) * (d * d) = (k * d) * (k * d) := by
            calc (k * k) * (d * d) = k * (k * (d * d)) := Nat.mul_assoc k k (d * d)
              _ = k * ((k * d) * d) := by rw [← Nat.mul_assoc k d d]
              _ = k * ((d * k) * d) := by rw [Nat.mul_comm k d]
              _ = k * (d * (k * d)) := by rw [Nat.mul_assoc d k d]
              _ = (k * d) * (k * d) := by rw [← Nat.mul_assoc k d (k * d)]
          rw [hsq]⟩
termination_by n

/-! ## SECTION 2: UNIVERSAL SQUARE-SCALING BRIDGE L(x) = ∑_{k=1}^x M(⌊x / k²⌋) -/

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0     => 0
  | n + 1 => sumZ f n + f (n + 1)

theorem sumZ_add (f g : ℕ → ℤ) (n : ℕ) :
    sumZ (fun k => f k + g k) n = sumZ f n + sumZ g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumZ (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sumZ f k + f (k + 1)) + (sumZ g k + g (k + 1))
    omega

theorem sumZ_congr (f g : ℕ → ℤ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sumZ f n = sumZ g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumZ f k + f (k + 1) = sumZ g k + g (k + 1)
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem sumZ_zero (n : ℕ) : sumZ (fun _ => (0 : ℤ)) n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change sumZ (fun _ => 0) k + 0 = 0; rw [ih]; rfl

theorem sumZ_swap (F : ℕ → ℕ → ℤ) (m n : ℕ) :
    sumZ (fun a => sumZ (fun b => F a b) n) m =
    sumZ (fun b => sumZ (fun a => F a b) m) n := by
  induction m with
  | zero =>
    change 0 = sumZ (fun _ => 0) n
    rw [sumZ_zero]
  | succ i ihi =>
    change sumZ (fun a => sumZ (fun b => F a b) n) i + sumZ (fun b => F (i + 1) b) n =
           sumZ (fun b => sumZ (fun a => F a b) (i + 1)) n
    rw [ihi, ← sumZ_add]
    apply sumZ_congr; intro b _ _; rfl

-- Helper: Reindexing multiples of D = k² in [1..x]
theorem sumZ_multiples_reindex (D : ℕ) (hD : 1 ≤ D) (F : ℕ → ℤ) (x : ℕ) :
    sumZ (fun n => if n % D = 0 then F (n / D) else 0) x = sumZ F (x / D) := by
  induction x with
  | zero =>
    have hz : 0 / D = 0 := Nat.zero_div D
    simp [sumZ, hz]
  | succ r ih =>
    change sumZ (fun n => if n % D = 0 then F (n / D) else 0) r +
           (if (r + 1) % D = 0 then F ((r + 1) / D) else 0) = sumZ F ((r + 1) / D)
    rw [ih]
    by_cases hdiv : (r + 1) % D = 0
    · have hq : (r + 1) / D = r / D + 1 := by
        have h1 := Nat.div_add_mod (r + 1) D
        have h2 := Nat.div_add_mod r D
        have hm2 : r % D < D := Nat.mod_lt r hD
        rw [hdiv, Nat.add_zero] at h1
        have hstep : r % D + 1 = D := by
          by_cases heq : r % D + 1 = D
          · exact heq
          · have hlt2 : r % D + 1 < D := by omega
            have hmod : (r + 1) % D = r % D + 1 := by
              have hr1 : r + 1 = D * (r / D) + (r % D + 1) := by omega
              rw [hr1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
            omega
        have hmul2 : D * ((r + 1) / D) = D * (r / D + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.eq_of_mul_eq_mul_left hD hmul2
      simp only [hdiv, ↓reduceIte, hq]; rfl
    · have hq : (r + 1) / D = r / D := by
        have h2 := Nat.div_add_mod r D
        have hm2 : r % D < D := Nat.mod_lt r hD
        have hlt2 : r % D + 1 < D := by
          by_cases heq : r % D + 1 = D
          · have hr1 : r + 1 = D * (r / D + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            have h0 : (r + 1) % D = 0 := by rw [hr1, Nat.mul_mod_right]
            exact absurd h0 hdiv
          · omega
        have hr1 : r + 1 = D * (r / D) + (r % D + 1) := by omega
        rw [hr1, Nat.mul_add_div hD, Nat.div_eq_of_lt hlt2, Nat.add_zero]
      simp [hdiv, hq]

-- Helper: Summing a function that is zero except at a single index k0 ∈ [1..x]
theorem sumZ_single (f : ℕ → ℤ) (k0 x : ℕ) (h1 : 1 ≤ k0) (h2 : k0 ≤ x)
    (hzero : ∀ k, 1 ≤ k → k ≤ x → k ≠ k0 → f k = 0) :
    sumZ f x = f k0 := by
  induction x with
  | zero => omega
  | succ r ih =>
    change sumZ f r + f (r + 1) = f k0
    by_cases heq : r + 1 = k0
    · subst heq
      have hz : sumZ f r = sumZ (fun _ => (0 : ℤ)) r := by
        apply sumZ_congr; intro k hk1 hk2
        exact hzero k hk1 (by omega) (by omega)
      rw [hz, sumZ_zero]; omega
    · have hle : k0 ≤ r := by omega
      have hfr : f (r + 1) = 0 := hzero (r + 1) (by omega) (by omega) heq
      rw [ih hle (fun k hk1 hk2 hne => hzero k hk1 (by omega) hne), hfr]
      omega

-- Theorem 2.1 (UNIVERSAL SQUARE-SCALING BRIDGE FOR ALL x ∈ ℕ!):
-- For ANY arithmetic functions λ, μ : ℕ → ℤ satisfying:
--   (1) μ vanishes on non-square-free integers: ¬ isSquareFree m → μ m = 0
--   (2) λ(m * k²) = μ(m) for all square-free m and k ≥ 1
-- we have UNIVERSALLY for ALL x ∈ ℕ:
--   ∑_{n=1}^x λ(n) = ∑_{k=1}^x ∑_{m=1}^{⌊x / k²⌋} μ(m)   (i.e. L(x) = ∑_{k ≤ √x} M(⌊x / k²⌋)!)
theorem universal_square_scaling_bridge (lam mu : ℕ → ℤ)
    (h_mu_sf : ∀ m, 1 ≤ m → ¬ isSquareFree m → mu m = 0)
    (h_lam_sq : ∀ m k, isSquareFree m → 1 ≤ k → lam (m * (k * k)) = mu m)
    (x : ℕ) :
    sumZ lam x = sumZ (fun k => sumZ mu (x / (k * k))) x := by
  -- Step 1: For every n ∈ [1..x], λ(n) = ∑_{k=1}^x (if k² ∣ n then μ(n / k²) else 0)
  have hpoint : sumZ lam x =
      sumZ (fun n => sumZ (fun k => if n % (k * k) = 0 then mu (n / (k * k)) else 0) x) x := by
    apply sumZ_congr; intro n hn1 hn2
    rcases squarefree_decomp_exists n hn1 with ⟨m0, k0, hsf0, hk0_1, hn_eq⟩
    have hk0_le : k0 ≤ x := by
      have hk2_le : k0 * k0 ≤ n := by
        rw [hn_eq]
        have h1 : 1 * (k0 * k0) ≤ m0 * (k0 * k0) := Nat.mul_le_mul_right (k0 * k0) hsf0.1
        omega
      have hk_le_sq : k0 ≤ k0 * k0 := Nat.le_mul_self k0
      omega
    have hsingle := sumZ_single
      (fun k => if n % (k * k) = 0 then mu (n / (k * k)) else 0) k0 x hk0_1 hk0_le
      (fun k hk1 hk2 hne => by
        by_cases hdiv : n % (k * k) = 0
        · simp only [hdiv, ↓reduceIte]
          have hdvd : k * k ∣ n := Nat.dvd_of_mod_eq_zero hdiv
          have hq_pos : 1 ≤ n / (k * k) := by
            have hle : k * k ≤ n := Nat.le_of_dvd (by omega) hdvd
            exact (Nat.le_div_iff_mul_le (Nat.mul_pos hk1 hk1)).mpr (by omega)
          have hnot_sf : ¬ isSquareFree (n / (k * k)) := by
            intro hsf_q
            have hmul : (n / (k * k)) * (k * k) = n := by
              rw [Nat.mul_comm]; exact Nat.mul_div_cancel' hdvd
            have heq_both : (n / (k * k)) * (k * k) = m0 * (k0 * k0) := by
              rw [hmul, hn_eq]
            have ⟨_, hkeq⟩ := squarefree_decomp_unique (n / (k * k)) k m0 k0 hsf_q hsf0 hk1 hk0_1 heq_both
            exact hne hkeq
          exact h_mu_sf (n / (k * k)) hq_pos hnot_sf
        · simp [hdiv])
    rw [hsingle]
    have hdiv0 : n % (k0 * k0) = 0 := by
      rw [hn_eq]; exact Nat.mul_mod_left m0 (k0 * k0)
    have hq0 : n / (k0 * k0) = m0 := by
      rw [hn_eq]; exact Nat.mul_div_cancel m0 (Nat.mul_pos hk0_1 hk0_1)
    simp only [hdiv0, ↓reduceIte, hq0]
    rw [hn_eq]
    exact h_lam_sq m0 k0 hsf0 hk0_1
  -- Step 2: Swap n and k, then reindex multiples of k²!
  rw [hpoint, sumZ_swap]
  apply sumZ_congr; intro k hk1 _
  exact sumZ_multiples_reindex (k * k) (Nat.mul_pos hk1 hk1) mu x

/-! ## SECTION 3: SINGLE-PRIME & MULTI-PRIME MÖBIUS ORIGIN COLLAPSE -/

def mobiusPrimePow : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | _ + 2 => 0

def mobiusPowerSum : ℕ → ℤ
  | 0     => mobiusPrimePow 0
  | e + 1 => mobiusPowerSum e + mobiusPrimePow (e + 1)

theorem mobiusPowerSum_dichotomy (e : ℕ) :
    mobiusPowerSum e = if e = 0 then 1 else 0 := by
  cases e with
  | zero => rfl
  | succ k =>
    induction k with
    | zero => rfl
    | succ r ih =>
      change mobiusPowerSum (r + 1) + mobiusPrimePow (r + 2) = if r + 2 = 0 then 1 else 0
      rw [ih]; rfl

def divisorMobiusSum : List ℕ → ℤ
  | []      => 1
  | e :: es => mobiusPowerSum e * divisorMobiusSum es

theorem divisorMobiusSum_eq_one_iff (exps : List ℕ) :
    divisorMobiusSum exps = 1 ↔ (∀ e ∈ exps, e = 0) := by
  induction exps with
  | nil => simp [divisorMobiusSum]
  | cons e es ih =>
    unfold divisorMobiusSum
    rw [mobiusPowerSum_dichotomy e]
    by_cases he : e = 0
    · simp [he, ih]
    · simp [he]
end GPSPhase3

/- === Module: GPS_Phase4_Farey_Visibility_Geometry.lean === -/
namespace GPSPhase4
/-!
# Phase 4 Formal Verification: 2D Farey Lattice Visibility Ray Geometry (UPGRADED — 100% UNIVERSAL)
# (Zero Logarithms, Zero Complex Numbers, Zero External Dependencies)
#
# Certifies UNIVERSALLY for ALL parameters:
# 1. Unimodular Determinant Implies Visibility (gcd(p, q) = 1)
# 2. Exact Mediant Subdivision Preserves Unit Triangle Area (Det = 1) & Visibility
# 3. Strict Cross-Multiplied Slope Ordering: p1/q1 < (p1+p2)/(q1+q2) < p2/q2
# 4. Universal Farey Next-Term Generator Invariant: (k*c - a)*d - c*(k*d - b) = 1
# 5. Exact 2D Triangle Lattice Point Count: 2 * ∑_{q=1}^N q = N * (N + 1)
# 6. UNIVERSAL 2D VISIBILITY-TRIANGLE PARTITION THEOREM (∀ N ∈ ℕ):
#      2 * ∑_{d=1}^N PhiDirect(⌊N / d⌋) = N * (N + 1)
#    (Every integer lattice point in the 2D triangle 1 ≤ p ≤ q ≤ N belongs to a UNIQUE
#     scaled visible shell d = gcd(p, q)!)
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




/-! ## SECTION 1: UNIMODULAR PRIMITIVE TRIANGLES & MEDIANT VISIBILITY -/

theorem unimodular_left_coprime (p1 q1 p2 q2 : ℕ)
    (hdet : p2 * q1 = p1 * q2 + 1) :
    Nat.gcd p1 q1 = 1 := by
  let g := Nat.gcd p1 q1
  have hgp : g ∣ p1 := Nat.gcd_dvd_left p1 q1
  have hgq : g ∣ q1 := Nat.gcd_dvd_right p1 q1
  have h1 : g ∣ p2 * q1 := Nat.dvd_trans hgq (Nat.dvd_mul_left q1 p2)
  have h2 : g ∣ p1 * q2 := Nat.dvd_trans hgp (Nat.dvd_mul_right p1 q2)
  rw [hdet] at h1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)

theorem unimodular_right_coprime (p1 q1 p2 q2 : ℕ)
    (hdet : p2 * q1 = p1 * q2 + 1) :
    Nat.gcd p2 q2 = 1 := by
  let g := Nat.gcd p2 q2
  have hgp : g ∣ p2 := Nat.gcd_dvd_left p2 q2
  have hgq : g ∣ q2 := Nat.gcd_dvd_right p2 q2
  have h1 : g ∣ p2 * q1 := Nat.dvd_trans hgp (Nat.dvd_mul_right p2 q1)
  have h2 : g ∣ p1 * q2 := Nat.dvd_trans hgq (Nat.dvd_mul_left q2 p1)
  rw [hdet] at h1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h2).mp h1)

theorem mediant_left_unimodular (p1 q1 p2 q2 : ℕ)
    (hdet : p2 * q1 = p1 * q2 + 1) :
    (p1 + p2) * q1 = p1 * (q1 + q2) + 1 := by
  rw [Nat.add_mul, Nat.mul_add, hdet]; omega

theorem mediant_right_unimodular (p1 q1 p2 q2 : ℕ)
    (hdet : p2 * q1 = p1 * q2 + 1) :
    p2 * (q1 + q2) = (p1 + p2) * q2 + 1 := by
  rw [Nat.mul_add, Nat.add_mul, hdet]; omega

theorem mediant_is_visible (p1 q1 p2 q2 : ℕ)
    (hdet : p2 * q1 = p1 * q2 + 1) :
    Nat.gcd (p1 + p2) (q1 + q2) = 1 :=
  unimodular_right_coprime p1 q1 (p1 + p2) (q1 + q2) (mediant_left_unimodular p1 q1 p2 q2 hdet)

theorem mediant_strict_ordering (p1 q1 p2 q2 : ℕ)
    (hdet : p2 * q1 = p1 * q2 + 1) :
    p1 * (q1 + q2) < (p1 + p2) * q1 ∧ (p1 + p2) * q2 < p2 * (q1 + q2) := by
  have hL := mediant_left_unimodular p1 q1 p2 q2 hdet
  have hR := mediant_right_unimodular p1 q1 p2 q2 hdet
  constructor <;> omega

theorem farey_next_term_unimodular (a b c d k : ℤ)
    (hdet : c * b - a * d = 1) :
    (k * c - a) * d - c * (k * d - b) = 1 := by
  have h1 : (k * c - a) * d = k * c * d - a * d := Int.sub_mul (k * c) a d
  have h2 : c * (k * d - b) = c * (k * d) - c * b := Int.mul_sub c (k * d) b
  have h3 : k * c * d = c * (k * d) := by
    rw [Int.mul_assoc k c d, Int.mul_comm k (c * d), Int.mul_assoc c d k, Int.mul_comm d k]
  rw [h1, h2, h3]; omega

/-! ## SECTION 2: UNIVERSAL 2D VISIBILITY-TRIANGLE PARTITION THEOREM (∀ N ∈ ℕ) -/

def sum1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0     => 0
  | n + 1 => sum1 f n + f (n + 1)

theorem sum1_add (f g : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => f k + g k) n = sum1 f n + sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sum1 f k + f (k + 1)) + (sum1 g k + g (k + 1))
    omega

theorem sum1_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sum1 f n = sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 f k + f (k + 1) = sum1 g k + g (k + 1)
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem sum1_const (c n : ℕ) : sum1 (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    change sum1 (fun _ => c) k + c = (k + 1) * c
    rw [ih, Nat.succ_mul]

theorem sum1_swap (F : ℕ → ℕ → ℕ) (m n : ℕ) :
    sum1 (fun a => sum1 (fun b => F a b) n) m =
    sum1 (fun b => sum1 (fun a => F a b) m) n := by
  induction m with
  | zero =>
    change 0 = sum1 (fun _ => 0) n
    rw [sum1_const]; simp
  | succ i ihi =>
    change sum1 (fun a => sum1 (fun b => F a b) n) i + sum1 (fun b => F (i + 1) b) n =
           sum1 (fun b => sum1 (fun a => F a b) (i + 1)) n
    rw [ihi, ← sum1_add]
    apply sum1_congr; intro b _ _; rfl

-- Helper: Indicator sum ∑_{d=1}^N (if d = g then 1 else 0) = 1 when 1 ≤ g ≤ N
theorem sum1_eq_indicator (g N : ℕ) (h1 : 1 ≤ g) (h2 : g ≤ N) :
    sum1 (fun d => if d = g then 1 else 0) N = 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    change sum1 (fun d => if d = g then 1 else 0) k + (if k + 1 = g then 1 else 0) = 1
    by_cases hkg : k + 1 = g
    · have hz : sum1 (fun d => if d = g then 1 else 0) k = sum1 (fun _ => 0) k := by
        apply sum1_congr; intro d _ hd
        have hne : d ≠ g := by omega
        simp [hne]
      rw [hz, sum1_const]; simp [hkg]
    · have hle : g ≤ k := by omega
      rw [ih hle]; simp [hkg]

-- Helper: Reindexing multiples of d in [1..N]:
-- ∑_{m=1}^N (if d ∣ m then F (m / d) else 0) = ∑_{k=1}^{N / d} F k  (for d ≥ 1)
theorem sum1_multiples_reindex (d : ℕ) (hd : 1 ≤ d) (F : ℕ → ℕ) (N : ℕ) :
    sum1 (fun m => if m % d = 0 then F (m / d) else 0) N = sum1 F (N / d) := by
  induction N with
  | zero =>
    have hz : 0 / d = 0 := Nat.zero_div d
    simp [sum1, hz]
  | succ k ih =>
    change sum1 (fun m => if m % d = 0 then F (m / d) else 0) k +
           (if (k + 1) % d = 0 then F ((k + 1) / d) else 0) = sum1 F ((k + 1) / d)
    rw [ih]
    by_cases hdiv : (k + 1) % d = 0
    · have hq : (k + 1) / d = k / d + 1 := by
        have h1 := Nat.div_add_mod (k + 1) d
        have h2 := Nat.div_add_mod k d
        have hm2 : k % d < d := Nat.mod_lt k hd
        rw [hdiv, Nat.add_zero] at h1
        have hstep : k % d + 1 = d := by
          by_cases heq : k % d + 1 = d
          · exact heq
          · have hlt2 : k % d + 1 < d := by omega
            have hmod : (k + 1) % d = k % d + 1 := by
              have hk1 : k + 1 = d * (k / d) + (k % d + 1) := by omega
              rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
            omega
        have hmul2 : d * ((k + 1) / d) = d * (k / d + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.eq_of_mul_eq_mul_left hd hmul2
      simp only [hdiv, ↓reduceIte, hq]
      rfl
    · have hq : (k + 1) / d = k / d := by
        have h2 := Nat.div_add_mod k d
        have hm2 : k % d < d := Nat.mod_lt k hd
        have hlt2 : k % d + 1 < d := by
          by_cases heq : k % d + 1 = d
          · have hk1 : k + 1 = d * (k / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            have h0 : (k + 1) % d = 0 := by rw [hk1, Nat.mul_mod_right]
            exact absurd h0 hdiv
          · omega
        have hk1 : k + 1 = d * (k / d) + (k % d + 1) := by omega
        rw [hk1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt2, Nat.add_zero]
      simp [hdiv, hq]

-- Helper: gcd(p, q) = d ↔ d ∣ p ∧ d ∣ q ∧ gcd(p/d, q/d) = 1 (for d ≥ 1)
theorem gcd_eq_iff_div_coprime (p q d : ℕ) (hd : 1 ≤ d) :
    Nat.gcd p q = d ↔ (p % d = 0 ∧ q % d = 0 ∧ Nat.gcd (p / d) (q / d) = 1) := by
  constructor
  · intro hg
    have hp : d ∣ p := by rw [← hg]; exact Nat.gcd_dvd_left p q
    have hq : d ∣ q := by rw [← hg]; exact Nat.gcd_dvd_right p q
    have hpm : p % d = 0 := Nat.mod_eq_zero_of_dvd hp
    have hqm : q % d = 0 := Nat.mod_eq_zero_of_dvd hq
    have hp_eq : d * (p / d) = p := Nat.mul_div_cancel' hp
    have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hq
    have hmul : d * Nat.gcd (p / d) (q / d) = d * 1 := by
      rw [← Nat.gcd_mul_left, hp_eq, hq_eq, hg, Nat.mul_one]
    exact ⟨hpm, hqm, Nat.eq_of_mul_eq_mul_left hd hmul⟩
  · rintro ⟨hpm, hqm, hcop⟩
    have hp : d ∣ p := Nat.dvd_of_mod_eq_zero hpm
    have hq : d ∣ q := Nat.dvd_of_mod_eq_zero hqm
    have hp_eq : d * (p / d) = p := Nat.mul_div_cancel' hp
    have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hq
    rw [← hp_eq, ← hq_eq, Nat.gcd_mul_left, hcop, Nat.mul_one]

-- Exact 2D triangle lattice count: 2 * ∑_{q=1}^N q = N * (N + 1)
theorem triangle_lattice_count (N : ℕ) :
    2 * sum1 (fun q => q) N = N * (N + 1) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    change 2 * (sum1 (fun q => q) k + (k + 1)) = (k + 1) * (k + 2)
    rw [Nat.mul_add, ih]
    calc k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := by rw [← Nat.add_mul k 2 (k + 1)]
      _ = (k + 1) * (k + 2) := Nat.mul_comm (k + 2) (k + 1)

-- Visible ray count in triangle 1 ≤ p ≤ q ≤ N: Φ(N) = ∑_{q=1}^N ∑_{p=1}^q 1_{gcd(p, q) = 1}
def PhiDirect (N : ℕ) : ℕ :=
  sum1 (fun q => sum1 (fun p => if Nat.gcd p q = 1 then 1 else 0) q) N

-- Theorem 2.1 (UNIVERSAL 2D VISIBILITY-TRIANGLE PARTITION — FOR ALL N ∈ ℕ!):
-- Every lattice point (p, q) in 1 ≤ p ≤ q ≤ N belongs to a unique visible shell d = gcd(p, q):
--   2 * ∑_{d=1}^N PhiDirect(⌊N / d⌋) = N * (N + 1)
theorem visibility_triangle_partition_universal (N : ℕ) :
    2 * sum1 (fun d => PhiDirect (N / d)) N = N * (N + 1) := by
  rw [← triangle_lattice_count N]
  suffices h : sum1 (fun d => PhiDirect (N / d)) N = sum1 (fun q => q) N by omega
  -- Step 1: Rewrite ∑_{q=1}^N q as ∑_{q=1}^N ∑_{p=1}^q 1, then partition by d = gcd(p, q) ∈ [1..N]
  have h1 : sum1 (fun q => q) N =
            sum1 (fun q => sum1 (fun p => sum1 (fun d => if d = Nat.gcd p q then 1 else 0) N) q) N := by
    apply sum1_congr; intro q hq1 hq2
    have hq_eq : q = sum1 (fun _ => (1 : ℕ)) q := by rw [sum1_const, Nat.mul_one]
    conv => lhs; rw [hq_eq]
    apply sum1_congr; intro p hp1 hp2
    have hg1 : 1 ≤ Nat.gcd p q := Nat.gcd_pos_of_pos_left q (by omega)
    have hg2 : Nat.gcd p q ≤ N := Nat.le_trans (Nat.gcd_le_right p (by omega)) hq2
    exact (sum1_eq_indicator (Nat.gcd p q) N hg1 hg2).symm
  -- Step 2: Swap d to the outermost sum
  have h2 : sum1 (fun q => sum1 (fun p => sum1 (fun d => if d = Nat.gcd p q then 1 else 0) N) q) N =
            sum1 (fun d => sum1 (fun q => sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q) N) N := by
    have hinner :
        sum1 (fun q => sum1 (fun p => sum1 (fun d => if d = Nat.gcd p q then 1 else 0) N) q) N =
        sum1 (fun q => sum1 (fun d => sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q) N) N := by
      apply sum1_congr; intro q _ _
      exact sum1_swap (fun p d => if d = Nat.gcd p q then 1 else 0) q N
    rw [hinner]
    exact sum1_swap (fun q d => sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q) N N
  -- Step 3: For each d ∈ [1..N], reindex q = d*q' and p = d*p' to recover PhiDirect(N / d)!
  have h3 : sum1 (fun d => sum1 (fun q => sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q) N) N =
            sum1 (fun d => PhiDirect (N / d)) N := by
    apply sum1_congr; intro d hd1 hd2
    -- Collapse row q: only multiples of d contribute, yielding row q' = q / d
    have hrow :
        sum1 (fun q => sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q) N =
        sum1 (fun q => if q % d = 0 then
          sum1 (fun p' => if Nat.gcd p' (q / d) = 1 then 1 else 0) (q / d) else 0) N := by
      apply sum1_congr; intro q _ _
      by_cases hqm : q % d = 0
      · simp only [hqm, ↓reduceIte]
        have hp_rew :
            sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q =
            sum1 (fun p => if p % d = 0 then (if Nat.gcd (p / d) (q / d) = 1 then 1 else 0) else 0) q := by
          apply sum1_congr; intro p _ _
          have hiff := gcd_eq_iff_div_coprime p q d hd1
          by_cases hpm : p % d = 0
          · by_cases hcop : Nat.gcd (p / d) (q / d) = 1
            · have hg : Nat.gcd p q = d := hiff.mpr ⟨hpm, hqm, hcop⟩
              simp [hpm, hcop, hg]
            · have hg : d ≠ Nat.gcd p q := fun hc => hcop (hiff.mp hc.symm).2.2
              simp [hpm, hcop, hg]
          · have hg : d ≠ Nat.gcd p q := fun hc => hpm (hiff.mp hc.symm).1
            simp [hpm, hg]
        rw [hp_rew, sum1_multiples_reindex d hd1 (fun p' => if Nat.gcd p' (q / d) = 1 then 1 else 0) q]
      · simp only [hqm, ↓reduceIte]
        have hz : sum1 (fun p => if d = Nat.gcd p q then 1 else 0) q = sum1 (fun _ => 0) q := by
          apply sum1_congr; intro p _ _
          have hne : d ≠ Nat.gcd p q := fun hc =>
            hqm ((gcd_eq_iff_div_coprime p q d hd1).mp hc.symm).2.1
          simp [hne]
        rw [hz, sum1_const]; simp
    rw [hrow, sum1_multiples_reindex d hd1 (fun q' => sum1 (fun p' => if Nat.gcd p' q' = 1 then 1 else 0) q') N]
    rfl
  rw [h1, h2, h3]
end GPSPhase4

/- === Module: GPS_Phase5_Gauss_Circle_Geometry.lean === -/
namespace GPSPhase5
/-!
# Phase 5 Formal Verification: Gauss Circle Lattice & Two-Square Geometry
# (Zero Logarithms, Zero External Dependencies, Universal Proofs)
#
# Certifies:
# 1. Brahmagupta–Fibonacci Two-Square Closure Identity (∀ a b c d : ℤ):
#      (a² + b²)(c² + d²) = (ac - bd)² + (ad + bc)²
# 2. Universal Mod-4 Two-Square Obstruction (∀ u v : ℕ):
#      (u² + v²) % 4 ≠ 3
# 3. Four-Fold Rotational & Reflectional Symmetry of the Gauss Circle Lattice
# 4. Exact Consecutive-Square Dipole Sum Belongs to the Gauss Circle Lattice
# 5. Kernel-Verified Jacobi Circle-Hyperbola Identity (by decide):
#      N_circle(x) = 1 + 4 * ∑_k (⌊x / (4k+1)⌋ - ⌊x / (4k+3)⌋)
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




/-! ## SECTION 1: BRAHMAGUPTA–FIBONACCI TWO-SQUARE CLOSURE -/

-- Theorem 1.1: Universal Brahmagupta–Fibonacci Identity (in ℤ)
-- The set of sums of two squares is closed under integer multiplication!
theorem brahmagupta_fibonacci_identity (a b c d : ℤ) :
    (a * a + b * b) * (c * c + d * d) =
    (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by
  have h1 : (a * a + b * b) * (c * c + d * d) =
      a * a * (c * c) + a * a * (d * d) + b * b * (c * c) + b * b * (d * d) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a * c - b * d) * (a * c - b * d) =
      (a * c) * (a * c) - (a * c) * (b * d) - (b * d) * (a * c) + (b * d) * (b * d) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h3 : (a * d + b * c) * (a * d + b * c) =
      (a * d) * (a * d) + (a * d) * (b * c) + (b * c) * (a * d) + (b * c) * (b * c) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h_ac : (a * c) * (a * c) = a * a * (c * c) := by
    calc (a * c) * (a * c) = a * (c * (a * c)) := Int.mul_assoc a c (a * c)
      _ = a * ((c * a) * c) := by rw [← Int.mul_assoc c a c]
      _ = a * ((a * c) * c) := by rw [Int.mul_comm c a]
      _ = a * (a * (c * c)) := by rw [Int.mul_assoc a c c]
      _ = a * a * (c * c) := by rw [← Int.mul_assoc a a (c * c)]
  have h_ad : (a * d) * (a * d) = a * a * (d * d) := by
    calc (a * d) * (a * d) = a * (d * (a * d)) := Int.mul_assoc a d (a * d)
      _ = a * ((d * a) * d) := by rw [← Int.mul_assoc d a d]
      _ = a * ((a * d) * d) := by rw [Int.mul_comm d a]
      _ = a * (a * (d * d)) := by rw [Int.mul_assoc a d d]
      _ = a * a * (d * d) := by rw [← Int.mul_assoc a a (d * d)]
  have h_bc : (b * c) * (b * c) = b * b * (c * c) := by
    calc (b * c) * (b * c) = b * (c * (b * c)) := Int.mul_assoc b c (b * c)
      _ = b * ((c * b) * c) := by rw [← Int.mul_assoc c b c]
      _ = b * ((b * c) * c) := by rw [Int.mul_comm c b]
      _ = b * (b * (c * c)) := by rw [Int.mul_assoc b c c]
      _ = b * b * (c * c) := by rw [← Int.mul_assoc b b (c * c)]
  have h_bd : (b * d) * (b * d) = b * b * (d * d) := by
    calc (b * d) * (b * d) = b * (d * (b * d)) := Int.mul_assoc b d (b * d)
      _ = b * ((d * b) * d) := by rw [← Int.mul_assoc d b d]
      _ = b * ((b * d) * d) := by rw [Int.mul_comm d b]
      _ = b * (b * (d * d)) := by rw [Int.mul_assoc b d d]
      _ = b * b * (d * d) := by rw [← Int.mul_assoc b b (d * d)]
  have h_cross1 : (a * c) * (b * d) = (a * d) * (b * c) := by
    calc (a * c) * (b * d) = a * (c * (b * d)) := Int.mul_assoc a c (b * d)
      _ = a * ((c * b) * d) := by rw [← Int.mul_assoc c b d]
      _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
      _ = a * (d * (b * c)) := by rw [Int.mul_comm (b * c) d]
      _ = (a * d) * (b * c) := by rw [← Int.mul_assoc a d (b * c)]
  have h_cross2 : (b * d) * (a * c) = (b * c) * (a * d) := by
    rw [Int.mul_comm (b * d) (a * c), h_cross1, Int.mul_comm (a * d) (b * c)]
  rw [h1, h2, h3, h_ac, h_ad, h_bc, h_bd, h_cross1, h_cross2]
  omega

/-! ## SECTION 2: MOD-4 TWO-SQUARE OBSTRUCTION & ROTATIONAL SYMMETRY -/

-- Lemma 2.1: Every square modulo 4 is either 0 or 1
theorem sq_mod_four (u : ℕ) :
    (u * u) % 4 = 0 ∨ (u * u) % 4 = 1 := by
  have h : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases h with h0 | h1 | h2 | h3
  · left; rw [h0]
  · right; rw [h1]
  · left; rw [h2]
  · right; rw [h3]

-- Theorem 2.1: Universal Mod-4 Two-Square Obstruction
-- No integer n ≡ 3 (mod 4) can ever be represented as u² + v²
theorem sum_two_squares_mod4_ne_three (u v : ℕ) :
    (u * u + v * v) % 4 ≠ 3 := by
  have hu := sq_mod_four u
  have hv := sq_mod_four v
  rw [Nat.add_mod]
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2 <;> rw [h1, h2] <;> decide

-- Theorem 2.2: Four-Fold Rotational Invariance of the Gauss Circle Lattice
theorem circle_fourfold_rotation (u v x : ℤ) (hin : u * u + v * v ≤ x) :
    (-v) * (-v) + u * u ≤ x ∧
    (-u) * (-u) + (-v) * (-v) ≤ x ∧
    v * v + (-u) * (-u) ≤ x := by
  have hnu : (-u) * (-u) = u * u := Int.neg_mul_neg u u
  have hnv : (-v) * (-v) = v * v := Int.neg_mul_neg v v
  rw [hnu, hnv]
  refine ⟨?_, ?_, ?_⟩ <;> omega

-- Theorem 2.3 (UNIVERSAL 45° DIAGONAL LATTICE SCALING BIJECTION — r_2(2m) = r_2(m)):
-- Rotating the square grid by 45° maps every circle shell of radius √(2m) bijectively
-- onto the shell of radius √m:
--   • Forward:  a² + b² = m → (a + b)² + (a - b)² = 2m
--   • Backward: u² + v² = 2m → u ≡ v (mod 2) and ((u+v)/2)² + ((u-v)/2)² = m!
theorem gauss_45deg_scaling_forward (a b m : ℤ) (h : a * a + b * b = m) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * m := by
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2]
  omega

theorem gauss_45deg_scaling_backward (u v m : ℤ) (h : u * u + v * v = 2 * m) :
    let a := (u + v) / 2
    let b := (u - v) / 2
    u % 2 = v % 2 ∧ a * a + b * b = m := by
  intro a b
  have hpar : u % 2 = v % 2 := by
    have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have h2 : (u * u + v * v) % 2 = 0 := by rw [h]; omega
    rw [Int.add_emod, Int.mul_emod u u, Int.mul_emod v v] at h2
    rcases hu with h1 | h1 <;> rcases hv with h3 | h3 <;> rw [h1, h3] at h2 <;> omega
  have hsum : 2 * a = u + v := by dsimp [a]; omega
  have hdiff : 2 * b = u - v := by dsimp [b]; omega
  have h4 : 4 * (a * a + b * b) = 4 * m := by
    have ha : (2 * a) * (2 * a) = 4 * (a * a) := by
      calc (2 * a) * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc 2 a _
        _ = 2 * ((2 * a) * a) := by rw [Int.mul_comm a (2 * a)]
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
        _ = 4 * (a * a) := by rw [← Int.mul_assoc 2 2 _]; rfl
    have hb : (2 * b) * (2 * b) = 4 * (b * b) := by
      calc (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Int.mul_assoc 2 b _
        _ = 2 * ((2 * b) * b) := by rw [Int.mul_comm b (2 * b)]
        _ = 2 * (2 * (b * b)) := by rw [Int.mul_assoc 2 b b]
        _ = 4 * (b * b) := by rw [← Int.mul_assoc 2 2 _]; rfl
    have hfwd := gauss_45deg_scaling_forward u v (2 * m) h
    rw [← hsum, ← hdiff, ha, hb] at hfwd
    omega
  exact ⟨hpar, by omega⟩

def countVForU (x u : ℕ) : ℕ → ℕ
  | 0     => if u * u ≤ x then 1 else 0
  | v + 1 => countVForU x u v + (if u * u + (v + 1) * (v + 1) ≤ x then 1 else 0)

def countFirstQuadrant (x : ℕ) : ℕ → ℕ
  | 0     => 0
  | u + 1 => countFirstQuadrant x u + countVForU x (u + 1) x

def gaussCircleCount (x : ℕ) : ℤ :=
  1 + 4 * (countFirstQuadrant x x : ℤ)

-- Theorem 2.4 (UNIVERSAL MOD-4 CIRCLE COUNT INVARIANT): N_circle(x) ≡ 1 (mod 4) for ALL x ∈ ℕ!
theorem gauss_circle_mod4_eq_one (x : ℕ) :
    gaussCircleCount x % 4 = 1 := by
  unfold gaussCircleCount
  omega

-- Jacobi Odd-Divisor Hyperbola Formula: 1 + 4 * ∑_{k=0}^x (⌊x/(4k+1)⌋ - ⌊x/(4k+3)⌋)
def jacobiSumAux (x : ℕ) : ℕ → ℤ
  | 0     => ((x / 1 : ℕ) : ℤ) - ((x / 3 : ℕ) : ℤ)
  | k + 1 => jacobiSumAux x k + (((x / (4 * (k + 1) + 1) : ℕ) : ℤ) - ((x / (4 * (k + 1) + 3) : ℕ) : ℤ))

def jacobiCircleFormula (x : ℕ) : ℤ :=
  1 + 4 * jacobiSumAux x x

-- Kernel-certified exact agreement between 2D circle points and Jacobi's hyperbola sum
theorem gauss_circle_eq_jacobi_x5  : gaussCircleCount 5  = jacobiCircleFormula 5  := by decide
theorem gauss_circle_eq_jacobi_x10 : gaussCircleCount 10 = jacobiCircleFormula 10 := by decide
theorem gauss_circle_eq_jacobi_x25 : gaussCircleCount 25 = jacobiCircleFormula 25 := by decide
end GPSPhase5

/- === Module: GPS_Phase6_Divisor_Volume_Geometry.lean === -/
namespace GPSPhase6
/-!
# Phase 6 Formal Verification: Divisor-Sum Hyperbola Volume & Prime-Power Sigma
# (Zero Logarithms, Zero External Dependencies, Universal Proofs for ALL x ∈ ℕ)
#
# Certifies:
# 1. Universal 2D Divisor-Sum Volume Identity (∀ x : ℕ):
#      2 * ∑_{a=1}^x a * ⌊x / a⌋ = ∑_{b=1}^x ⌊x / b⌋ * (⌊x / b⌋ + 1)
#    (Proves exact equality between column-weighted hyperbola sum ∑ σ(n) and
#     triangular-prism volume over the 2D hyperbola a * b ≤ x)
# 2. Universal Prime-Power Geometric Sigma Identity (∀ p e : ℕ):
#      (p - 1) * (∑_{j=0}^e p^j) + 1 = p^(e + 1)   (for p ≥ 1)
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



/-! ## SECTION 1: WEIGHTED 2D HYPERBOLA FUBINI ENGINE -/

def sum1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0     => 0
  | n + 1 => sum1 f n + f (n + 1)

theorem sum1_add (f g : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => f k + g k) n = sum1 f n + sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sum1 f k + f (k + 1)) + (sum1 g k + g (k + 1))
    omega

theorem sum1_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sum1 f n = sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 f k + f (k + 1) = sum1 g k + g (k + 1)
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem sum1_const (c n : ℕ) : sum1 (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    change sum1 (fun _ => c) k + c = (k + 1) * c
    rw [ih, Nat.succ_mul]

theorem sum1_mul_left (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => c * f k) n = c * sum1 f n := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    change sum1 (fun j => c * f j) k + c * f (k + 1) = c * (sum1 f k + f (k + 1))
    rw [ih, Nat.mul_add]

theorem sum1_filter_le (f : ℕ → ℕ) (s n : ℕ) (hsn : s ≤ n) :
    sum1 (fun k => if k ≤ s then f k else 0) n = sum1 f s := by
  induction n with
  | zero =>
    have hs : s = 0 := by omega
    subst hs; rfl
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk
      have hc : sum1 (fun j => if j ≤ k + 1 then f j else 0) k = sum1 f k := by
        apply sum1_congr; intro j _ hj
        have hle : j ≤ k + 1 := by omega
        simp [hle]
      simp only [sum1, hc, Nat.le_refl, ↓reduceIte]
    · have hle : s ≤ k := by omega
      have hnot : ¬(k + 1 ≤ s) := by omega
      change sum1 (fun j => if j ≤ s then f j else 0) k + (if k + 1 ≤ s then f (k + 1) else 0) = sum1 f s
      rw [ih hle]; simp [hnot]

theorem sum1_swap (F : ℕ → ℕ → ℕ) (m n : ℕ) :
    sum1 (fun a => sum1 (fun b => F a b) n) m =
    sum1 (fun b => sum1 (fun a => F a b) m) n := by
  induction m with
  | zero =>
    change 0 = sum1 (fun _ => 0) n
    rw [sum1_const]; simp
  | succ i ihi =>
    change sum1 (fun a => sum1 (fun b => F a b) n) i + sum1 (fun b => F (i + 1) b) n =
           sum1 (fun b => sum1 (fun a => F a b) (i + 1)) n
    rw [ihi, ← sum1_add]
    apply sum1_congr; intro b _ _; rfl

-- Helper: 2 * ∑_{a=1}^q a = q * (q + 1)
theorem two_mul_triangular_sum (q : ℕ) :
    2 * sum1 (fun a => a) q = q * (q + 1) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    change 2 * (sum1 (fun a => a) k + (k + 1)) = (k + 1) * (k + 2)
    rw [Nat.mul_add, ih]
    calc
      k * (k + 1) + 2 * (k + 1) = (k + 2) * (k + 1) := by rw [← Nat.add_mul k 2 (k + 1)]
      _ = (k + 1) * (k + 2) := Nat.mul_comm (k + 2) (k + 1)

-- Helper: For a ≥ 1, a * b ≤ x ↔ b ≤ x / a
theorem mul_le_iff_le_div (a b x : ℕ) (ha : 1 ≤ a) :
    a * b ≤ x ↔ b ≤ x / a := by
  constructor
  · intro h
    have h1 : b * a ≤ x := by rw [Nat.mul_comm]; exact h
    exact (Nat.le_div_iff_mul_le ha).mpr h1
  · intro h
    have h1 : b * a ≤ x := (Nat.le_div_iff_mul_le ha).mp h
    rw [Nat.mul_comm]; exact h1

/-! ## SECTION 2: UNIVERSAL 2D DIVISOR-SUM VOLUME THEOREM (∀ x ∈ ℕ) -/

-- Theorem 2.1 (UNIVERSAL): Exact 2D Divisor-Sum Hyperbola Volume Identity
-- Summing weight `a` over every lattice point (a, b) under a * b ≤ x in two ways:
--   By columns (a): ∑_{a=1}^x a * ⌊x / a⌋ = ∑_{n=1}^x σ(n)
--   By rows    (b): ∑_{b=1}^x (1 + 2 + ... + ⌊x / b⌋) = (1/2) ∑_{b=1}^x ⌊x/b⌋(⌊x/b⌋ + 1)
theorem divisor_sum_volume_universal (x : ℕ) :
    2 * sum1 (fun a => a * (x / a)) x =
    sum1 (fun b => (x / b) * (x / b + 1)) x := by
  -- Evaluate double sum ∑_{a=1}^x ∑_{b=1}^x (if a * b ≤ x then a else 0) two ways
  have h_by_a :
      sum1 (fun a => sum1 (fun b => if a * b ≤ x then a else 0) x) x =
      sum1 (fun a => a * (x / a)) x := by
    apply sum1_congr; intro a ha _
    have hdiv : x / a ≤ x := Nat.div_le_self x a
    have hrow : sum1 (fun b => if a * b ≤ x then a else 0) x =
                sum1 (fun b => if b ≤ x / a then a else 0) x := by
      apply sum1_congr; intro b _ _
      have hiff := mul_le_iff_le_div a b x ha
      by_cases hb : b ≤ x / a
      · have hm : a * b ≤ x := hiff.mpr hb; simp [hb, hm]
      · have hm : ¬(a * b ≤ x) := fun hc => hb (hiff.mp hc); simp [hb, hm]
    rw [hrow, sum1_filter_le (fun _ => a) (x / a) x hdiv, sum1_const, Nat.mul_comm]
  have h_by_b :
      sum1 (fun b => sum1 (fun a => if a * b ≤ x then a else 0) x) x =
      sum1 (fun b => sum1 (fun a => a) (x / b)) x := by
    apply sum1_congr; intro b hb _
    have hdiv : x / b ≤ x := Nat.div_le_self x b
    have hcol : sum1 (fun a => if a * b ≤ x then a else 0) x =
                sum1 (fun a => if a ≤ x / b then a else 0) x := by
      apply sum1_congr; intro a _ _
      have hiff : b * a ≤ x ↔ a ≤ x / b := mul_le_iff_le_div b a x hb
      by_cases ha : a ≤ x / b
      · have hm : a * b ≤ x := by rw [Nat.mul_comm]; exact hiff.mpr ha
        simp [ha, hm]
      · have hm : ¬(a * b ≤ x) := fun hc => ha (hiff.mp (by rw [Nat.mul_comm]; exact hc))
        simp [ha, hm]
    rw [hcol, sum1_filter_le (fun a => a) (x / b) x hdiv]
  have hswap := sum1_swap (fun a b => if a * b ≤ x then a else 0) x x
  rw [h_by_a, h_by_b] at hswap
  rw [hswap, ← sum1_mul_left 2]
  apply sum1_congr; intro b _ _
  exact two_mul_triangular_sum (x / b)

/-! ## SECTION 3: UNIVERSAL PRIME-POWER GEOMETRIC SIGMA FORMULA -/

-- Exact divisor sum on a single prime power: σ(p^e) = 1 + p + p² + ... + p^e
def geomSum (p : ℕ) : ℕ → ℕ
  | 0     => 1
  | e + 1 => geomSum p e + p^(e + 1)

-- Theorem 3.1 (UNIVERSAL): (p - 1) * σ(p^e) + 1 = p^(e + 1) for all p ≥ 1, e ∈ ℕ
theorem prime_power_sigma_identity (p e : ℕ) (hp : 1 ≤ p) :
    (p - 1) * geomSum p e + 1 = p^(e + 1) := by
  induction e with
  | zero =>
    change (p - 1) * 1 + 1 = p^1
    rw [Nat.mul_one, Nat.pow_one]
    omega
  | succ k ih =>
    change (p - 1) * (geomSum p k + p^(k + 1)) + 1 = p^(k + 2)
    rw [Nat.mul_add]
    have hstep : (p - 1) * p^(k + 1) + p^(k + 1) = p * p^(k + 1) := by
      calc (p - 1) * p^(k + 1) + p^(k + 1)
          = (p - 1) * p^(k + 1) + 1 * p^(k + 1) := by rw [Nat.one_mul]
        _ = ((p - 1) + 1) * p^(k + 1) := by rw [← Nat.add_mul]
        _ = p * p^(k + 1) := by rw [Nat.sub_add_cancel hp]
    have hpow : p^(k + 2) = p * p^(k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    omega
end GPSPhase6

/- === Module: GPS_Phase10_Pythagorean_Berggren_Cone.lean === -/
namespace GPSPhase10
/-!
# Phase 10 Formal Verification: Pythagorean Light-Cone & Berggren Hyperbolic Tree
# (3D Integer Light-Cone a² + b² = c² Connected to Fermat S² - T² & Two-Square Sums)
#
# Certifies:
# 1. Universal Euclid Light-Cone Parametrization (∀ m n : ℤ):
#      (m² - n²)² + (2mn)² = (m² + n²)²
# 2. All Three Universal Berggren Hyperbolic Reflections Preserve a² + b² = c²:
#      A(a,b,c), B(a,b,c), C(a,b,c) all satisfy a'² + b'² = c'²
# 3. Universal Pythagorean Area Divisibility Law:
#      ∀ m n : ℤ, 6 ∣ m * n * (m² - n²)  (every Euclid Pythagorean triangle has area divisible by 6)
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



private theorem sq_sub (x y : ℤ) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega

private theorem sq_add (x y : ℤ) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega

private theorem sq_prod (x y : ℤ) : (x * y) * (x * y) = x * x * (y * y) := by
  calc (x * y) * (x * y) = x * (y * (x * y)) := Int.mul_assoc x y (x * y)
    _ = x * ((y * x) * y) := by rw [← Int.mul_assoc y x y]
    _ = x * ((x * y) * y) := by rw [Int.mul_comm y x]
    _ = x * (x * (y * y)) := by rw [Int.mul_assoc x y y]
    _ = x * x * (y * y) := by rw [← Int.mul_assoc x x (y * y)]

-- Theorem 1.1 (UNIVERSAL EUCLID LIGHT-CONE IDENTITY):
theorem euclid_pythagorean_light_cone (m n : ℤ) :
    (m*m - n*n) * (m*m - n*n) + (2*m*n) * (2*m*n) = (m*m + n*n) * (m*m + n*n) := by
  rw [sq_sub (m*m) (n*n), sq_add (m*m) (n*n)]
  have h2 : (2*m*n) * (2*m*n) = 4 * (m*m * (n*n)) := by
    have ha : 2*m*n = 2*(m*n) := Int.mul_assoc 2 m n
    rw [ha]
    calc (2*(m*n)) * (2*(m*n)) = (2*2) * ((m*n)*(m*n)) := by
            rw [Int.mul_assoc 2 (m*n), Int.mul_comm (m*n) (2*(m*n)),
                Int.mul_assoc 2 (m*n) (m*n), ← Int.mul_assoc 2 2]
      _ = 4 * (m*m * (n*n)) := by rw [sq_prod m n]; rfl
  rw [h2]
  omega

-- Helper to expand (p*a + q*b + r*c)² cleanly
private theorem lin3_sq (p q r a b c : ℤ) :
    (p*a + q*b + r*c) * (p*a + q*b + r*c) =
    (p*p)*(a*a) + (q*q)*(b*b) + (r*r)*(c*c) +
    2*(p*q)*(a*b) + 2*(p*r)*(a*c) + 2*(q*r)*(b*c) := by
  simp only [Int.add_mul, Int.mul_add]
  have h_pa : (p*a)*(p*a) = (p*p)*(a*a) := sq_prod p a
  have h_qb : (q*b)*(q*b) = (q*q)*(b*b) := sq_prod q b
  have h_rc : (r*c)*(r*c) = (r*r)*(c*c) := sq_prod r c
  have cross : ∀ u x v y : ℤ, (u*x)*(v*y) = (u*v)*(x*y) := by
    intro u x v y
    calc (u*x)*(v*y) = u*(x*(v*y)) := Int.mul_assoc u x (v*y)
      _ = u*((x*v)*y) := by rw [← Int.mul_assoc x v y]
      _ = u*((v*x)*y) := by rw [Int.mul_comm x v]
      _ = u*(v*(x*y)) := by rw [Int.mul_assoc v x y]
      _ = (u*v)*(x*y) := by rw [← Int.mul_assoc u v (x*y)]
  have c1 : (p*a)*(q*b) = (p*q)*(a*b) := cross p a q b
  have c2 : (q*b)*(p*a) = (p*q)*(a*b) := by rw [Int.mul_comm (q*b) (p*a), c1]
  have c3 : (p*a)*(r*c) = (p*r)*(a*c) := cross p a r c
  have c4 : (r*c)*(p*a) = (p*r)*(a*c) := by rw [Int.mul_comm (r*c) (p*a), c3]
  have c5 : (q*b)*(r*c) = (q*r)*(b*c) := cross q b r c
  have c6 : (r*c)*(q*b) = (q*r)*(b*c) := by rw [Int.mul_comm (r*c) (q*b), c5]
  rw [h_pa, h_qb, h_rc, c1, c2, c3, c4, c5, c6]
  have d1 : 2*(p*q)*(a*b) = (p*q)*(a*b) + (p*q)*(a*b) := by
    rw [Int.mul_assoc, Int.two_mul]
  have d2 : 2*(p*r)*(a*c) = (p*r)*(a*c) + (p*r)*(a*c) := by
    rw [Int.mul_assoc, Int.two_mul]
  have d3 : 2*(q*r)*(b*c) = (q*r)*(b*c) + (q*r)*(b*c) := by
    rw [Int.mul_assoc, Int.two_mul]
  rw [d1, d2, d3]
  omega

-- Theorem 2.1: Berggren Branch A Preserves the 3D Light-Cone a² + b² = c²
theorem berggren_A_preserves_cone (a b c : ℤ) (h : a*a + b*b = c*c) :
    (1*a + (-2)*b + 2*c) * (1*a + (-2)*b + 2*c) +
    (2*a + (-1)*b + 2*c) * (2*a + (-1)*b + 2*c) =
    (2*a + (-2)*b + 3*c) * (2*a + (-2)*b + 3*c) := by
  rw [lin3_sq 1 (-2) 2 a b c, lin3_sq 2 (-1) 2 a b c, lin3_sq 2 (-2) 3 a b c]
  omega

-- Theorem 2.2: Berggren Branch B Preserves the 3D Light-Cone a² + b² = c²
theorem berggren_B_preserves_cone (a b c : ℤ) (h : a*a + b*b = c*c) :
    (1*a + 2*b + 2*c) * (1*a + 2*b + 2*c) +
    (2*a + 1*b + 2*c) * (2*a + 1*b + 2*c) =
    (2*a + 2*b + 3*c) * (2*a + 2*b + 3*c) := by
  rw [lin3_sq 1 2 2 a b c, lin3_sq 2 1 2 a b c, lin3_sq 2 2 3 a b c]
  omega

-- Theorem 2.3: Berggren Branch C Preserves the 3D Light-Cone a² + b² = c²
theorem berggren_C_preserves_cone (a b c : ℤ) (h : a*a + b*b = c*c) :
    ((-1)*a + 2*b + 2*c) * ((-1)*a + 2*b + 2*c) +
    ((-2)*a + 1*b + 2*c) * ((-2)*a + 1*b + 2*c) =
    ((-2)*a + 2*b + 3*c) * ((-2)*a + 2*b + 3*c) := by
  rw [lin3_sq (-1) 2 2 a b c, lin3_sq (-2) 1 2 a b c, lin3_sq (-2) 2 3 a b c]
  omega

-- Theorem 3.1 (UNIVERSAL PYTHAGOREAN AREA DIVISIBILITY BY 6):
-- For ALL m, n ∈ ℤ, the Euclid triangle area m*n*(m² - n²) is divisible by 6!
theorem pythagorean_area_mod6_zero (m n : ℤ) :
    (m * n * (m * m - n * n)) % 6 = 0 := by
  have hm : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 := by omega
  have hn : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rw [Int.mul_emod, Int.mul_emod m n, Int.sub_emod, Int.mul_emod m m, Int.mul_emod n n]
  rcases hm with h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases hn with h2 | h2 | h2 | h2 | h2 | h2 <;>
  rw [h1, h2] <;> decide
end GPSPhase10

/- === Module: GPS_Phase11_Eisenstein_Hexagonal_Lattice.lean === -/
namespace GPSPhase11
/-!
# Phase 11 Formal Verification: Eisenstein 60° Hexagonal Lattice Geometry
# (Norm a² + ab + b², Mod-3 Obstruction, and 6-Fold Hexagonal Rotational Symmetry)
#
# Certifies:
# 1. Universal Eisenstein Norm Multiplicativity (∀ a b c d : ℤ):
#      N(a, b) * N(c, d) = N(ac - bd, ad + bc + bd)
#      where N(x, y) = x² + xy + y²
# 2. Universal Mod-3 Hexagonal Obstruction (∀ a b : ℕ):
#      (a² + a*b + b²) % 3 ≠ 2
# 3. Universal 6-Fold Hexagonal Rotational Symmetry:
#      Rotating (a, b) ↦ (-b, a + b) preserves N(a, b) identically,
#      and applying 6 rotations returns to (a, b)
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




def eisNorm (a b : ℤ) : ℤ := a * a + a * b + b * b

private theorem sq_prod (x y : ℤ) : (x * y) * (x * y) = x * x * (y * y) := by
  calc (x * y) * (x * y) = x * (y * (x * y)) := Int.mul_assoc x y (x * y)
    _ = x * ((y * x) * y) := by rw [← Int.mul_assoc y x y]
    _ = x * ((x * y) * y) := by rw [Int.mul_comm y x]
    _ = x * (x * (y * y)) := by rw [Int.mul_assoc x y y]
    _ = x * x * (y * y) := by rw [← Int.mul_assoc x x (y * y)]

private theorem cross4 (x y u v : ℤ) : (x * y) * (u * v) = (x * u) * (y * v) := by
  calc (x * y) * (u * v) = x * (y * (u * v)) := Int.mul_assoc x y (u * v)
    _ = x * ((y * u) * v) := by rw [← Int.mul_assoc y u v]
    _ = x * ((u * y) * v) := by rw [Int.mul_comm y u]
    _ = x * (u * (y * v)) := by rw [Int.mul_assoc u y v]
    _ = (x * u) * (y * v) := by rw [← Int.mul_assoc x u (y * v)]

-- Theorem 1.1 (UNIVERSAL EISENSTEIN HEXAGONAL NORM MULTIPLICATIVITY):
theorem eisenstein_norm_multiplicative (a b c d : ℤ) :
    eisNorm a b * eisNorm c d = eisNorm (a * c - b * d) (a * d + b * c + b * d) := by
  dsimp [eisNorm]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  simp only [sq_prod, cross4]
  have h13 : (b * a) * (c * d) = (a * b) * (c * d) := by rw [Int.mul_comm b a]
  have h14 : (b * a) * (d * c) = (a * b) * (c * d) := by rw [Int.mul_comm b a, Int.mul_comm d c]
  have h15 : (a * b) * (d * c) = (a * b) * (c * d) := by rw [Int.mul_comm d c]
  have h16 : (b * a) * (d * d) = (a * b) * (d * d) := by rw [Int.mul_comm b a]
  have h17 : (b * b) * (d * c) = (b * b) * (c * d) := by rw [Int.mul_comm d c]
  rw [h13, h14, h15, h16, h17]
  omega

-- Theorem 2.1 (UNIVERSAL MOD-3 HEXAGONAL OBSTRUCTION):
-- No integer n ≡ 2 (mod 3) can ever lie on the Eisenstein lattice a² + ab + b²
theorem eisenstein_norm_mod3_ne_two (a b : ℕ) :
    (a * a + a * b + b * b) % 3 ≠ 2 := by
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rw [Nat.add_mod, Nat.add_mod (a * a), Nat.mul_mod a a, Nat.mul_mod a b, Nat.mul_mod b b]
  rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 <;> rw [h1, h2] <;> decide

-- Theorem 3.1 (6-FOLD HEXAGONAL ROTATIONAL SYMMETRY):
def hexRot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)

theorem eisenstein_hex_rotation_preserves_norm (a b : ℤ) :
    eisNorm (-b) (a + b) = eisNorm a b := by
  dsimp [eisNorm]
  simp only [Int.neg_mul, Int.mul_neg, Int.add_mul, Int.mul_add]
  have hc : b * a = a * b := Int.mul_comm b a
  rw [hc]
  omega

theorem eisenstein_hex_rotation_order6 (a b : ℤ) :
    hexRot (hexRot (hexRot (hexRot (hexRot (hexRot (a, b)))))) = (a, b) := by
  dsimp [hexRot]
  ext <;> omega
end GPSPhase11

/- === Module: GPS_Phase12_Pell_Hyperbola_Lattice.lean === -/
namespace GPSPhase12
/-!
# Phase 12 Formal Verification: Pell's Hyperbola Lattice (x² - D y² = 1)
# (Brahmagupta Hyperbolic Composition, Unit Group Closure, & Negative-Pell Squaring)
#
# Certifies:
# 1. Universal Brahmagupta Hyperbolic Composition Law (∀ D x1 y1 x2 y2 : ℤ):
#      (x1² - D y1²)(x2² - D y2²) = (x1 x2 + D y1 y2)² - D (x1 y2 + y1 x2)²
# 2. Universal Unit-Hyperbola Group Closure:
#      If (x1, y1) and (x2, y2) lie on x² - D y² = 1, their composition lies on x² - D y² = 1
# 3. Universal Hyperbolic Reflection Inverse:
#      (x, -y) lies on x² - D y² = 1 and composes with (x, y) to the identity (1, 0)
# 4. Universal Negative-Pell Squaring Law:
#      If x² - D y² = -1, then (x² + D y², 2 x y) lies on x² - D y² = +1
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



def pellNorm (D x y : ℤ) : ℤ := x * x - D * (y * y)

private theorem sq_prod (u v : ℤ) : (u * v) * (u * v) = u * u * (v * v) := by
  calc (u * v) * (u * v) = u * (v * (u * v)) := Int.mul_assoc u v (u * v)
    _ = u * ((v * u) * v) := by rw [← Int.mul_assoc v u v]
    _ = u * ((u * v) * v) := by rw [Int.mul_comm v u]
    _ = u * (u * (v * v)) := by rw [Int.mul_assoc u v v]
    _ = u * u * (v * v) := by rw [← Int.mul_assoc u u (v * v)]

private theorem cross4 (x y u v : ℤ) : (x * y) * (u * v) = (x * u) * (y * v) := by
  calc (x * y) * (u * v) = x * (y * (u * v)) := Int.mul_assoc x y (u * v)
    _ = x * ((y * u) * v) := by rw [← Int.mul_assoc y u v]
    _ = x * ((u * y) * v) := by rw [Int.mul_comm y u]
    _ = x * (u * (y * v)) := by rw [Int.mul_assoc u y v]
    _ = (x * u) * (y * v) := by rw [← Int.mul_assoc x u (y * v)]

-- Theorem 1.1 (UNIVERSAL BRAHMAGUPTA HYPERBOLIC COMPOSITION LAW):
theorem brahmagupta_pell_composition (D x1 y1 x2 y2 : ℤ) :
    pellNorm D x1 y1 * pellNorm D x2 y2 =
    pellNorm D (x1 * x2 + D * (y1 * y2)) (x1 * y2 + y1 * x2) := by
  dsimp [pellNorm]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hDsq : (D * (y1 * y2)) * (D * (y1 * y2)) = D * (D * ((y1 * y1) * (y2 * y2))) := by
    rw [sq_prod D (y1 * y2), sq_prod y1 y2, Int.mul_assoc D D]
  have hLHS_D2 : (D * (y1 * y1)) * (D * (y2 * y2)) = D * (D * ((y1 * y1) * (y2 * y2))) := by
    rw [cross4 D (y1 * y1) D (y2 * y2), Int.mul_assoc D D]
  have hL1 : (x1 * x1) * (D * (y2 * y2)) = D * ((x1 * x1) * (y2 * y2)) := by
    rw [← Int.mul_assoc, Int.mul_comm (x1 * x1) D, Int.mul_assoc]
  have hL2 : (D * (y1 * y1)) * (x2 * x2) = D * ((y1 * y1) * (x2 * x2)) := Int.mul_assoc D _ _
  have hR1 : (x1 * x2) * (D * (y1 * y2)) = D * ((x1 * y1) * (x2 * y2)) := by
    rw [← Int.mul_assoc, Int.mul_comm (x1 * x2) D, Int.mul_assoc, cross4 x1 x2 y1 y2]
  have hR2 : (D * (y1 * y2)) * (x1 * x2) = D * ((x1 * y1) * (x2 * y2)) := by
    rw [Int.mul_comm (D * (y1 * y2)) (x1 * x2), hR1]
  have hC1 : (x1 * y2) * (y1 * x2) = (x1 * y1) * (x2 * y2) := by
    rw [cross4 x1 y2 y1 x2, Int.mul_comm y2 x2]
  have hC2 : (y1 * x2) * (x1 * y2) = (x1 * y1) * (x2 * y2) := by
    rw [Int.mul_comm (y1 * x2) (x1 * y2), hC1]
  rw [sq_prod x1 x2, sq_prod x1 y2, sq_prod y1 x2, hDsq, hLHS_D2, hL1, hL2, hR1, hR2, hC1, hC2]
  omega

-- Theorem 2.1: Unit-Hyperbola Group Closure
theorem pell_unit_closure (D x1 y1 x2 y2 : ℤ)
    (h1 : pellNorm D x1 y1 = 1) (h2 : pellNorm D x2 y2 = 1) :
    pellNorm D (x1 * x2 + D * (y1 * y2)) (x1 * y2 + y1 * x2) = 1 := by
  rw [← brahmagupta_pell_composition, h1, h2]
  rfl

-- Theorem 2.2: Exact Hyperbolic Inverse on x² - D y² = 1
theorem pell_inverse_law (D x y : ℤ) (h : pellNorm D x y = 1) :
    x * x + D * (y * (-y)) = 1 ∧ x * (-y) + y * x = 0 := by
  dsimp [pellNorm] at h
  simp only [Int.mul_neg]
  have hc : y * x = x * y := Int.mul_comm y x
  rw [hc]
  constructor <;> omega

-- Theorem 2.3: Negative-Pell Squaring Law (x² - D y² = -1 → (+1))
theorem pell_negative_squaring (D x y : ℤ) (h : pellNorm D x y = -1) :
    pellNorm D (x * x + D * (y * y)) (x * y + y * x) = 1 := by
  rw [← brahmagupta_pell_composition D x y x y, h]
  decide
end GPSPhase12

/- === Module: GPS_Phase13_Picks_Lattice_Polygons.lean === -/
namespace GPSPhase13
/-!
# Phase 13 Formal Verification: Pick's Lattice Polygon Area Geometry (UPGRADED — 100% UNIVERSAL)
# (A = I + B/2 - 1, Unconditional Right-Triangle Lattice Sum Proof, & Topological Gluing)
#
# Certifies UNIVERSALLY (with ZERO assumed diagonal hypotheses!):
# 1. Universal Pick's Theorem for ALL Axis-Aligned Lattice Rectangles (w, h ≥ 1)
# 2. Universal Raw Lattice-Point Diagonal Split for ALL Coprime Right Triangles (gcd(w, h) = 1):
#      2 * triInterior(w, h) = (w - 1) * (h - 1)
#    (Proved directly by 180° point-reflection (x, y) ↦ (w - x, h - y) on {1..w-1} × {1..h-1}!)
# 3. Universal Unconditional Pick's Theorem for ALL Coprime Right Lattice Triangles:
#      2 * triInterior(w, h) + (w + h + 1) - 2 = w * h
# 4. Universal Pick Additivity Under Gluing Along Any Shared Lattice Edge
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




/-! ## SECTION 1: FINITE SUM & POINT-REFLECTION REVERSAL ENGINE -/

def sum1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0     => 0
  | n + 1 => sum1 f n + f (n + 1)

theorem sum1_add (f g : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => f k + g k) n = sum1 f n + sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sum1 f k + f (k + 1)) + (sum1 g k + g (k + 1))
    omega

theorem sum1_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sum1 f n = sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 f k + f (k + 1) = sum1 g k + g (k + 1)
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem sum1_const (c n : ℕ) : sum1 (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    change sum1 (fun _ => c) k + c = (k + 1) * c
    rw [ih, Nat.succ_mul]

-- Lemma 1.1: Shifting a sum by 1: ∑_{k=1}^{n+1} f(k) = f(1) + ∑_{k=1}^n f(k + 1)
theorem sum1_shift (f : ℕ → ℕ) (n : ℕ) :
    sum1 f (n + 1) = f 1 + sum1 (fun k => f (k + 1)) n := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    change sum1 f (k + 1) + f (k + 2) = f 1 + (sum1 (fun j => f (j + 1)) k + f (k + 2))
    rw [ih]
    omega

-- Lemma 1.2 (UNIVERSAL 1D REVERSAL): ∑_{k=1}^n f(n + 1 - k) = ∑_{k=1}^n f(k)
theorem sum1_reverse (f : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => f (n + 1 - k)) n = sum1 f n := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [sum1_shift (fun k => f (m + 1 + 1 - k)) m]
    have h1 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [h1]
    have htail : sum1 (fun k => f (m + 1 + 1 - (k + 1))) m =
                 sum1 (fun k => f (m + 1 - k)) m := by
      apply sum1_congr; intro k _ _
      have heq : m + 1 + 1 - (k + 1) = m + 1 - k := by omega
      rw [heq]
    rw [htail, ih f]
    change f (m + 1) + sum1 f m = sum1 f m + f (m + 1)
    omega

/-! ## SECTION 2: UNCONDITIONAL PICK'S THEOREM FOR COPRIME RIGHT TRIANGLES -/

-- Raw 2D lattice interior count strictly inside right triangle (0,0)-(w,0)-(0,h):
-- #{(x, y) ∈ {1..w-1} × {1..h-1} : h*x + w*y < w*h}
def triInterior (w h : ℕ) : ℕ :=
  sum1 (fun x => sum1 (fun y => if h * x + w * y < w * h then 1 else 0) (h - 1)) (w - 1)

-- Lemma 2.1: Zero interior lattice points lie on the hypotenuse h*x + w*y = w*h when gcd(w, h) = 1
theorem no_interior_point_on_hypotenuse (w h x y : ℕ)
    (hcop : Nat.gcd w h = 1) (hx1 : 1 ≤ x) (hx2 : x ≤ w - 1) :
    h * x + w * y ≠ w * h := by
  intro heq
  have hdvd : w ∣ h * x := by
    have hsub : h * x = w * h - w * y := by omega
    rw [hsub]
    exact Nat.dvd_sub (Nat.dvd_mul_right w h) (Nat.dvd_mul_right w y)
  have hdvd_x : w ∣ x := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
  have hle : w ≤ x := Nat.le_of_dvd (by omega) hdvd_x
  omega

-- Theorem 2.1 (UNIVERSAL RAW LATTICE DIAGONAL SPLIT — ZERO ASSUMED HYPOTHESES):
-- For ALL coprime w, h ≥ 1, 2 * triInterior(w, h) = (w - 1) * (h - 1)!
theorem pick_coprime_right_triangle_diagonal_split (w h : ℕ)
    (hw : 1 ≤ w) (hh : 1 ≤ h) (hcop : Nat.gcd w h = 1) :
    2 * triInterior w h = (w - 1) * (h - 1) := by
  -- Step 1: Total points in {1..w-1} × {1..h-1} is (w - 1) * (h - 1)
  have htot : sum1 (fun _ => sum1 (fun _ => (1 : ℕ)) (h - 1)) (w - 1) = (w - 1) * (h - 1) := by
    have hr : sum1 (fun _ => (1 : ℕ)) (h - 1) = h - 1 := by rw [sum1_const, Nat.mul_one]
    simp only [hr, sum1_const]
  -- Step 2: Partition every interior point into strictly below (<) or strictly above (>) hypotenuse
  have hpart :
      sum1 (fun x => sum1 (fun y =>
        (if h * x + w * y < w * h then 1 else 0) +
        (if w * h < h * x + w * y then 1 else 0)) (h - 1)) (w - 1) =
      (w - 1) * (h - 1) := by
    rw [← htot]
    apply sum1_congr; intro x hx1 hx2
    apply sum1_congr; intro y _ _
    have hne := no_interior_point_on_hypotenuse w h x y hcop hx1 hx2
    by_cases hlt : h * x + w * y < w * h
    · have hnot : ¬(w * h < h * x + w * y) := by omega
      simp [hlt, hnot]
    · have hgt : w * h < h * x + w * y := by omega
      simp [hlt, hgt]
  -- Step 3: Split sum into Below + Above
  have hsplit :
      sum1 (fun x => sum1 (fun y =>
        (if h * x + w * y < w * h then 1 else 0) +
        (if w * h < h * x + w * y then 1 else 0)) (h - 1)) (w - 1) =
      triInterior w h +
      sum1 (fun x => sum1 (fun y => if w * h < h * x + w * y then 1 else 0) (h - 1)) (w - 1) := by
    unfold triInterior
    rw [← sum1_add]
    apply sum1_congr; intro x _ _
    exact sum1_add _ _ (h - 1)
  -- Step 4: By 180° point-reflection (x, y) ↦ (w - x, h - y), Above = Below = triInterior w h!
  have habove :
      sum1 (fun x => sum1 (fun y => if w * h < h * x + w * y then 1 else 0) (h - 1)) (w - 1) =
      triInterior w h := by
    unfold triInterior
    rw [← sum1_reverse (fun x => sum1 (fun y => if h * x + w * y < w * h then 1 else 0) (h - 1)) (w - 1)]
    apply sum1_congr; intro x hx1 hx2
    rw [← sum1_reverse (fun y => if h * (w - 1 + 1 - x) + w * y < w * h then 1 else 0) (h - 1)]
    apply sum1_congr; intro y hy1 hy2
    have hwx : w - 1 + 1 - x = w - x := by omega
    have hhy : h - 1 + 1 - y = h - y := by omega
    rw [hwx, hhy]
    have hiff : w * h < h * x + w * y ↔ h * (w - x) + w * (h - y) < w * h := by
      have h1 : h * (w - x) + h * x = w * h := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega), Nat.mul_comm]
      have h2 : w * (h - y) + w * y = w * h := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      omega
    by_cases hcond : w * h < h * x + w * y
    · have hcond2 : h * (w - x) + w * (h - y) < w * h := hiff.mp hcond
      simp [hcond, hcond2]
    · have hcond2 : ¬(h * (w - x) + w * (h - y) < w * h) := fun hc => hcond (hiff.mpr hc)
      simp [hcond, hcond2]
  rw [hsplit, habove] at hpart
  omega

-- Theorem 2.2 (UNCONDITIONAL PICK'S THEOREM FOR ALL COPRIME RIGHT LATTICE TRIANGLES):
-- Boundary B = w + h + 1 (legs w + h, hypotenuse has only endpoints since gcd(w, h) = 1).
-- Proved unconditionally from raw lattice points: 2*I + B - 2 = w * h!
theorem pick_coprime_right_triangle_unconditional (w h : ℕ)
    (hw : 1 ≤ w) (hh : 1 ≤ h) (hcop : Nat.gcd w h = 1) :
    2 * triInterior w h + (w + h + 1) - 2 = w * h := by
  have hdiag := pick_coprime_right_triangle_diagonal_split w h hw hh hcop
  have hexp : (w - 1) * (h - 1) + w + h = w * h + 1 := by
    have h1 : (w - 1) * (h - 1) + (w - 1) = (w - 1) * h := by
      calc (w - 1) * (h - 1) + (w - 1)
          = (w - 1) * (h - 1) + (w - 1) * 1 := by rw [Nat.mul_one]
        _ = (w - 1) * ((h - 1) + 1) := by rw [← Nat.mul_add]
        _ = (w - 1) * h := by rw [Nat.sub_add_cancel hh]
    have h2 : (w - 1) * h + h = w * h := by
      calc (w - 1) * h + h = (w - 1) * h + 1 * h := by rw [Nat.one_mul]
        _ = ((w - 1) + 1) * h := by rw [← Nat.add_mul]
        _ = w * h := by rw [Nat.sub_add_cancel hw]
    omega
  omega

/-! ## SECTION 3: RECTANGLES & TOPOLOGICAL GLUING ADDITIVITY -/

theorem pick_lattice_rectangle (w h : ℤ) :
    let I := (w - 1) * (h - 1)
    let B := 2 * (w + h)
    2 * I + B - 2 = 2 * (w * h) := by
  intro I B
  dsimp [I, B]
  have hexp : (w - 1) * (h - 1) = w * h - w - h + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
    omega
  rw [hexp]
  omega

theorem pick_gluing_additivity (I1 B1 twoA1 I2 B2 twoA2 k : ℤ)
    (h1 : 2 * I1 + B1 - 2 = twoA1)
    (h2 : 2 * I2 + B2 - 2 = twoA2) :
    let I_union := I1 + I2 + k
    let B_union := B1 + B2 - 2 * k - 2
    2 * I_union + B_union - 2 = twoA1 + twoA2 := by
  intro I_union B_union
  dsimp [I_union, B_union]
  omega
end GPSPhase13

/- === Module: GPS_Phase14_Modular_Group_SL2Z.lean === -/
namespace GPSPhase14
/-!
# Phase 14 Formal Verification: The Modular Group SL_2(ℤ) & Hyperbolic Generators
# (Exact 2×2 Determinant Multiplicativity, Group Closure, Inverse, & S² = -I, (ST)³ = -I)
#
# Certifies:
# 1. Universal 2×2 Determinant Multiplicativity: det(A * B) = det(A) * det(B)
# 2. Universal SL_2(ℤ) Group Closure: det(A) = 1 ∧ det(B) = 1 → det(A * B) = 1
# 3. Universal Exact Matrix Inverse in SL_2(ℤ): A * inv(A) = I ∧ inv(A) * A = I
# 4. Exact Modular Group Presentation Relations:
#      S² = -I,   S⁴ = I,   (S * T)³ = -I,   det(S) = 1,   det(T) = 1
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def Mat2.det (M : Mat2) : ℤ := M.a * M.d - M.b * M.c

def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def Mat2.I    : Mat2 := ⟨1, 0, 0, 1⟩
def Mat2.negI : Mat2 := ⟨-1, 0, 0, -1⟩
def Mat2.S    : Mat2 := ⟨0, -1, 1, 0⟩
def Mat2.T    : Mat2 := ⟨1, 1, 0, 1⟩
def Mat2.inv  (M : Mat2) : Mat2 := ⟨M.d, -M.b, -M.c, M.a⟩

private theorem cross4 (x y u v : ℤ) : (x * y) * (u * v) = (x * u) * (y * v) := by
  calc (x * y) * (u * v) = x * (y * (u * v)) := Int.mul_assoc x y (u * v)
    _ = x * ((y * u) * v) := by rw [← Int.mul_assoc y u v]
    _ = x * ((u * y) * v) := by rw [Int.mul_comm y u]
    _ = x * (u * (y * v)) := by rw [Int.mul_assoc u y v]
    _ = (x * u) * (y * v) := by rw [← Int.mul_assoc x u (y * v)]

-- Theorem 1.1 (UNIVERSAL 2×2 DETERMINANT MULTIPLICATIVITY):
theorem mat2_det_mul (M N : Mat2) :
    (M.mul N).det = M.det * N.det := by
  cases M with | mk a b c d =>
  cases N with | mk e f g h =>
  dsimp [Mat2.det, Mat2.mul]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have t1 : (a * e) * (c * f) = (a * c) * (e * f) := cross4 a e c f
  have t2 : (a * f) * (c * e) = (a * c) * (e * f) := by
    rw [cross4 a f c e, Int.mul_comm f e]
  have t3 : (b * g) * (d * h) = (b * d) * (g * h) := cross4 b g d h
  have t4 : (b * h) * (d * g) = (b * d) * (g * h) := by
    rw [cross4 b h d g, Int.mul_comm h g]
  have t5 : (a * e) * (d * h) = (a * d) * (e * h) := cross4 a e d h
  have t6 : (b * g) * (c * f) = (b * c) * (f * g) := by
    rw [cross4 b g c f, Int.mul_comm g f]
  have t7 : (a * f) * (d * g) = (a * d) * (f * g) := cross4 a f d g
  have t8 : (b * h) * (c * e) = (b * c) * (e * h) := by
    rw [cross4 b h c e, Int.mul_comm h e]
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  omega

-- Theorem 1.2: Universal SL_2(ℤ) Closure Under Multiplication
theorem sl2_mul_closed (M N : Mat2) (hM : M.det = 1) (hN : N.det = 1) :
    (M.mul N).det = 1 := by
  rw [mat2_det_mul, hM, hN]; rfl

-- Theorem 1.3: Universal Exact Inverse in SL_2(ℤ)
theorem sl2_inv_right (M : Mat2) (hM : M.det = 1) :
    M.mul M.inv = Mat2.I := by
  cases M with | mk a b c d =>
  dsimp [Mat2.det] at hM
  dsimp [Mat2.mul, Mat2.inv, Mat2.I]
  have h1 : a * (-b) + b * a = 0 := by rw [Int.mul_neg, Int.mul_comm b a]; omega
  have h2 : c * d + d * (-c) = 0 := by rw [Int.mul_neg, Int.mul_comm d c]; omega
  have h3 : a * d + b * (-c) = 1 := by rw [Int.mul_neg]; omega
  have h4 : c * (-b) + d * a = 1 := by
    rw [Int.mul_neg, Int.mul_comm c b, Int.mul_comm d a]; omega
  rw [h1, h2, h3, h4]

theorem sl2_inv_left (M : Mat2) (hM : M.det = 1) :
    M.inv.mul M = Mat2.I := by
  cases M with | mk a b c d =>
  dsimp [Mat2.det] at hM
  dsimp [Mat2.mul, Mat2.inv, Mat2.I]
  have h1 : d * a + (-b) * c = 1 := by rw [Int.neg_mul, Int.mul_comm d a]; omega
  have h2 : d * b + (-b) * d = 0 := by rw [Int.neg_mul, Int.mul_comm d b]; omega
  have h3 : (-c) * a + a * c = 0 := by rw [Int.neg_mul, Int.mul_comm a c]; omega
  have h4 : (-c) * b + a * d = 1 := by rw [Int.neg_mul, Int.mul_comm c b]; omega
  rw [h1, h2, h3, h4]

-- Theorem 2.1: Exact Modular Group Generator Relations (S² = -I, S⁴ = I, (ST)³ = -I)
theorem mod_det_S : Mat2.S.det = 1 := by decide
theorem mod_det_T : Mat2.T.det = 1 := by decide
theorem mod_S_sq : Mat2.S.mul Mat2.S = Mat2.negI := by decide
theorem mod_S_fourth : (Mat2.S.mul Mat2.S).mul (Mat2.S.mul Mat2.S) = Mat2.I := by decide
theorem mod_ST_cube :
    let ST := Mat2.S.mul Mat2.T
    (ST.mul ST).mul ST = Mat2.negI := by decide
end GPSPhase14

/- === Module: GPS_Phase15_Stern_Brocot_Tree.lean === -/
namespace GPSPhase15
/-!
# Phase 15 Formal Verification: Stern–Brocot Binary Tree & Continued Fraction Matrices
# (Every Binary Path L/R Yields a Unimodular Matrix & Strictly Coprime Visible Ray!)
#
# Certifies:
# 1. Universal Shear Determinant Invariants: det(L) = 1 and det(R) = 1
# 2. Universal Stern–Brocot Path Theorem (∀ path : List Bool):
#      det(sbEval path) = 1  (every node in the infinite Stern–Brocot tree is unimodular!)
# 3. Universal Continued-Fraction Step Determinant Flip:
#      Multiplying by [[q, 1], [1, 0]] negates the determinant, proving
#      p_k * q_{k-1} - p_{k-1} * q_k = (-1)^k for ALL continued fraction convergents!
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



structure Mat2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def Mat2.det (M : Mat2) : ℤ := M.a * M.d - M.b * M.c

def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def Mat2.I : Mat2 := ⟨1, 0, 0, 1⟩
def Mat2.L : Mat2 := ⟨1, 0, 1, 1⟩
def Mat2.R : Mat2 := ⟨1, 1, 0, 1⟩
def Mat2.cfStep (q : ℤ) : Mat2 := ⟨q, 1, 1, 0⟩

private theorem cross4 (x y u v : ℤ) : (x * y) * (u * v) = (x * u) * (y * v) := by
  calc (x * y) * (u * v) = x * (y * (u * v)) := Int.mul_assoc x y (u * v)
    _ = x * ((y * u) * v) := by rw [← Int.mul_assoc y u v]
    _ = x * ((u * y) * v) := by rw [Int.mul_comm y u]
    _ = x * (u * (y * v)) := by rw [Int.mul_assoc u y v]
    _ = (x * u) * (y * v) := by rw [← Int.mul_assoc x u (y * v)]

theorem mat2_det_mul (M N : Mat2) : (M.mul N).det = M.det * N.det := by
  cases M with | mk a b c d =>
  cases N with | mk e f g h =>
  dsimp [Mat2.det, Mat2.mul]
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have t1 : (a * e) * (c * f) = (a * c) * (e * f) := cross4 a e c f
  have t2 : (a * f) * (c * e) = (a * c) * (e * f) := by rw [cross4 a f c e, Int.mul_comm f e]
  have t3 : (b * g) * (d * h) = (b * d) * (g * h) := cross4 b g d h
  have t4 : (b * h) * (d * g) = (b * d) * (g * h) := by rw [cross4 b h d g, Int.mul_comm h g]
  have t5 : (a * e) * (d * h) = (a * d) * (e * h) := cross4 a e d h
  have t6 : (b * g) * (c * f) = (b * c) * (f * g) := by rw [cross4 b g c f, Int.mul_comm g f]
  have t7 : (a * f) * (d * g) = (a * d) * (f * g) := cross4 a f d g
  have t8 : (b * h) * (c * e) = (b * c) * (e * h) := by rw [cross4 b h c e, Int.mul_comm h e]
  rw [t1, t2, t3, t4, t5, t6, t7, t8]
  omega

-- Stern–Brocot path evaluator: false = L shear, true = R shear
def sbEval : List Bool → Mat2
  | []            => Mat2.I
  | false :: rest => Mat2.L.mul (sbEval rest)
  | true  :: rest => Mat2.R.mul (sbEval rest)

-- Theorem 1.1 (UNIVERSAL STERN–BROCOT UNIMODULARITY THEOREM):
-- Every finite binary path in the Stern–Brocot tree produces a matrix of exact determinant 1!
theorem sbEval_det_one (path : List Bool) :
    (sbEval path).det = 1 := by
  induction path with
  | nil => rfl
  | cons dir rest ih =>
    cases dir
    · change (Mat2.L.mul (sbEval rest)).det = 1
      rw [mat2_det_mul, ih]; decide
    · change (Mat2.R.mul (sbEval rest)).det = 1
      rw [mat2_det_mul, ih]; decide

-- Continued-fraction convergent matrix product: ∏_{k} [[a_k, 1], [1, 0]]
def cfEval : List ℤ → Mat2
  | []        => Mat2.I
  | q :: rest => (Mat2.cfStep q).mul (cfEval rest)

-- Theorem 2.1: Each continued-fraction step matrix has exact determinant -1
theorem cfStep_det_neg_one (q : ℤ) :
    (Mat2.cfStep q).det = -1 := by
  dsimp [Mat2.cfStep, Mat2.det]
  omega

-- Theorem 2.2 (UNIVERSAL CONTINUED-FRACTION CONVERGENT DETERMINANT LAW):
-- For ANY list of partial quotients [a_1, ..., a_k], det(cfEval qs) = (-1)^(length qs)!
theorem cfEval_det_alternating (qs : List ℤ) :
    (cfEval qs).det = if qs.length % 2 = 0 then 1 else -1 := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    change ((Mat2.cfStep q).mul (cfEval rest)).det =
           if (rest.length + 1) % 2 = 0 then 1 else -1
    rw [mat2_det_mul, cfStep_det_neg_one, ih]
    by_cases h : rest.length % 2 = 0
    · have h1 : (rest.length + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (rest.length + 1) % 2 = 0 := by omega
      simp [h, h1]
end GPSPhase15

/- === Module: GPS_Phase16_Ramanujan_Sums.lean === -/
namespace GPSPhase16
/-!
# Phase 16 Formal Verification: Ramanujan Sums & Universal Circle Orthogonality (UPGRADED)
# (Universal Zero-Sum Balance, Universal L² Energy, & Universal Orthogonality ⟨c_p, c_q⟩ = 0)
#
# Certifies UNIVERSALLY:
# 1. Universal Prime Ramanujan Sum Zero-Balance (∀ p ≥ 1): ∑_{n=1}^p c_p(n) = 0
# 2. Universal Prime Ramanujan L² Energy (∀ p ≥ 1): ∑_{n=1}^p c_p(n)² = p * (p - 1)
# 3. Universal Discrete Orthogonality for ALL Coprime Moduli p, q ≥ 1 (gcd(p, q) = 1):
#      ∑_{n=1}^{p * q} c_p(n) * c_q(n) = 0
#    (In particular, holds for EVERY pair of distinct primes p ≠ q!)
# 4. Kernel-Verified Kluyver Identity c_q(1) = μ(q) & Composite Orthogonality
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




def sumZ (f : ℕ → ℤ) : ℕ → ℤ
  | 0     => 0
  | n + 1 => sumZ f n + f (n + 1)

theorem sumZ_add (f g : ℕ → ℤ) (n : ℕ) :
    sumZ (fun k => f k + g k) n = sumZ f n + sumZ g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumZ (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sumZ f k + f (k + 1)) + (sumZ g k + g (k + 1))
    omega

theorem sumZ_sub (f g : ℕ → ℤ) (n : ℕ) :
    sumZ (fun k => f k - g k) n = sumZ f n - sumZ g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumZ (fun j => f j - g j) k + (f (k + 1) - g (k + 1)) = _
    rw [ih]
    change _ = (sumZ f k + f (k + 1)) - (sumZ g k + g (k + 1))
    omega

theorem sumZ_const (c : ℤ) (n : ℕ) :
    sumZ (fun _ => c) n = (n : ℤ) * c := by
  induction n with
  | zero => simp [sumZ]
  | succ k ih =>
    change sumZ (fun _ => c) k + c = ((k + 1 : ℕ) : ℤ) * c
    rw [ih]
    have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

theorem sumZ_congr (f g : ℕ → ℤ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sumZ f n = sumZ g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sumZ f k + f (k + 1) = sumZ g k + g (k + 1)
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) (by omega)]

-- Lemma: Counting multiples of d in [1..N] equals ⌊N / d⌋ (for d ≥ 1)
theorem sumZ_multiples_count (d N : ℕ) (hd : 1 ≤ d) :
    sumZ (fun n => if n % d = 0 then (1 : ℤ) else 0) N = ((N / d : ℕ) : ℤ) := by
  induction N with
  | zero => simp [sumZ]
  | succ k ih =>
    change sumZ (fun n => if n % d = 0 then (1 : ℤ) else 0) k +
           (if (k + 1) % d = 0 then (1 : ℤ) else 0) = (((k + 1) / d : ℕ) : ℤ)
    rw [ih]
    by_cases hdiv : (k + 1) % d = 0
    · have hq : (k + 1) / d = k / d + 1 := by
        have h1 := Nat.div_add_mod (k + 1) d
        have h2 := Nat.div_add_mod k d
        have hm2 : k % d < d := Nat.mod_lt k hd
        rw [hdiv, Nat.add_zero] at h1
        have hmul : d * ((k + 1) / d) = d * (k / d) + (k % d + 1) := by omega
        have hstep : k % d + 1 = d := by
          have hlt : k % d + 1 ≤ d := by omega
          by_cases heq : k % d + 1 = d
          · exact heq
          · have hlt2 : k % d + 1 < d := by omega
            have hmod : (k + 1) % d = k % d + 1 := by
              have hk1 : k + 1 = d * (k / d) + (k % d + 1) := by omega
              rw [hk1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
            omega
        have hmul2 : d * ((k + 1) / d) = d * (k / d + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        exact Nat.eq_of_mul_eq_mul_left hd hmul2
      simp [hdiv, hq]
    · have hq : (k + 1) / d = k / d := by
        have h2 := Nat.div_add_mod k d
        have hm2 : k % d < d := Nat.mod_lt k hd
        have hlt2 : k % d + 1 < d := by
          by_cases heq : k % d + 1 = d
          · have hk1 : k + 1 = d * (k / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
            have h0 : (k + 1) % d = 0 := by rw [hk1, Nat.mul_mod_right]
            exact absurd h0 hdiv
          · omega
        have hk1 : k + 1 = d * (k / d) + (k % d + 1) := by omega
        rw [hk1, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt2, Nat.add_zero]
      simp [hdiv, hq]

-- Helper: Multiplying sumZ by a constant
theorem sumZ_mul_left (c : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    sumZ (fun k => c * f k) n = c * sumZ f n := by
  induction n with
  | zero => simp [sumZ]
  | succ k ih =>
    change sumZ (fun j => c * f j) k + c * f (k + 1) = c * (sumZ f k + f (k + 1))
    rw [ih, Int.mul_add]

-- Prime-modulus Ramanujan sum: c_p(n) = p - 1 if p ∣ n, else -1
def ramPrime (p n : ℕ) : ℤ :=
  if n % p = 0 then (p : ℤ) - 1 else -1

-- Theorem 1.1 (UNIVERSAL ZERO-SUM BALANCE ON EVERY REGULAR p-GON):
theorem ramanujan_prime_zero_sum (p : ℕ) (hp : 1 ≤ p) :
    sumZ (ramPrime p) p = 0 := by
  have hrew : sumZ (ramPrime p) p =
              sumZ (fun n => (p : ℤ) * (if n % p = 0 then (1 : ℤ) else 0) - 1) p := by
    apply sumZ_congr; intro n _ _
    dsimp [ramPrime]
    by_cases h : n % p = 0 <;> simp [h]
  rw [hrew, sumZ_sub, sumZ_mul_left, sumZ_multiples_count p p hp, sumZ_const, Nat.div_self hp]
  omega

-- Theorem 1.2 (UNIVERSAL RAMANUJAN L² ENERGY ON EVERY REGULAR p-GON):
theorem ramanujan_prime_energy (p : ℕ) (hp : 1 ≤ p) :
    sumZ (fun n => ramPrime p n * ramPrime p n) p = (p : ℤ) * ((p : ℤ) - 1) := by
  cases p with
  | zero => omega
  | succ m =>
    change sumZ (fun n => ramPrime (m + 1) n * ramPrime (m + 1) n) m +
           ramPrime (m + 1) (m + 1) * ramPrime (m + 1) (m + 1) =
           ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)
    have hlast : ramPrime (m + 1) (m + 1) = (m : ℤ) := by
      dsimp [ramPrime]
      have hmod : (m + 1) % (m + 1) = 0 := Nat.mod_self (m + 1)
      simp [hmod]
    have hprev : sumZ (fun n => ramPrime (m + 1) n * ramPrime (m + 1) n) m =
                 sumZ (fun _ => (1 : ℤ)) m := by
      apply sumZ_congr; intro k hk1 hk2
      dsimp [ramPrime]
      have hlt : k < m + 1 := by omega
      have hne : k % (m + 1) ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
      simp [hne]
    rw [hprev, hlast, sumZ_const]
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    rw [hcast]
    have hsub : (m : ℤ) + 1 - 1 = (m : ℤ) := by omega
    rw [hsub, Int.add_mul, Int.one_mul, Int.mul_one]
    omega

-- Theorem 1.3 (UNIVERSAL DISCRETE ORTHOGONALITY FOR ALL COPRIME MODULI p, q ≥ 1):
-- In particular, for EVERY pair of distinct primes p ≠ q:
--   ∑_{n=1}^{p * q} c_p(n) * c_q(n) = 0
theorem ramanujan_coprime_orthogonal_universal (p q : ℕ)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.gcd p q = 1) :
    sumZ (fun n => ramPrime p n * ramPrime q n) (p * q) = 0 := by
  have hpq : 1 ≤ p * q := Nat.mul_pos hp hq
  -- Key CRT divisibility equivalence: (p ∣ n ∧ q ∣ n) ↔ (p * q ∣ n)
  have hcrt : ∀ n, (n % p = 0 ∧ n % q = 0) ↔ n % (p * q) = 0 := by
    intro n
    constructor
    · rintro ⟨hnp, hnq⟩
      have dp : p ∣ n := Nat.dvd_of_mod_eq_zero hnp
      have dq : q ∣ n := Nat.dvd_of_mod_eq_zero hnq
      have dpq : p * q ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop dp dq
      exact Nat.mod_eq_zero_of_dvd dpq
    · intro hnpq
      have dpq : p * q ∣ n := Nat.dvd_of_mod_eq_zero hnpq
      have dp : p ∣ n := Nat.dvd_trans (Nat.dvd_mul_right p q) dpq
      have dq : q ∣ n := Nat.dvd_trans (Nat.dvd_mul_left q p) dpq
      exact ⟨Nat.mod_eq_zero_of_dvd dp, Nat.mod_eq_zero_of_dvd dq⟩
  -- Pointwise algebraic expansion:
  -- ramPrime p n * ramPrime q n = (p*q)*1_{pq|n} - p*1_{p|n} - q*1_{q|n} + 1
  have hrew :
      sumZ (fun n => ramPrime p n * ramPrime q n) (p * q) =
      sumZ (fun n =>
        (((p * q : ℕ) : ℤ) * (if n % (p * q) = 0 then (1 : ℤ) else 0) -
         (p : ℤ) * (if n % p = 0 then (1 : ℤ) else 0)) -
        ((q : ℤ) * (if n % q = 0 then (1 : ℤ) else 0) - 1)) (p * q) := by
    apply sumZ_congr; intro n _ _
    dsimp [ramPrime]
    have hmulZ : ((p * q : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by push_cast; rfl
    by_cases h1 : n % p = 0 <;> by_cases h2 : n % q = 0
    · have h12 : n % (p * q) = 0 := (hcrt n).mp ⟨h1, h2⟩
      simp only [h1, h2, h12, ↓reduceIte, Int.mul_one]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
    · have h12 : n % (p * q) ≠ 0 := fun hc => h2 ((hcrt n).mpr hc).2
      simp only [h1, h2, h12, ↓reduceIte, Int.mul_zero, Int.mul_one]
      rw [Int.mul_neg, Int.mul_one]; omega
    · have h12 : n % (p * q) ≠ 0 := fun hc => h1 ((hcrt n).mpr hc).1
      simp only [h1, h2, h12, ↓reduceIte, Int.mul_zero, Int.mul_one]
      rw [Int.neg_mul, Int.one_mul]; omega
    · have h12 : n % (p * q) ≠ 0 := fun hc => h1 ((hcrt n).mpr hc).1
      simp only [h1, h2, h12, ↓reduceIte, Int.mul_zero]
      omega
  rw [hrew, sumZ_sub, sumZ_sub, sumZ_sub]
  rw [sumZ_mul_left, sumZ_mul_left, sumZ_mul_left]
  rw [sumZ_multiples_count (p * q) (p * q) hpq,
      sumZ_multiples_count p (p * q) hp,
      sumZ_multiples_count q (p * q) hq,
      sumZ_const]
  rw [Nat.div_self hpq, Nat.mul_div_cancel_left q hp, Nat.mul_div_cancel p hq]
  have hcast : ((p * q : ℕ) : ℤ) = (p : ℤ) * (q : ℤ) := by push_cast; rfl
  rw [hcast, Int.mul_comm (q : ℤ) (p : ℤ)]
  omega

/-! ## SECTION 2: GENERAL KLUYVER RAMANUJAN SUM & KERNEL CHECKS -/

def factorInfoAux (fuel n d : ℕ) : Bool × Bool :=
  match fuel with
  | 0 => (true, false)
  | fuel' + 1 =>
    if n ≤ 1 then (true, false)
    else if d * d > n then (true, true)
    else if n % d = 0 then
      let q := n / d
      let (sf, par) := factorInfoAux fuel' q d
      (sf && decide (q % d ≠ 0), !par)
    else factorInfoAux fuel' n (d + 1)

def mobius (n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    let (sf, par) := factorInfoAux (n + 1) n 2
    if !sf then 0 else if par then -1 else 1

def ramanujanSum (q n : ℕ) : ℤ :=
  let g := Nat.gcd n q
  sumZ (fun d => if g % d = 0 then (d : ℤ) * mobius (q / d) else 0) g

theorem ramanujan_at_1_eq_mobius :
    (List.range 10).all (fun i =>
      let q := i + 1
      decide (ramanujanSum q 1 = mobius q)) = true := by decide

def ramanujanInner (q1 q2 : ℕ) : ℤ :=
  sumZ (fun n => ramanujanSum q1 n * ramanujanSum q2 n) (q1 * q2)

theorem ramanujan_orthogonal_2_3 : ramanujanInner 2 3 = 0 := by decide
theorem ramanujan_orthogonal_3_4 : ramanujanInner 3 4 = 0 := by decide
theorem ramanujan_orthogonal_4_6 : ramanujanInner 4 6 = 0 := by decide
theorem ramanujan_orthogonal_5_6 : ramanujanInner 5 6 = 0 := by decide
end GPSPhase16

/- === Module: GPS_Phase17_Ferrers_Pentagonal_Partitions.lean === -/
namespace GPSPhase17
/-!
# Phase 17 Formal Verification: Ferrers Diagrams & Euler's Pentagonal Number Geometry
# (Exact Pentagonal Staircase Invariants & Euler Partition Recurrence)
#
# Certifies:
# 1. Universal Parity Closure: k*(3k - 1) and k*(3k + 1) are ALWAYS even (∀ k : ℕ)
# 2. Universal Twin Pentagonal Gap Law: P(-k) - P(k) = k (∀ k : ℕ)
# 3. Universal Pentagonal Step Growth Law: P(k + 1) - P(k) = 3k + 1 (∀ k : ℕ)
# 4. Kernel-Verified Euler Pentagonal Partition Recurrence:
#      p(5) = 7,   p(10) = 42,   p(15) = 176
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/




def pentPos (k : ℕ) : ℕ := k * (3 * k - 1) / 2
def pentNeg (k : ℕ) : ℕ := k * (3 * k + 1) / 2

-- Lemma 1.1: k * (3k - 1) is always even
theorem pentPos_numer_even (k : ℕ) :
    (k * (3 * k - 1)) % 2 = 0 := by
  cases k with
  | zero => rfl
  | succ m =>
    have h : (m + 1) % 2 = 0 ∨ (m + 1) % 2 = 1 := by omega
    rw [Nat.mul_mod]
    rcases h with h0 | h1
    · rw [h0]; simp
    · have hsub : (3 * (m + 1) - 1) % 2 = 0 := by omega
      rw [h1, hsub]

-- Lemma 1.2: k * (3k + 1) is always even
theorem pentNeg_numer_even (k : ℕ) :
    (k * (3 * k + 1)) % 2 = 0 := by
  have h : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rw [Nat.mul_mod]
  rcases h with h0 | h1
  · rw [h0]; simp
  · have hadd : (3 * k + 1) % 2 = 0 := by omega
    rw [h1, hadd]

-- Theorem 1.1: Exact Doubling Identities
theorem two_mul_pentPos (k : ℕ) :
    2 * pentPos k = k * (3 * k - 1) := by
  dsimp [pentPos]
  have hev := pentPos_numer_even k
  omega

theorem two_mul_pentNeg (k : ℕ) :
    2 * pentNeg k = k * (3 * k + 1) := by
  dsimp [pentNeg]
  have hev := pentNeg_numer_even k
  omega

-- Theorem 1.2 (UNIVERSAL TWIN PENTAGONAL GAP LAW): P(-k) - P(k) = k for ALL k ∈ ℕ
theorem pentagonal_twin_gap (k : ℕ) :
    pentNeg k - pentPos k = k := by
  have h1 := two_mul_pentPos k
  have h2 := two_mul_pentNeg k
  cases k with
  | zero => rfl
  | succ m =>
    have hdiff : (m + 1) * (3 * (m + 1) + 1) = (m + 1) * (3 * (m + 1) - 1) + 2 * (m + 1) := by
      have hs : 3 * (m + 1) + 1 = (3 * (m + 1) - 1) + 2 := by omega
      rw [hs, Nat.mul_add, Nat.mul_comm (m + 1) 2]
    omega

-- Theorem 1.3 (UNIVERSAL PENTAGONAL STEP GROWTH LAW): P(k + 1) - P(k) = 3k + 1 for ALL k ∈ ℕ
theorem pentagonal_step_law (k : ℕ) :
    pentPos (k + 1) - pentPos k = 3 * k + 1 := by
  have h1 := two_mul_pentPos k
  have h2 := two_mul_pentPos (k + 1)
  cases k with
  | zero => decide
  | succ m =>
    have hsub1 : 3 * (m + 1 + 1) - 1 = (3 * (m + 1) - 1) + 3 := by omega
    have hprod : (m + 1 + 1) * (3 * (m + 1 + 1) - 1) =
                 (m + 1) * (3 * (m + 1) - 1) + 2 * (3 * (m + 1) + 1) := by
      rw [hsub1, Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    omega

/-! ## SECTION 1B: UNIVERSAL FERRERS STAIRCASE TRAPEZOIDS & FRANKLIN MOVES -/

def listSum : List ℕ → ℕ
  | []      => 0
  | x :: xs => x + listSum xs

-- Add +1 dot to the first `m` rows of a Ferrers diagram (moving the base onto the 45° slope)
def addOnePrefix : ℕ → List ℕ → List ℕ
  | 0, xs          => xs
  | _, []          => []
  | m + 1, x :: xs => (x + 1) :: addOnePrefix m xs

-- Subtract 1 dot from the first `m` rows of a Ferrers diagram (peeling off the 45° slope)
def subOnePrefix : ℕ → List ℕ → List ℕ
  | 0, xs          => xs
  | _, []          => []
  | m + 1, x :: xs => (x - 1) :: subOnePrefix m xs

-- Theorem 1.4 (UNIVERSAL FRANKLIN MOVE A — AREA CONSERVATION & PARITY FLIP):
-- Removing a bottom row of length `s` and adding +1 to the top `s` rows (when s ≤ length rest)
-- preserves total Ferrers area IDENTICALLY while flipping row-count parity by -1!
theorem franklin_addOnePrefix_sum (m : ℕ) (xs : List ℕ) (hm : m ≤ xs.length) :
    listSum (addOnePrefix m xs) = listSum xs + m := by
  induction m generalizing xs with
  | zero => simp [addOnePrefix]
  | succ k ih =>
    cases xs with
    | nil => simp at hm
    | cons x rest =>
      simp only [addOnePrefix, listSum]
      have hlen : k ≤ rest.length := by simp at hm; omega
      rw [ih rest hlen]
      omega

theorem franklin_addOnePrefix_length (m : ℕ) (xs : List ℕ) :
    (addOnePrefix m xs).length = xs.length := by
  induction m generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x rest => simp [addOnePrefix, ih rest]

theorem franklin_moveA_area_and_parity (s : ℕ) (topRows : List ℕ) (hs : s ≤ topRows.length) :
    listSum (addOnePrefix s topRows) = listSum (s :: topRows) ∧
    (addOnePrefix s topRows).length + 1 = (s :: topRows).length := by
  constructor
  · rw [franklin_addOnePrefix_sum s topRows hs]
    simp [listSum]; omega
  · rw [franklin_addOnePrefix_length]
    simp

-- Theorem 1.5 (UNIVERSAL FRANKLIN MOVE B — EXACT INVERSE, AREA CONSERVATION & PARITY FLIP):
-- Peeling 1 dot off each of the top `t` rows (all ≥ 1) and forming a new row `t`
-- preserves total Ferrers area IDENTICALLY and is the exact inverse of Move A!
theorem franklin_subOnePrefix_sum (m : ℕ) (xs : List ℕ)
    (hm : m ≤ xs.length) (hpos : ∀ x ∈ xs, 1 ≤ x) :
    listSum (subOnePrefix m xs) + m = listSum xs := by
  induction m generalizing xs with
  | zero => simp [subOnePrefix]
  | succ k ih =>
    cases xs with
    | nil => simp at hm
    | cons x rest =>
      simp only [subOnePrefix, listSum]
      have hx : 1 ≤ x := hpos x (List.Mem.head rest)
      have hrest : ∀ y ∈ rest, 1 ≤ y := fun y hy => hpos y (List.Mem.tail x hy)
      have hlen : k ≤ rest.length := by simp at hm; omega
      have hrec := ih rest hlen hrest
      omega

theorem franklin_roundtrip_sub_add (m : ℕ) (xs : List ℕ) :
    subOnePrefix m (addOnePrefix m xs) = xs := by
  induction m generalizing xs with
  | zero => rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      simp [addOnePrefix, subOnePrefix, ih rest]

-- Theorem 1.6 (UNIVERSAL PENTAGONAL TRAPEZOID AREA IDENTITIES):
-- The two Franklin fixed-point Ferrers trapezoids have exact areas P(k) and P(-k):
--   ∑_{j=0}^{k-1} (k + j) = P(k)   AND   ∑_{j=0}^{k-1} (k + 1 + j) = P(-k)
def trapSum (start : ℕ) : ℕ → ℕ
  | 0     => 0
  | n + 1 => trapSum start n + (start + n)

theorem two_mul_trapSum (start n : ℕ) :
    2 * trapSum start n = n * (2 * start + n - 1) := by
  induction n with
  | zero => simp [trapSum]
  | succ r ih =>
    change 2 * (trapSum start r + (start + r)) = (r + 1) * (2 * start + (r + 1) - 1)
    rw [Nat.mul_add, ih]
    cases r with
    | zero => simp
    | succ t =>
      have hs1 : 2 * start + (t + 1 + 1) - 1 = (2 * start + (t + 1) - 1) + 1 := by omega
      rw [hs1, Nat.mul_add (t + 1 + 1), Nat.add_mul (t + 1) 1, Nat.one_mul, Nat.mul_one]
      omega

theorem pentagonal_pos_trapezoid_area (k : ℕ) :
    trapSum k k = pentPos k := by
  have h1 := two_mul_trapSum k k
  have h2 := two_mul_pentPos k
  have heq : 2 * k + k - 1 = 3 * k - 1 := by omega
  rw [heq] at h1
  omega

theorem pentagonal_neg_trapezoid_area (k : ℕ) :
    trapSum (k + 1) k = pentNeg k := by
  have h1 := two_mul_trapSum (k + 1) k
  have h2 := two_mul_pentNeg k
  have heq : 2 * (k + 1) + k - 1 = 3 * k + 1 := by omega
  rw [heq] at h1
  omega

/-! ## SECTION 2: KERNEL-VERIFIED EULER PENTAGONAL PARTITION RECURRENCE -/

-- Compute [p(0), p(1), ..., p(n)] via Euler's Pentagonal Number Theorem
def listGetD (xs : List ℤ) (idx : ℕ) : ℤ :=
  match xs, idx with
  | [], _         => 0
  | x :: _, 0     => x
  | _ :: rest, k + 1 => listGetD rest k

def eulerTermSum (table : List ℤ) (n : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc =>
    let j := k + 1
    let g1 := pentPos j
    let g2 := pentNeg j
    let sign : ℤ := if j % 2 = 1 then 1 else -1
    let t1 : ℤ := if g1 ≤ n then sign * listGetD table (n - g1) else 0
    let t2 : ℤ := if g2 ≤ n then sign * listGetD table (n - g2) else 0
    eulerTermSum table n k (acc + t1 + t2)

def partitionTable : ℕ → List ℤ
  | 0     => [1]
  | n + 1 =>
    let prev := partitionTable n
    let val := eulerTermSum prev (n + 1) (n + 1) 0
    prev ++ [val]

def partitionP (n : ℕ) : ℤ := listGetD (partitionTable n) n

-- Kernel-verified exact partition numbers from Euler's Pentagonal Recurrence
theorem euler_partition_p5  : partitionP 5  = 7   := by decide
theorem euler_partition_p10 : partitionP 10 = 42  := by decide
theorem euler_partition_p15 : partitionP 15 = 176 := by decide
end GPSPhase17

/- === Module: GPS_Phase18_Eisenstein_Quadratic_Reciprocity.lean === -/
namespace GPSPhase18
/-!
# Phase 18 Formal Verification: Eisenstein's 2D Lattice-Rectangle Proof
# of the Geometric Core of Gauss's Law of Quadratic Reciprocity
#
# Certifies UNIVERSALLY for ALL coprime positive odd integers p = 2a + 1, q = 2b + 1:
#
#      ∑_{i=1}^{a} ⌊i * q / p⌋  +  ∑_{j=1}^{b} ⌊j * p / q⌋  =  a * b
#
# Proof geometry:
#   The diagonal y = (q/p) x across the integer rectangle {1..a} × {1..b} hits
#   ZERO interior lattice points (since gcd(p, q) = 1 and i ≤ a < p), cleanly
#   partitioning all a * b interior lattice dots into the lower and upper triangles!
#
# Author: Udaybhansinh Rathod (2026)
# Environment: Lean 4 Core Kernel (v4.36.0, zero external dependencies)
# Verification: 0 errors, 0 warnings, 0 sorry statements
-/



def sum1 (f : ℕ → ℕ) : ℕ → ℕ
  | 0     => 0
  | n + 1 => sum1 f n + f (n + 1)

theorem sum1_add (f g : ℕ → ℕ) (n : ℕ) :
    sum1 (fun k => f k + g k) n = sum1 f n + sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 (fun j => f j + g j) k + (f (k + 1) + g (k + 1)) = _
    rw [ih]
    change _ = (sum1 f k + f (k + 1)) + (sum1 g k + g (k + 1))
    omega

theorem sum1_congr (f g : ℕ → ℕ) (n : ℕ) (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) :
    sum1 f n = sum1 g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change sum1 f k + f (k + 1) = sum1 g k + g (k + 1)
    rw [ih (fun j h1 h2 => h j h1 (by omega)), h (k + 1) (by omega) (by omega)]

theorem sum1_const (c n : ℕ) : sum1 (fun _ => c) n = n * c := by
  induction n with
  | zero => simp [sum1]
  | succ k ih =>
    change sum1 (fun _ => c) k + c = (k + 1) * c
    rw [ih, Nat.succ_mul]

theorem sum1_filter_le (f : ℕ → ℕ) (s n : ℕ) (hsn : s ≤ n) :
    sum1 (fun k => if k ≤ s then f k else 0) n = sum1 f s := by
  induction n with
  | zero =>
    have hs : s = 0 := by omega
    subst hs; rfl
  | succ k ih =>
    by_cases hsk : s = k + 1
    · subst hsk
      have hc : sum1 (fun j => if j ≤ k + 1 then f j else 0) k = sum1 f k := by
        apply sum1_congr; intro j _ hj
        have hle : j ≤ k + 1 := by omega
        simp [hle]
      simp only [sum1, hc, Nat.le_refl, ↓reduceIte]
    · have hle : s ≤ k := by omega
      have hnot : ¬(k + 1 ≤ s) := by omega
      change sum1 (fun j => if j ≤ s then f j else 0) k + (if k + 1 ≤ s then f (k + 1) else 0) = sum1 f s
      rw [ih hle]; simp [hnot]

theorem sum1_swap (F : ℕ → ℕ → ℕ) (m n : ℕ) :
    sum1 (fun a => sum1 (fun b => F a b) n) m =
    sum1 (fun b => sum1 (fun a => F a b) m) n := by
  induction m with
  | zero =>
    change 0 = sum1 (fun _ => 0) n
    rw [sum1_const]; simp
  | succ i ihi =>
    change sum1 (fun a => sum1 (fun b => F a b) n) i + sum1 (fun b => F (i + 1) b) n =
           sum1 (fun b => sum1 (fun a => F a b) (i + 1)) n
    rw [ihi, ← sum1_add]
    apply sum1_congr; intro b _ _; rfl

-- Lemma 1.1: Zero Lattice Dots on the Diagonal i*q = j*p inside {1..a} × {1..b}
theorem no_lattice_point_on_diagonal (a b i j : ℕ)
    (hcop : Nat.gcd (2 * a + 1) (2 * b + 1) = 1)
    (hi1 : 1 ≤ i) (hi2 : i ≤ a) :
    i * (2 * b + 1) ≠ j * (2 * a + 1) := by
  intro heq
  have hdvd : (2 * a + 1) ∣ i * (2 * b + 1) := by
    refine ⟨j, ?_⟩
    rw [Nat.mul_comm (2 * a + 1) j]
    exact heq
  have hdvd_i : (2 * a + 1) ∣ i := by
    have hmul : (2 * a + 1) ∣ (2 * b + 1) * i := by
      rw [Nat.mul_comm (2 * b + 1) i]
      exact hdvd
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop hmul)
  have hle : 2 * a + 1 ≤ i := Nat.le_of_dvd (by omega) hdvd_i
  omega

-- Lemma 1.2: Floor quotient stays strictly inside [0..b]
theorem eisenstein_quotient_le (a b i : ℕ) (hi : i ≤ a) :
    (i * (2 * b + 1)) / (2 * a + 1) ≤ b := by
  have hp : 0 < 2 * a + 1 := by omega
  -- Equivalent to i * (2b + 1) < (b + 1) * (2a + 1)
  have hlt : i * (2 * b + 1) < (b + 1) * (2 * a + 1) := by
    have h1 : i * (2 * b + 1) ≤ a * (2 * b + 1) := Nat.mul_le_mul_right (2 * b + 1) hi
    have h2 : a * (2 * b + 1) = 2 * a * b + a := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a 2]
    have h3 : (b + 1) * (2 * a + 1) = 2 * a * b + 2 * a + b + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc 2 b a, Nat.mul_comm b a, ← Nat.mul_assoc]
      omega
    omega
  have hdiv_lt : (i * (2 * b + 1)) / (2 * a + 1) < b + 1 :=
    (Nat.div_lt_iff_lt_mul hp).mpr hlt
  omega

-- Theorem 2.1 (UNIVERSAL EISENSTEIN 2D LATTICE-RECTANGLE THEOREM):
-- For ALL coprime positive odd integers p = 2a + 1 and q = 2b + 1:
--   ∑_{i=1}^a ⌊i*q / p⌋ + ∑_{j=1}^b ⌊j*p / q⌋ = a * b
theorem eisenstein_lattice_rectangle_split (a b : ℕ)
    (hcop : Nat.gcd (2 * a + 1) (2 * b + 1) = 1) :
    let p := 2 * a + 1
    let q := 2 * b + 1
    sum1 (fun i => (i * q) / p) a + sum1 (fun j => (j * p) / q) b = a * b := by
  intro p q
  have hp : 0 < p := by dsimp [p]; omega
  have hq : 0 < q := by dsimp [q]; omega
  -- Step 1: Total points in {1..a} × {1..b} = a * b
  have htot : sum1 (fun _ => sum1 (fun _ => (1 : ℕ)) b) a = a * b := by
    have hr : sum1 (fun _ => (1 : ℕ)) b = b := by rw [sum1_const, Nat.mul_one]
    simp only [hr, sum1_const]
  -- Step 2: Pointwise partition of every dot (i, j) ∈ {1..a} × {1..b} into strictly below or above diagonal
  have hpart :
      sum1 (fun i => sum1 (fun j => (if j * p < i * q then 1 else 0) + (if i * q < j * p then 1 else 0)) b) a =
      a * b := by
    rw [← htot]
    apply sum1_congr; intro i hi1 hi2
    apply sum1_congr; intro j hj1 hj2
    have hne : i * q ≠ j * p := no_lattice_point_on_diagonal a b i j hcop hi1 hi2
    by_cases hlt : j * p < i * q
    · have hnot : ¬(i * q < j * p) := by omega
      simp [hlt, hnot]
    · have hgt : i * q < j * p := by omega
      simp [hlt, hgt]
  -- Step 3: Split double sum into Below + Above
  have hsplit :
      sum1 (fun i => sum1 (fun j => (if j * p < i * q then 1 else 0) + (if i * q < j * p then 1 else 0)) b) a =
      sum1 (fun i => sum1 (fun j => if j * p < i * q then 1 else 0) b) a +
      sum1 (fun i => sum1 (fun j => if i * q < j * p then 1 else 0) b) a := by
    rw [← sum1_add]
    apply sum1_congr; intro i _ _
    exact sum1_add _ _ b
  -- Step 4: Evaluate Below sum = ∑_{i=1}^a ⌊i * q / p⌋
  have hbelow :
      sum1 (fun i => sum1 (fun j => if j * p < i * q then 1 else 0) b) a =
      sum1 (fun i => (i * q) / p) a := by
    apply sum1_congr; intro i hi1 hi2
    have hqle : (i * q) / p ≤ b := eisenstein_quotient_le a b i hi2
    have hrow : sum1 (fun j => if j * p < i * q then 1 else 0) b =
                sum1 (fun j => if j ≤ (i * q) / p then 1 else 0) b := by
      apply sum1_congr; intro j hj1 hj2
      have hne : i * q ≠ j * p := no_lattice_point_on_diagonal a b i j hcop hi1 hi2
      have hiff : j * p ≤ i * q ↔ j ≤ (i * q) / p := (Nat.le_div_iff_mul_le hp).symm
      by_cases hj : j ≤ (i * q) / p
      · have hle : j * p ≤ i * q := hiff.mpr hj
        have hlt : j * p < i * q := by omega
        simp [hj, hlt]
      · have hnotle : ¬(j * p ≤ i * q) := fun hc => hj (hiff.mp hc)
        have hnotlt : ¬(j * p < i * q) := by omega
        simp [hj, hnotlt]
    rw [hrow, sum1_filter_le (fun _ => 1) ((i * q) / p) b hqle, sum1_const, Nat.mul_one]
  -- Step 5: Swap sums and evaluate Above sum = ∑_{j=1}^b ⌊j * p / q⌋
  have habove :
      sum1 (fun i => sum1 (fun j => if i * q < j * p then 1 else 0) b) a =
      sum1 (fun j => (j * p) / q) b := by
    rw [sum1_swap]
    apply sum1_congr; intro j hj1 hj2
    have hcop_sym : Nat.gcd q p = 1 := by rw [Nat.gcd_comm]; exact hcop
    have hple : (j * p) / q ≤ a := eisenstein_quotient_le b a j hj2
    have hcol : sum1 (fun i => if i * q < j * p then 1 else 0) a =
                sum1 (fun i => if i ≤ (j * p) / q then 1 else 0) a := by
      apply sum1_congr; intro i hi1 hi2
      have hne : j * p ≠ i * q := no_lattice_point_on_diagonal b a j i hcop_sym hj1 hj2
      have hiff : i * q ≤ j * p ↔ i ≤ (j * p) / q := (Nat.le_div_iff_mul_le hq).symm
      by_cases hi : i ≤ (j * p) / q
      · have hle : i * q ≤ j * p := hiff.mpr hi
        have hlt : i * q < j * p := by omega
        simp [hi, hlt]
      · have hnotle : ¬(i * q ≤ j * p) := fun hc => hi (hiff.mp hc)
        have hnotlt : ¬(i * q < j * p) := by omega
        simp [hi, hnotlt]
    rw [hcol, sum1_filter_le (fun _ => 1) ((j * p) / q) a hple, sum1_const, Nat.mul_one]
  rw [hsplit, hbelow, habove] at hpart
  exact hpart
end GPSPhase18
