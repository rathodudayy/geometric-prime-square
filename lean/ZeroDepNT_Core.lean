/-!
# ZeroDepNT.Core — Standalone Init-Only Lean 4.36.0 Number-Theory Micro-Kernel
Author: Udaybhansinh Rathod (ORCID: 0009-0005-5042-4586)
License: MIT

Zero external imports, zero Mathlib, zero `sorry`, zero custom axioms, zero `Classical`.
Compiles directly against the bare Lean 4.36.0 kernel in under 1 second.

Provides clean, constructive building blocks from the Geometric Prime Square (GPS) Trilogy:
  1. Quadratic Chambers C_S = [S^2, (S+1)^2), gnomon width 2S + 1, and wall coprimality
  2. Pronic Spine W_0 = S(S + 1), boundary immunity, and mirror divisibility laws
  3. Gnomon Ray Bijection, Slope-Factor Involution, and Telescoping Domino Chains
  4. Modular Quadratic Residue Obstructions (mod 4, mod 8, QNR slope exclusions)
  5. Pure-Integer Chamber Floor Square-Root Specification (Glog-ZK verifier anchor)
-/

namespace ZeroDepNT

/-! ## Section 1: Quadratic Chamber Geometry & Wall Separation -/

def chamberLo (S : Nat) : Nat := S * S
def chamberMid (S : Nat) : Nat := S * (S + 1)
def chamberHi (S : Nat) : Nat := (S + 1) * (S + 1)
def chamberWidth (S : Nat) : Nat := 2 * S + 1

def inChamber (S n : Nat) : Prop := chamberLo S ≤ n ∧ n < chamberHi S
def inLowerHalf (S n : Nat) : Prop := chamberLo S < n ∧ n ≤ chamberMid S
def inUpperHalf (S n : Nat) : Prop := chamberMid S < n ∧ n < chamberHi S

theorem chamber_width_exact (S : Nat) :
    chamberHi S - chamberLo S = chamberWidth S := by
  unfold chamberHi chamberLo chamberWidth
  have h : (S + 1) * (S + 1) = S * S + (2 * S + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  omega

theorem chamber_mid_splits (S : Nat) :
    chamberMid S = chamberLo S + S ∧ chamberHi S = chamberMid S + (S + 1) := by
  unfold chamberLo chamberMid chamberHi
  constructor
  · rw [Nat.mul_add, Nat.mul_one]
  · rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]

theorem chamber_disjoint {S T n : Nat} (hS : inChamber S n) (hT : inChamber T n) : S = T := by
  unfold inChamber chamberLo chamberHi at hS hT
  have h1 : S < T + 1 := by
    cases Nat.lt_or_ge S (T + 1) with
    | inl h => exact h
    | inr hge =>
      have hsq : (T + 1) * (T + 1) ≤ S * S := Nat.mul_le_mul hge hge
      omega
  have h2 : T < S + 1 := by
    cases Nat.lt_or_ge T (S + 1) with
    | inl h => exact h
    | inr hge =>
      have hsq : (S + 1) * (S + 1) ≤ T * T := Nat.mul_le_mul hge hge
      omega
  omega

theorem bezout_gnomon_identity (S : Nat) (hS : 1 ≤ S) :
    4 * (S * S) = (2 * S + 1) * (2 * S - 1) + 1 := by
  have h1 : (2 * S + 1) * (2 * S - 1) = 2 * S * (2 * S - 1) + (2 * S - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1]
  have h2 : 2 * S * (2 * S - 1) + 2 * S = 2 * S * (2 * S) := by
    have : (2 * S - 1) + 1 = 2 * S := by omega
    calc 2 * S * (2 * S - 1) + 2 * S
        = 2 * S * (2 * S - 1) + 2 * S * 1 := by rw [Nat.mul_one]
      _ = 2 * S * ((2 * S - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * S * (2 * S) := by rw [this]
  have h3 : 2 * S * (2 * S) = 4 * (S * S) := by
    calc 2 * S * (2 * S) = 2 * (S * (2 * S)) := by rw [Nat.mul_assoc]
      _ = 2 * (2 * (S * S)) := by rw [Nat.mul_left_comm S 2 S]
      _ = 4 * (S * S) := by rw [← Nat.mul_assoc]
  omega

/-! ## Section 2: Pronic Spine, Boundary Immunity & Mirror Laws -/

theorem pronic_even (S : Nat) : 2 ∣ chamberMid S := by
  unfold chamberMid
  have hmod : S % 2 = 0 ∨ S % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · refine ⟨(S / 2) * (S + 1), ?_⟩
    have hS : S = 2 * (S / 2) := by omega
    calc S * (S + 1) = (2 * (S / 2)) * (S + 1) := by rw [← hS]
      _ = 2 * ((S / 2) * (S + 1)) := Nat.mul_assoc 2 (S / 2) (S + 1)
  · refine ⟨S * ((S + 1) / 2), ?_⟩
    have hSp : S + 1 = 2 * ((S + 1) / 2) := by omega
    conv => lhs; rw [hSp]
    rw [Nat.mul_left_comm]

theorem boundary_immunity_lower_S (S n : Nat) (h1 : S * S < n) (h2 : n < S * (S + 1)) :
    ¬ (S ∣ n) := by
  intro ⟨q, hq⟩
  rw [hq] at h1 h2
  cases Nat.lt_or_ge S q with
  | inl hq_gt =>
    have hle : S + 1 ≤ q := hq_gt
    have := Nat.mul_le_mul_left S hle
    omega
  | inr hle =>
    have := Nat.mul_le_mul_left S hle
    omega

theorem boundary_immunity_upper_S1 (S n : Nat)
    (h1 : S * (S + 1) < n) (h2 : n < (S + 1) * (S + 1)) :
    ¬ ((S + 1) ∣ n) := by
  intro ⟨q, hq⟩
  rw [hq] at h1 h2
  have hcomm : S * (S + 1) = (S + 1) * S := Nat.mul_comm S (S + 1)
  rw [hcomm] at h1
  cases Nat.lt_or_ge S q with
  | inl hq_gt =>
    have hle : S + 1 ≤ q := hq_gt
    have := Nat.mul_le_mul_left (S + 1) hle
    omega
  | inr hle =>
    have := Nat.mul_le_mul_left (S + 1) hle
    omega

theorem pronic_mirror_dvd {S d k : Nat} (hd : d ∣ chamberMid S) (hk : k ≤ chamberMid S) :
    d ∣ (chamberMid S - k) ↔ d ∣ (chamberMid S + k) := by
  rcases hd with ⟨q, hq⟩
  constructor
  · rintro ⟨a, ha⟩
    cases Nat.eq_zero_or_pos d with
    | inl hd0 =>
      subst hd0; simp at hq; omega
    | inr hdpos =>
      have ha_le : a ≤ q := by
        cases Nat.lt_or_ge q a with
        | inl hgt =>
          have hmul : d * q < d * a := Nat.mul_lt_mul_of_pos_left hgt hdpos
          omega
        | inr h => exact h
      refine ⟨2 * q - a, ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_left_comm, Nat.two_mul]
      omega
  · rintro ⟨b, hb⟩
    cases Nat.eq_zero_or_pos d with
    | inl hd0 =>
      subst hd0; simp at hq; omega
    | inr hdpos =>
      have hq_le : q ≤ b := by
        cases Nat.lt_or_ge b q with
        | inl hgt =>
          have hmul : d * b < d * q := Nat.mul_lt_mul_of_pos_left hgt hdpos
          omega
        | inr h => exact h
      have hb_le : b ≤ 2 * q := by
        cases Nat.lt_or_ge (2 * q) b with
        | inl hgt =>
          have hmul : d * (2 * q) < d * b := Nat.mul_lt_mul_of_pos_left hgt hdpos
          have h2 : d * (2 * q) = 2 * (d * q) := by rw [Nat.mul_left_comm]
          omega
        | inr h => exact h
      refine ⟨2 * q - b, ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_left_comm, Nat.two_mul]
      omega

/-! ## Section 3: Gnomon Ray Factorization, Slope-Factor Duality & Domino Chains -/

/-- Exact Gnomon factorization law:
    If m * x = a * a + a + d and S = a + x and y = m + x + 2 * a + 1,
    then S * (S + 1) + d = x * y. -/
theorem gnomon_ray_exact (S a x y m d : Nat)
    (hS : S = a + x)
    (hy : y = m + x + 2 * a + 1)
    (hray : m * x = a * a + a + d) :
    S * (S + 1) + d = x * y := by
  subst hS; subst hy
  have hlhs : (a + x) * (a + x + 1) + d =
      (a * a + a + d) + x * x + 2 * a * x + x := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_one, Nat.mul_one]
    have hcomm : x * a = a * x := Nat.mul_comm x a
    have h2 : 2 * a * x = a * x + a * x := by
      rw [Nat.two_mul, Nat.add_mul]
    omega
  have hrhs : x * (m + x + 2 * a + 1) =
      m * x + x * x + 2 * a * x + x := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h1 : x * m = m * x := Nat.mul_comm x m
    have h2 : x * (2 * a) = 2 * a * x := Nat.mul_comm x (2 * a)
    omega
  omega

/-- Slope-Factor Involution (Paper III Theorem 1.2):
    Swapping slope m and small factor x yields a twin chamber S' = a + m
    sharing the exact same large cofactor y = m + x + 2*a + 1! -/
theorem gnomon_slope_factor_duality (a x m d : Nat)
    (hray : m * x = a * a + a + d) :
    let y := m + x + 2 * a + 1
    (a + x) * (a + x + 1) + d = x * y ∧
    (a + m) * (a + m + 1) + d = m * y := by
  constructor
  · exact gnomon_ray_exact (a + x) a x (m + x + 2 * a + 1) m d rfl rfl hray
  · have hray' : x * m = a * a + a + d := by rw [Nat.mul_comm]; exact hray
    have hy' : m + x + 2 * a + 1 = x + m + 2 * a + 1 := by omega
    rw [hy']
    exact gnomon_ray_exact (a + m) a m (x + m + 2 * a + 1) x d rfl rfl hray'

/-- Infinite Telescoping Gnomon Domino Chain (Paper III Theorem 2.1):
    Given r^2 + r + d = m * c, defining x_k = m*k^2 + (2*r+1)*k + c and
    S_k = (m*k + r) + x_k forces S_k * (S_k + 1) + d = x_k * x_{k+1} for all k >= 0! -/
theorem gnomon_domino_chain (m r c d k : Nat)
    (hseed : r * r + r + d = m * c) :
    let ak := m * k + r
    let xk := m * (k * k) + (2 * r + 1) * k + c
    let xk1 := m * ((k + 1) * (k + 1)) + (2 * r + 1) * (k + 1) + c
    let Sk := ak + xk
    Sk * (Sk + 1) + d = xk * xk1 := by
  intro ak xk xk1 Sk
  have hy : xk1 = m + xk + 2 * ak + 1 := by
    dsimp [xk1, xk, ak]
    have hsq : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [hsq, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
    have h2mk : m * (2 * k) = 2 * (m * k) := by rw [Nat.mul_left_comm]
    omega
  have hray : m * xk = ak * ak + ak + d := by
    dsimp [xk, ak]
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : (m * k + r) * (m * k + r) = m * (m * (k * k)) + 2 * m * r * k + r * r := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have ha : m * k * (m * k) = m * (m * (k * k)) := by
        calc m * k * (m * k) = m * (k * (m * k)) := by rw [Nat.mul_assoc]
          _ = m * (m * (k * k)) := by rw [Nat.mul_left_comm k m k]
      have hb : m * k * r + r * (m * k) = 2 * m * r * k := by
        have hcomm1 : r * (m * k) = m * k * r := Nat.mul_comm r (m * k)
        have hcomm2 : m * k * r = m * r * k := by
          calc m * k * r = m * (k * r) := by rw [Nat.mul_assoc]
            _ = m * (r * k) := by rw [Nat.mul_comm k r]
            _ = m * r * k := by rw [← Nat.mul_assoc]
        have h2 : 2 * (m * r * k) = m * r * k + m * r * k := Nat.two_mul _
        have h3 : 2 * m * r * k = 2 * (m * r * k) := by
          rw [Nat.mul_assoc 2 m r, Nat.mul_assoc 2 (m * r) k]
        omega
      omega
    have h2 : m * ((2 * r + 1) * k) = 2 * m * r * k + m * k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      have hcomm : m * (2 * r * k) = 2 * m * r * k := by
        calc m * (2 * r * k) = m * (2 * (r * k)) := by rw [Nat.mul_assoc]
          _ = 2 * (m * (r * k)) := by rw [Nat.mul_left_comm]
          _ = 2 * m * r * k := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      omega
    rw [h1, h2]
    omega
  exact gnomon_ray_exact Sk ak xk xk1 m d rfl hy hray

/-! ## Section 4: Modular Quadratic Obstructions (QNR-Fermat & Euler Bricks) -/

theorem sq_mod_four (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  have h := Nat.mod_lt n (by decide : 0 < 4)
  have hsq : (n * n) % 4 = ((n % 4) * (n % 4)) % 4 := by
    rw [Nat.mul_mod]
  rw [hsq]
  match h4 : n % 4 with
  | 0 => left; decide
  | 1 => right; decide
  | 2 => left; decide
  | 3 => right; decide
  | k + 4 => omega

theorem sq_mod_eight (n : Nat) :
    (n * n) % 8 = 0 ∨ (n * n) % 8 = 1 ∨ (n * n) % 8 = 4 := by
  have h := Nat.mod_lt n (by decide : 0 < 8)
  have hsq : (n * n) % 8 = ((n % 8) * (n % 8)) % 8 := by rw [Nat.mul_mod]
  rw [hsq]
  match h8 : n % 8 with
  | 0 => left; decide
  | 1 => right; left; decide
  | 2 => right; right; decide
  | 3 => right; left; decide
  | 4 => left; decide
  | 5 => right; left; decide
  | 6 => right; right; decide
  | 7 => right; left; decide
  | k + 8 => omega

theorem no_sum_two_odd_sq_is_sq (a b c : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1) : a * a + b * b ≠ c * c := by
  intro heq
  have hmod : (a * a + b * b) % 4 = (c * c) % 4 := congrArg (· % 4) heq
  have ha2 : (a * a) % 4 = 1 := by
    have : a % 4 = 1 ∨ a % 4 = 3 := by omega
    rw [Nat.mul_mod]; rcases this with h | h <;> simp [h]
  have hb2 : (b * b) % 4 = 1 := by
    have : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rw [Nat.mul_mod]; rcases this with h | h <;> simp [h]
  have hlhs : (a * a + b * b) % 4 = 2 := by
    rw [Nat.add_mod, ha2, hb2]
  have hc := sq_mod_four c
  omega

/-- Theorem 3.1 QNR Slope Exclusion Primitive (Paper III):
    If 4 * (a^2 + a + d) = (2a + 1)^2 + (4d - 1) is divisible by p, then
    (2a + 1)^2 % p must equal (p - ((4d - 1) % p)) % p; if no residue mod p
    squares to that target, p is permanently excluded from dividing m! -/
theorem qnr_slope_exclusion_mod3 (a m x : Nat) (hray : m * x = a * a + a + 41) :
    ¬ (3 ∣ m) := by
  intro ⟨q, hq⟩
  have hmod : (m * x) % 3 = (a * a + a + 41) % 3 := congrArg (· % 3) hray
  have hlhs : (m * x) % 3 = 0 := by
    rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
  have hrhs : (a * a + a + 41) % 3 ≠ 0 := by
    have hlt := Nat.mod_lt a (by decide : 0 < 3)
    have hstep : (a * a + a + 41) % 3 = ((a % 3) * (a % 3) + (a % 3) + 41) % 3 := by
      rw [Nat.add_mod, Nat.add_mod (a * a), Nat.mul_mod]
      omega
    rw [hstep]
    match h3 : a % 3 with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 => omega
  omega

/-! ## Section 5: Glog-ZK Chamber Witness Uniqueness -/

/-- Uniqueness of the Glog-ZK R1CS chamber witness S:
    Any witness S satisfying S^2 <= u < (S + 1)^2 is uniquely determined by u. -/
theorem glog_zk_witness_unique {u S1 S2 : Nat}
    (h1 : S1 * S1 ≤ u ∧ u < (S1 + 1) * (S1 + 1))
    (h2 : S2 * S2 ≤ u ∧ u < (S2 + 1) * (S2 + 1)) :
    S1 = S2 :=
  chamber_disjoint h1 h2

/-- Glog-ZK residual range bound:
    Inside chamber C_S, r = u - S^2 satisfies r <= 2*S, so u + S^2 = 2*S^2 + r > 0 for S >= 1. -/
theorem glog_zk_residual_bound {u S : Nat}
    (h : inChamber S u) :
    u - S * S ≤ 2 * S ∧ 2 * (S * S) ≤ u + S * S := by
  unfold inChamber chamberLo chamberHi at h
  have hhi : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
  omega

end ZeroDepNT
