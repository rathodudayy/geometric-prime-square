/-
  Geometric Prime Square (GPS) Framework — Standalone Verified Lean 4.36.0 Companion
  Zero external dependencies (Init-only), zero sorry statements.
-/
set_option linter.unusedVariables false
/-! Part I: Quadratic Chambers, M_S(n) Kernel, Hyperbolic Wedge, Plateau-Residual & Sieves -/

/- === Module merged cleanly into unified Part file === -/
/-!
  Oppermann's Conjecture and Quadratic Chamber Sieves:
  Discrete Laws, Buchstab Reduction, and a Lean 4 Formalization
  Author: Udaybhansinh Rathod (ORCID: 0009-0005-5042-4586)
  Zenodo DOI: 10.5281/zenodo.24932192

  Standalone Lean 4.36.0 formalization for "Oppermann's Conjecture and Quadratic
  Chamber Sieves: Discrete Laws, Buchstab Reduction, and a Lean 4 Formalization"
  (`OppermannChamberSieves.tex`).
  Zero external imports (Core Lean `Nat` / `List` only), zero custom axioms, zero `sorry`s.
-/

namespace OppermannChamberSieves

/-- Right chamber predicate: `n ∈ (S^2, S^2 + S]`. -/
def InRightChamber (S n : Nat) : Prop :=
  S * S < n ∧ n ≤ S * S + S

/-- 1-free odd product lattice membership: `n = a * b` with odd `a, b ≥ 3`. -/
def InOddProductLattice (n : Nat) : Prop :=
  ∃ a b : Nat, 3 ≤ a ∧ 3 ≤ b ∧ a % 2 = 1 ∧ b % 2 = 1 ∧ n = a * b

/-- Zone B balanced semiprime factorization `n = p * q ∈ (S^2, S^2 + S]`
    with `Z ≤ p ≤ S / 2` and `2 * S < q`. -/
def IsZoneBFactorization (S Z n p q : Nat) : Prop :=
  InRightChamber S n ∧ n = p * q ∧ Z ≤ p ∧ p ≤ S / 2 ∧ 2 * S < q

/-- Chamber Gate condition for an outer divisor `q > 2 * S`:
    `q ∤ S^2` and `q - (S^2 % q) ≤ S`. -/
def PassesChamberGate (S q : Nat) : Prop :=
  2 * S < q ∧ 0 < S * S % q ∧ q - S * S % q ≤ S

/-- Even-`k` Inception Shell condition:
    `p = S - a`, `q = S + a + 2 * m`, and `2 * m * (S - a) - a^2 = j` with `1 ≤ j ≤ S`. -/
def OnEvenGearShell (S j a m : Nat) : Prop :=
  1 ≤ j ∧ j ≤ S ∧ a < S ∧ a * a ≤ 2 * m * (S - a) ∧ 2 * m * (S - a) - a * a = j

theorem odd_product_lattice_odd {n : Nat} (h : InOddProductLattice n) : n % 2 = 1 := by
  rcases h with ⟨a, b, _, _, ha, hb, rfl⟩
  have ha_eq : a = 2 * (a / 2) + 1 := by omega
  have hb_eq : b = 2 * (b / 2) + 1 := by omega
  rw [ha_eq, hb_eq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  have h4 : 2 * (a / 2) * (2 * (b / 2)) = 2 * (2 * (a / 2) * (b / 2)) := by
    rw [Nat.mul_assoc, Nat.mul_comm (a / 2) (2 * (b / 2)), Nat.mul_assoc, Nat.mul_comm (b / 2) (a / 2), ← Nat.mul_assoc 2 (a / 2) (b / 2)]
  omega

theorem square_mod_two (S : Nat) : (S * S) % 2 = S % 2 := by
  have hdiv : 2 * (S / 2) + S % 2 = S := Nat.div_add_mod S 2
  rcases Nat.mod_two_eq_zero_or_one S with h0 | h1
  · have hS : S = 2 * (S / 2) := by omega
    have hsq : S * S = 2 * (2 * (S / 2) * (S / 2)) := by
      conv => lhs; rw [hS]
      rw [Nat.mul_assoc, Nat.mul_comm (S / 2) (2 * (S / 2)), Nat.mul_assoc]
    omega
  · have hS : S = 2 * (S / 2) + 1 := by omega
    have hsq : S * S = 2 * (2 * (S / 2) * (S / 2) + 2 * (S / 2)) + 1 := by
      conv => lhs; rw [hS]
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h4 : 2 * (S / 2) * (2 * (S / 2)) = 2 * (2 * (S / 2) * (S / 2)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (S / 2) (2 * (S / 2)), Nat.mul_assoc]
      omega
    omega

theorem right_endpoint_even (S : Nat) : (S * S + S) % 2 = 0 := by
  have h : (S * S) % 2 = S % 2 := square_mod_two S
  omega

def oddSlotList (b n : Nat) : List Nat :=
  (List.range n).filter (fun i => decide ((b + (i + 1)) % 2 = 1))

theorem oddSlotList_length_aux (b n : Nat) :
    (oddSlotList b n).length = if (b + 1) % 2 = 1 then (n + 1) / 2 else n / 2 := by
  induction n with
  | zero => simp [oddSlotList]
  | succ k ih =>
    unfold oddSlotList at ih ⊢
    rw [List.range_succ, List.filter_append]
    simp only [List.length_append, List.filter_cons, List.filter_nil]
    rw [ih]
    by_cases hb : (b + 1) % 2 = 1
    · simp only [hb, ↓reduceIte]
      by_cases hk : k % 2 = 0
      · have hpar : (b + (k + 1)) % 2 = 1 := by omega
        simp [hpar]; omega
      · have hpar : (b + (k + 1)) % 2 ≠ 1 := by omega
        simp [hpar]; omega
    · simp only [hb, ↓reduceIte]
      by_cases hk : k % 2 = 0
      · have hpar : (b + (k + 1)) % 2 ≠ 1 := by omega
        simp [hpar]; omega
      · have hpar : (b + (k + 1)) % 2 = 1 := by omega
        simp [hpar]; omega

/-- Exact odd-chamber slot count: `|O_S| = S / 2` for every `S : Nat` (even or odd). -/
theorem chamber_parity_card (S : Nat) :
    (S * S + S) % 2 = 0 ∧ (oddSlotList (S * S) S).length = S / 2 := by
  have hev : (S * S + S) % 2 = 0 := right_endpoint_even S
  have hsq : (S * S) % 2 = S % 2 := square_mod_two S
  refine ⟨hev, ?_⟩
  rw [oddSlotList_length_aux]
  by_cases hS : S % 2 = 0
  · have hb : (S * S + 1) % 2 = 1 := by omega
    simp only [hb, ↓reduceIte]
    omega
  · have hb : (S * S + 1) % 2 ≠ 1 := by omega
    simp only [hb, ↓reduceIte]

theorem outer_gear_at_most_one_hit (S q m1 m2 : Nat) (hq : S < q)
    (h1 : InRightChamber S (m1 * q)) (h2 : InRightChamber S (m2 * q)) :
    m1 = m2 := by
  rcases h1 with ⟨h1a, h1b⟩
  rcases h2 with ⟨h2a, h2b⟩
  by_cases hlt : m1 < m2
  · have hstep : m1 * q + q ≤ m2 * q := by
      have h1' : m1 + 1 ≤ m2 := hlt
      calc m1 * q + q = (m1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ m2 * q := Nat.mul_le_mul_right q h1'
    omega
  · by_cases hgt : m2 < m1
    · have hstep : m2 * q + q ≤ m1 * q := by
        have h2' : m2 + 1 ≤ m1 := hgt
        calc m2 * q + q = (m2 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ m1 * q := Nat.mul_le_mul_right q h2'
      omega
    · omega

theorem q_no_hit_of_dvd_S2 (S q m : Nat) (hq : S < q) (hdvd : S * S % q = 0) :
    ¬ InRightChamber S (m * q) := by
  intro ⟨ha, hb⟩
  have hdiv : S * S = q * (S * S / q) := by
    have := Nat.div_add_mod (S * S) q
    rw [hdvd, Nat.add_zero] at this
    exact this.symm
  have hm_gt : S * S / q < m := by
    cases Nat.lt_or_ge (S * S / q) m with
    | inl h => exact h
    | inr hle =>
      have : m * q ≤ (S * S / q) * q := Nat.mul_le_mul_right q hle
      rw [Nat.mul_comm (S * S / q) q, ← hdiv] at this
      omega
  have hmul : (S * S / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hm_gt
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S * S / q) q, ← hdiv] at hmul
  omega

theorem chamber_gate_hit_iff (S q m : Nat) (hq : S < q) (hrem : 0 < S * S % q) :
    InRightChamber S (m * q) ↔
      (m = S * S / q + 1 ∧ q - S * S % q ≤ S) := by
  have hq0 : 0 < q := by omega
  have hdiv : q * (S * S / q) + S * S % q = S * S := Nat.div_add_mod (S * S) q
  have hmod_lt : S * S % q < q := Nat.mod_lt (S * S) hq0
  have hlower : S * S < (S * S / q + 1) * q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S * S / q) q]
    omega
  constructor
  · intro ⟨ha, hb⟩
    have hm_gt : S * S / q < m := by
      cases Nat.lt_or_ge (S * S / q) m with
      | inl h => exact h
      | inr hle =>
        have : m * q ≤ (S * S / q) * q := Nat.mul_le_mul_right q hle
        rw [Nat.mul_comm (S * S / q) q] at this
        omega
    have hm_lt : m < S * S / q + 2 := by
      cases Nat.lt_or_ge m (S * S / q + 2) with
      | inl h => exact h
      | inr hge =>
        have h1 : (S * S / q + 2) * q ≤ m * q := Nat.mul_le_mul_right q hge
        rw [Nat.add_mul, Nat.mul_comm (S * S / q) q] at h1
        omega
    have hm_eq : m = S * S / q + 1 := by omega
    refine ⟨hm_eq, ?_⟩
    rw [hm_eq, Nat.add_mul, Nat.one_mul, Nat.mul_comm (S * S / q) q] at hb
    omega
  · intro ⟨hm_eq, hgate⟩
    subst hm_eq
    refine ⟨hlower, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S * S / q) q]
    omega

theorem zoneB_iff_chamber_gate (S p q : Nat)
    (hq : 2 * S < q) (hq_ndvd : S * S % q ≠ 0) :
    InRightChamber S (p * q) ↔ PassesChamberGate S q ∧ p = S * S / q + 1 := by
  have hS_lt_q : S < q := by omega
  have hrem : 0 < S * S % q := Nat.pos_of_ne_zero hq_ndvd
  have hiff := chamber_gate_hit_iff S q p hS_lt_q hrem
  constructor
  · intro h
    rcases hiff.mp h with ⟨hp, hgate⟩
    exact ⟨⟨hq, hrem, hgate⟩, hp⟩
  · rintro ⟨⟨_, _, hgate⟩, hp⟩
    exact hiff.mpr ⟨hp, hgate⟩

theorem chamber_gate_offset_eq (S q : Nat) (hq : 0 < q) :
    (S * S / q + 1) * q - S * S = q - S * S % q := by
  have hdiv : q * (S * S / q) + S * S % q = S * S := Nat.div_add_mod (S * S) q
  have hmod_lt : S * S % q < q := Nat.mod_lt (S * S) hq
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (S * S / q) q]
  omega

theorem gear_shell_eq (S a k : Nat) (ha : a ≤ S) :
    (S - a) * (S + a + k) + a * a = S * S + k * (S - a) := by
  have hSa : S - a + a = S := Nat.sub_add_cancel ha
  have h1 : (S - a) * (S + a + k) = (S - a) * (S + a) + (S - a) * k :=
    Nat.mul_add (S - a) (S + a) k
  have h2 : (S - a) * (S + a) + a * a = S * S := by
    conv => rhs; rw [← hSa]
    conv => lhs; arg 1; arg 2; arg 1; rw [← hSa]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm a (S - a)]
    omega
  rw [h1, Nat.mul_comm (S - a) k]
  omega

theorem even_shell_identity (S j a m : Nat) (ha : a ≤ S) (hsub : a * a ≤ 2 * m * (S - a)) :
    (S - a) * (S + a + 2 * m) = S * S + j ↔ 2 * m * (S - a) - a * a = j := by
  have h := gear_shell_eq S a (2 * m) ha
  omega

theorem gear_shell_goldbach_sum (S a k : Nat) (_ha : a ≤ S) :
    (S - a) + (S + a + k) = 2 * S + k := by
  omega

theorem gear_shell_universal_even_k (S a k : Nat) (ha : a ≤ S)
    (hp : (S - a) % 2 = 1) (hq : (S + a + k) % 2 = 1) :
    k % 2 = 0 := by
  have _hsum : (S - a) + (S + a + k) = 2 * S + k := gear_shell_goldbach_sum S a k ha
  omega

theorem gear_shell_bounds_iff (S a k : Nat) (ha : a ≤ S) :
    InRightChamber S ((S - a) * (S + a + k)) ↔
      (a * a + 1 ≤ k * (S - a) ∧ k * (S - a) ≤ a * a + S) := by
  have h := gear_shell_eq S a k ha
  unfold InRightChamber
  omega

theorem gear_shell_hi_disjoint (S a k1 k2 : Nat) (_ha : a ≤ S)
    (hhi : S < 2 * (S - a))
    (he1 : k1 % 2 = 0) (he2 : k2 % 2 = 0)
    (hb1 : a * a + 1 ≤ k1 * (S - a) ∧ k1 * (S - a) ≤ a * a + S)
    (hb2 : a * a + 1 ≤ k2 * (S - a) ∧ k2 * (S - a) ≤ a * a + S) :
    k1 = k2 := by
  by_cases hlt : k1 < k2
  · have h2 : k1 + 2 ≤ k2 := by omega
    have hmul : (k1 + 2) * (S - a) ≤ k2 * (S - a) := Nat.mul_le_mul_right (S - a) h2
    rw [Nat.add_mul] at hmul
    omega
  · by_cases hgt : k2 < k1
    · have h2 : k2 + 2 ≤ k1 := by omega
      have hmul : (k2 + 2) * (S - a) ≤ k1 * (S - a) := Nat.mul_le_mul_right (S - a) h2
      rw [Nat.add_mul] at hmul
      omega
    · omega

/-- Uniqueness of the Zone B solution `a(m)` on each fixed even shell `2m > S`:
    stepping `a -> a + 1` drops `2m(S - a) - a^2` by `2m + 2a + 1 > S`. -/
theorem even_shell_at_most_one_a (S m a1 a2 j1 j2 : Nat)
    (hm : S < 2 * m)
    (h1 : OnEvenGearShell S j1 a1 m) (h2 : OnEvenGearShell S j2 a2 m) :
    a1 = a2 := by
  rcases h1 with ⟨hj1_lo, hj1_hi, ha1, hsub1, heq1⟩
  rcases h2 with ⟨hj2_lo, hj2_hi, ha2, hsub2, heq2⟩
  have hrel : ∀ x y : Nat, x < y → y < S →
      2 * m * (S - y) + 2 * m ≤ 2 * m * (S - x) := by
    intro x y hxy hy
    have hle : S - y + 1 ≤ S - x := by omega
    have hmul := Nat.mul_le_mul_left (2 * m) hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    exact hmul
  by_cases hlt : a1 < a2
  · have hdrop := hrel a1 a2 hlt ha2
    have hsq : a1 * a1 ≤ a2 * a2 := Nat.mul_le_mul (Nat.le_of_lt hlt) (Nat.le_of_lt hlt)
    omega
  · by_cases hgt : a2 < a1
    · have hdrop := hrel a2 a1 hgt ha1
      have hsq : a2 * a2 ≤ a1 * a1 := Nat.mul_le_mul (Nat.le_of_lt hgt) (Nat.le_of_lt hgt)
      omega
    · omega

/-- One-dimensional `(m, v)` difference-of-squares equivalence for Even-`k` Shells (`v = a + m`). -/
theorem mv_difference_of_squares (S a m : Nat) (ha : a ≤ S) :
    let v := a + m
    S + m - v = S - a ∧
    S + m + v = S + a + 2 * m ∧
    (S - a) * (S + a + 2 * m) + v * v = (S + m) * (S + m) := by
  dsimp
  have h1 : S + m - (a + m) = S - a := by omega
  have h2 : S + m + (a + m) = S + a + 2 * m := by omega
  have hgs := gear_shell_eq S a (2 * m) ha
  have hv2 : (a + m) * (a + m) = a * a + 2 * (a * m) + m * m := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m a]
    omega
  have hSm2 : (S + m) * (S + m) = S * S + 2 * (S * m) + m * m := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm m S]
    omega
  have h2mS : 2 * m * (S - a) + 2 * (a * m) = 2 * (S * m) := by
    have hSa : S - a + a = S := Nat.sub_add_cancel ha
    calc 2 * m * (S - a) + 2 * (a * m)
        = 2 * m * (S - a) + 2 * m * a := by rw [Nat.mul_comm a m, ← Nat.mul_assoc 2 m a]
      _ = 2 * m * (S - a + a) := by rw [← Nat.mul_add]
      _ = 2 * m * S := by rw [hSa]
      _ = 2 * (S * m) := by rw [Nat.mul_assoc, Nat.mul_comm m S]
  refine ⟨h1, h2, ?_⟩
  omega

/-- At most one integer `v` lies in the right-chamber square band `A - S ≤ v^2 < A`
    whenever `A > 2 * S^2` and `S ≥ 1` (since `2 * v + 1 > S`). -/
theorem mv_unique_in_chamber (S A v1 v2 : Nat) (hS : 1 ≤ S)
    (hA : 2 * (S * S) < A)
    (h1 : A - S ≤ v1 * v1 ∧ v1 * v1 < A)
    (h2 : A - S ≤ v2 * v2 ∧ v2 * v2 < A) :
    v1 = v2 := by
  have hv_gt : ∀ v : Nat, A - S ≤ v * v → S < 2 * v + 1 := by
    intro v hv
    by_cases hle : 2 * v + 1 ≤ S
    · have h2v : 2 * v ≤ S := by omega
      have hmul := Nat.mul_le_mul h2v h2v
      have h4 : (2 * v) * (2 * v) = 4 * (v * v) := by
        rw [Nat.mul_assoc 2 v (2 * v), Nat.mul_comm v (2 * v), Nat.mul_assoc 2 2 (v * v)]
        rw [Nat.mul_assoc 2 v v]
      have hS_le_S2 : S ≤ S * S := Nat.le_mul_self S
      omega
    · omega
  by_cases hlt : v1 < v2
  · have hsucc : v1 + 1 ≤ v2 := hlt
    have hsq : (v1 + 1) * (v1 + 1) ≤ v2 * v2 := Nat.mul_le_mul hsucc hsucc
    have hexp : (v1 + 1) * (v1 + 1) = v1 * v1 + (2 * v1 + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hbig := hv_gt v1 h1.1
    omega
  · by_cases hgt : v2 < v1
    · have hsucc : v2 + 1 ≤ v1 := hgt
      have hsq : (v2 + 1) * (v2 + 1) ≤ v1 * v1 := Nat.mul_le_mul hsucc hsucc
      have hexp : (v2 + 1) * (v2 + 1) = v2 * v2 + (2 * v2 + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hbig := hv_gt v2 h2.1
      omega
    · omega

def m0Count : List Nat → Nat
  | [] => 0
  | w :: ws => (if w = 0 then 1 else 0) + m0Count ws

def m1Count : List Nat → Nat
  | [] => 0
  | w :: ws => (if w = 1 then 1 else 0) + m1Count ws

def mGe2Count : List Nat → Nat
  | [] => 0
  | w :: ws => (if 2 ≤ w then 1 else 0) + mGe2Count ws

def totalHits : List Nat → Nat
  | [] => 0
  | w :: ws => w + totalHits ws

def hitsGe2 : List Nat → Nat
  | [] => 0
  | w :: ws => (if 2 ≤ w then w else 0) + hitsGe2 ws

def surplusHits : List Nat → Nat
  | [] => 0
  | w :: ws => (if 2 ≤ w then w - 1 else 0) + surplusHits ws

def pairEnergy : List Nat → Nat
  | [] => 0
  | w :: ws => w * (w - 1) + pairEnergy ws

theorem multiplicity_slot_conservation (ws : List Nat) :
    m0Count ws + m1Count ws + mGe2Count ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with _ | _ | w' <;>
      simp [m0Count, m1Count, mGe2Count, List.length_cons] at * <;> omega

theorem multiplicity_hit_conservation (ws : List Nat) :
    m1Count ws + hitsGe2 ws = totalHits ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with _ | _ | w' <;>
      simp [m1Count, hitsGe2, totalHits] at * <;> omega

theorem multiplicity_void_identity (ws : List Nat) :
    m0Count ws + totalHits ws = ws.length + surplusHits ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rcases w with _ | _ | w' <;>
      simp [m0Count, totalHits, List.length_cons, surplusHits] at * <;> omega

theorem multiplicity_surplus_le_half_E2 (ws : List Nat) :
    2 * surplusHits ws ≤ pairEnergy ws := by
  induction ws with
  | nil => simp [surplusHits, pairEnergy]
  | cons w ws ih =>
    rcases w with _ | _ | w'
    · simp [surplusHits, pairEnergy]; exact ih
    · simp [surplusHits, pairEnergy]; exact ih
    · simp only [surplusHits, pairEnergy]
      have hge : 2 ≤ Nat.succ (Nat.succ w') := by omega
      have h1 : (if 2 ≤ Nat.succ (Nat.succ w') then Nat.succ (Nat.succ w') - 1 else 0) = w' + 1 := by simp
      have h2 : 2 * (w' + 1) ≤ (w' + 2) * (w' + 1) := Nat.mul_le_mul_right (w' + 1) hge
      have h3 : Nat.succ (Nat.succ w') * (Nat.succ (Nat.succ w') - 1) = (w' + 2) * (w' + 1) := by rfl
      rw [h1, h3]
      omega

end OppermannChamberSieves


/- === Module merged cleanly into unified Part file === -/
/-
  HyperbolicWedgeGeometry.lean — Standalone Lean 4.36.0 Module (GPS Paper IX / Master Extensions)
  Formalizes the Unified Square-Frame <-> Reflected-Diamond W_S Geometry:
    1. Square-Frame (a, h) <-> Reflected-Diamond (x, y) <-> Hyperbolic (u, v) Coordinate Identities
    2. W_S Double-Primality, Zero Multi-Hits, gcd(x, y) = 1, & Exact (3|x) XOR (3|y) Lock
    3. W_S Convex-Arc Monotonicity (det = x1*y2 - x2*y1 > 0) & Non-Attacking Uniqueness
    4. Near-Pythagorean Law (0 < x - sqrt(S^2 + y^2) < 1/2 in exact square inequalities) & Branch Bounds
    5. Ray Span Bounds & Exact Circle-Hyperbola Identity (2*W_{S,1} - N_circle = P_1 + 2*C_{3x3})
  Author: Udaybhansinh Rathod (ORCID: 0009-0005-5042-4586)
  Lean Version: Standalone Lean 4.36.0 (0 external imports, 0 sorry, 0 custom axioms)
-/

namespace HyperbolicWedgeGeometry

/-! ============================================================================
    SECTION 1: Coordinate Bijection (Square-Frame <-> Diamond <-> Hyperbola)
    ============================================================================ -/

/-- Standard hyperbola identity `x^2 - y^2 = (x - y)(x + y)` in `Nat` for `y ≤ x`. -/
theorem diamond_sq_diff_eq_uv (x y : Nat) (hy : y ≤ x) :
    x * x - y * y = (x - y) * (x + y) := by
  have hx : x = (x - y) + y := by omega
  have h1 : x * x = (x - y) * (x - y) + 2 * ((x - y) * y) + y * y := by
    calc x * x
        = ((x - y) + y) * ((x - y) + y) := by rw [← hx]
      _ = ((x - y) + y) * (x - y) + ((x - y) + y) * y := Nat.mul_add _ _ _
      _ = (x - y) * (x - y) + y * (x - y) + ((x - y) * y + y * y) := by
            rw [Nat.add_mul, Nat.add_mul]
      _ = (x - y) * (x - y) + 2 * ((x - y) * y) + y * y := by
            rw [Nat.mul_comm y (x - y)]; omega
  have h2 : (x - y) * (x + y) = (x - y) * (x - y) + 2 * ((x - y) * y) := by
    have hxy : x + y = (x - y) + 2 * y := by omega
    rw [hxy, Nat.mul_add, Nat.mul_left_comm (x - y) 2 y]
  omega

/-- Square-Frame `(a, h)` equals Reflected-Diamond `(x, y) = (S + h, a + h)` and `(u, v)`. -/
theorem square_frame_eq_diamond (S a h : Nat) (ha : a ≤ S) :
    (S + h) * (S + h) - (a + h) * (a + h) = (S - a) * (S + a + 2 * h) := by
  have hy : a + h ≤ S + h := by omega
  rw [diamond_sq_diff_eq_uv (S + h) (a + h) hy]
  have hu : (S + h) - (a + h) = S - a := by omega
  have hv : (S + h) + (a + h) = S + a + 2 * h := by omega
  rw [hu, hv]

/-- Exact `h^2` cancellation along the left wedge wall `u = x - y = Z` (`a = S - Z`). -/
theorem wedge_h_max_cancellation (S Z h : Nat) (hZ : Z ≤ S) :
    (S + h) * (S + h) - (h + S - Z) * (h + S - Z) = Z * (2 * h + 2 * S - Z) := by
  have heq : h + S - Z = (S - Z) + h := by omega
  rw [heq, square_frame_eq_diamond S (S - Z) h (Nat.sub_le S Z)]
  have hu : S - (S - Z) = Z := by omega
  have hv : S + (S - Z) + 2 * h = 2 * h + 2 * S - Z := by omega
  rw [hu, hv]

/-- If `x^2 - y^2` is odd (`y ≤ x`), then `x + y` and `x - y` are both odd. -/
theorem diamond_parity_match (x y : Nat) (hy : y ≤ x)
    (hodd : (x * x - y * y) % 2 = 1) :
    (x + y) % 2 = 1 ∧ (x - y) % 2 = 1 := by
  rw [diamond_sq_diff_eq_uv x y hy] at hodd
  have hm : ((x - y) % 2) * ((x + y) % 2) % 2 = 1 := by
    simpa [Nat.mul_mod] using hodd
  rcases Nat.mod_two_eq_zero_or_one (x - y) with hu0 | hu1 <;>
  rcases Nat.mod_two_eq_zero_or_one (x + y) with hv0 | hv1 <;>
  simp_all

/-! ============================================================================
    SECTION 2: W_S Double-Primality, Zero Multi-Hits, gcd(x,y)=1, & Mod-3 Lock
    ============================================================================ -/

/-- Elementary primality predicate for natural numbers `n ≥ 2`. -/
def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, 2 ≤ d → d < n → ¬ (d ∣ n)

/-- Predicate asserting `n` has no integer divisor `d` with `2 ≤ d ≤ Z`. -/
def HasNoSmallFactor (Z n : Nat) : Prop :=
  ∀ d : Nat, 2 ≤ d → d ≤ Z → ¬ (d ∣ n)

private theorem no_small_sq_div_implies_prime (n : Nat) (hn : 2 ≤ n)
    (hno : ∀ d : Nat, 2 ≤ d → d * d ≤ n → ¬ (d ∣ n)) : IsPrime n := by
  refine ⟨hn, ?_⟩
  intro d hd2 hdlt hdvd
  rcases hdvd with ⟨q, hq⟩
  have hq2 : 2 ≤ q := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hq; omega
    · by_cases hq1 : q = 1
      · rw [hq1, Nat.mul_one] at hq; omega
      · omega
  by_cases hdq : d ≤ q
  · have hm := Nat.mul_le_mul_left d hdq
    rw [← hq] at hm
    exact hno d hd2 hm ⟨q, hq⟩
  · have hqd : q ≤ d := by omega
    have hm := Nat.mul_le_mul_left q hqd
    rw [Nat.mul_comm q d, ← hq] at hm
    exact hno q hq2 hm ⟨d, by rw [hq, Nat.mul_comm]⟩

/-- Any divisor `u > Z` of `n ≤ S^2 + S < (Z + 1)^3` forces cofactor `v < (Z + 1)^2`. -/
theorem wedge_cofactor_lt_sq_succ (S Z u v : Nat)
    (hcube : S * S + S < (Z + 1) * (Z + 1) * (Z + 1))
    (hu : Z < u) (huv : u * v ≤ S * S + S) :
    v < (Z + 1) * (Z + 1) := by
  by_cases hlt : v < (Z + 1) * (Z + 1)
  · exact hlt
  · exfalso
    have hle : (Z + 1) * (Z + 1) ≤ v := by omega
    have hu1 : Z + 1 ≤ u := by omega
    have hm := Nat.mul_le_mul hu1 hle
    rw [← Nat.mul_assoc] at hm
    omega

/-- Automatic Double-Primality in `W_S`: dodging small factors `≤ Z` inside the wedge forces BOTH `u` and `v` prime. -/
theorem wedge_uv_both_prime_of_no_small_divisor (S Z u v : Nat)
    (hZ : 1 ≤ Z)
    (hcube : S * S + S < (Z + 1) * (Z + 1) * (Z + 1))
    (huZ : Z < u) (huS : u ≤ S)
    (hlow : S * S < u * v) (huv : u * v ≤ S * S + S)
    (hnoU : HasNoSmallFactor Z u) (hnoV : HasNoSmallFactor Z v) :
    IsPrime u ∧ IsPrime v := by
  have hu2 : 2 ≤ u := by omega
  have hv_gt_S : S < v := by
    by_cases hv : S < v
    · exact hv
    · exfalso
      have h1 : u * v ≤ S * S := Nat.mul_le_mul huS (by omega)
      omega
  have hv2 : 2 ≤ v := by omega
  have hv_lt : v < (Z + 1) * (Z + 1) := wedge_cofactor_lt_sq_succ S Z u v hcube huZ huv
  have hS_lt_sq : S < (Z + 1) * (Z + 1) := by
    by_cases hlt : S < (Z + 1) * (Z + 1)
    · exact hlt
    · exfalso
      have hsq : (Z + 1) * (Z + 1) ≤ S := by omega
      have hZ1_le_S : Z + 1 ≤ S := by
        have h1 : Z + 1 ≤ (Z + 1) * (Z + 1) := Nat.le_mul_self (Z + 1)
        omega
      have hc1 : (Z + 1) * (Z + 1) * (Z + 1) ≤ S * (Z + 1) :=
        Nat.mul_le_mul_right (Z + 1) hsq
      have hc2 : S * (Z + 1) ≤ S * S := Nat.mul_le_mul_left S hZ1_le_S
      omega
  constructor
  · apply no_small_sq_div_implies_prime u hu2
    intro d hd2 hdsq hdvd
    have hd_le_Z : d ≤ Z := by
      by_cases hdz : d ≤ Z
      · exact hdz
      · exfalso
        have hm := Nat.mul_le_mul (by omega : Z + 1 ≤ d) (by omega : Z + 1 ≤ d)
        omega
    exact hnoU d hd2 hd_le_Z hdvd
  · apply no_small_sq_div_implies_prime v hv2
    intro d hd2 hdsq hdvd
    have hd_le_Z : d ≤ Z := by
      by_cases hdz : d ≤ Z
      · exact hdz
      · exfalso
        have hm := Nat.mul_le_mul (by omega : Z + 1 ≤ d) (by omega : Z + 1 ≤ d)
        omega
    exact hnoV d hd2 hd_le_Z hdvd

/-- Zero Multi-Hit Theorem in `W_S`: no `n` in `(S^2, S^2+S]` dodging `≤ Z` can have two distinct divisors `Z < u1 < u2 ≤ S`. -/
theorem wedge_zero_multi_hit (S Z n u1 u2 : Nat)
    (hZ : 1 ≤ Z)
    (hcube : S * S + S < (Z + 1) * (Z + 1) * (Z + 1))
    (hlo : S * S < n) (hhi : n ≤ S * S + S)
    (hnoN : HasNoSmallFactor Z n)
    (hu1Z : Z < u1) (hu12 : u1 < u2) (hu2S : u2 ≤ S)
    (hd1 : u1 ∣ n) (hd2 : u2 ∣ n) : False := by
  rcases hd1 with ⟨v1, hv1⟩
  have hnoU1 : HasNoSmallFactor Z u1 := fun d hd2' hdz hdu =>
    hnoN d hd2' hdz (Nat.dvd_trans hdu ⟨v1, hv1⟩)
  have hnoV1 : HasNoSmallFactor Z v1 := fun d hd2' hdz hdv =>
    hnoN d hd2' hdz (Nat.dvd_trans hdv ⟨u1, by rw [hv1, Nat.mul_comm]⟩)
  have hpr1 : IsPrime u1 ∧ IsPrime v1 :=
    wedge_uv_both_prime_of_no_small_divisor S Z u1 v1 hZ hcube hu1Z (by omega)
      (by rw [← hv1]; exact hlo) (by rw [← hv1]; exact hhi) hnoU1 hnoV1
  rcases hd2 with ⟨v2, hv2⟩
  have hnoU2 : HasNoSmallFactor Z u2 := fun d hd2' hdz hdu =>
    hnoN d hd2' hdz (Nat.dvd_trans hdu ⟨v2, hv2⟩)
  have hnoV2 : HasNoSmallFactor Z v2 := fun d hd2' hdz hdv =>
    hnoN d hd2' hdz (Nat.dvd_trans hdv ⟨u2, by rw [hv2, Nat.mul_comm]⟩)
  have hpr2 : IsPrime u2 ∧ IsPrime v2 :=
    wedge_uv_both_prime_of_no_small_divisor S Z u2 v2 hZ hcube (by omega) hu2S
      (by rw [← hv2]; exact hlo) (by rw [← hv2]; exact hhi) hnoU2 hnoV2
  have hv1_gt_S : S < v1 := by
    by_cases hv : S < v1
    · exact hv
    · exfalso
      have hm := Nat.mul_le_mul (by omega : u1 ≤ S) (by omega : v1 ≤ S)
      omega
  have hgcd1 : Nat.gcd u2 u1 = 1 := by
    have hd_u2 : Nat.gcd u2 u1 ∣ u2 := Nat.gcd_dvd_left u2 u1
    have hd_u1 : Nat.gcd u2 u1 ∣ u1 := Nat.gcd_dvd_right u2 u1
    have hle_u1 : Nat.gcd u2 u1 ≤ u1 := Nat.le_of_dvd (by omega) hd_u1
    have hlt_u2 : Nat.gcd u2 u1 < u2 := by omega
    by_cases heq1 : Nat.gcd u2 u1 = 1
    · exact heq1
    · exfalso
      have hpos : 0 < Nat.gcd u2 u1 := Nat.gcd_pos_of_pos_left u1 (by omega)
      exact hpr2.1.2 (Nat.gcd u2 u1) (by omega) hlt_u2 hd_u2
  have hcop : Nat.Coprime u2 u1 := hgcd1
  have hu2_dvd_v1 : u2 ∣ v1 := hcop.dvd_of_dvd_mul_left (by rw [← hv1]; exact ⟨v2, hv2⟩)
  exact hpr1.2.2 u2 hpr2.1.1 (by omega : u2 < v1) hu2_dvd_v1

/-- Every `W_S` composite lattice point `(x, y)` satisfies `gcd(x, y) = 1` when `x - y = p1 < p2 = x + y` are odd primes. -/
theorem wedge_xy_coprime_of_distinct_primes (x y p1 p2 : Nat)
    (hy : y ≤ x) (hsub : x - y = p1) (hadd : x + y = p2)
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hlt : p1 < p2) :
    Nat.gcd x y = 1 := by
  have hgx : Nat.gcd x y ∣ x := Nat.gcd_dvd_left x y
  have hgy : Nat.gcd x y ∣ y := Nat.gcd_dvd_right x y
  have hgp1 : Nat.gcd x y ∣ p1 := by rw [← hsub]; exact Nat.dvd_sub hgx hgy
  have hgp2 : Nat.gcd x y ∣ p2 := by rw [← hadd]; exact Nat.dvd_add hgx hgy
  have hg_pos : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left y (by omega)
  by_cases heq1 : Nat.gcd x y = 1
  · exact heq1
  · exfalso
    have hg2 : 2 ≤ Nat.gcd x y := by omega
    have hp1_pos : 0 < p1 := by have := hp1.1; omega
    have hg_le_p1 : Nat.gcd x y ≤ p1 := Nat.le_of_dvd hp1_pos hgp1
    have hne_lt : ¬ (Nat.gcd x y < p1) := fun hlt1 => hp1.2 (Nat.gcd x y) hg2 hlt1 hgp1
    have hg_eq : Nat.gcd x y = p1 := by omega
    rw [hg_eq] at hgp2
    exact hp2.2 p1 hp1.1 hlt hgp2

/-- Exact `(3 | x) XOR (3 | y)` Lock: if `3 ∤ (x^2 - y^2)` (`y ≤ x`), then exactly one of `x, y` is divisible by `3`. -/
theorem wedge_mod3_xor (x y : Nat) (hy : y ≤ x)
    (hndvd : (x * x - y * y) % 3 ≠ 0) :
    (x % 3 = 0 ∧ y % 3 ≠ 0) ∨ (x % 3 ≠ 0 ∧ y % 3 = 0) := by
  have h_sub_mod : ((x - y) * (x + y)) % 3 ≠ 0 := by
    rw [← diamond_sq_diff_eq_uv x y hy]
    exact hndvd
  have hdiv_iff : ∀ a b : Nat, 3 ∣ a * b → a % 3 = 0 ∨ b % 3 = 0 := by
    intro a b hd
    have hmod : ((a % 3) * (b % 3)) % 3 = 0 := by
      rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd hd
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
    rcases ha with ha0 | ha1 | ha2 <;> rcases hb with hb0 | hb1 | hb2 <;> simp_all
  by_cases hx0 : x % 3 = 0
  · by_cases hy0 : y % 3 = 0
    · exfalso
      have hdx : 3 ∣ x * x := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hx0) (Nat.dvd_mul_right x x)
      have hdy : 3 ∣ y * y := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hy0) (Nat.dvd_mul_right y y)
      have hds : 3 ∣ x * x - y * y := Nat.dvd_sub hdx hdy
      exact hndvd (Nat.mod_eq_zero_of_dvd hds)
    · exact Or.inl ⟨hx0, hy0⟩
  · by_cases hy0 : y % 3 = 0
    · exact Or.inr ⟨hx0, hy0⟩
    · exfalso
      have hx_rem : x % 3 = 1 ∨ x % 3 = 2 := by omega
      have hy_rem : y % 3 = 1 ∨ y % 3 = 2 := by omega
      have hx_eq : x = 3 * (x / 3) + x % 3 := (Nat.div_add_mod x 3).symm
      have hy_eq : y = 3 * (y / 3) + y % 3 := (Nat.div_add_mod y 3).symm
      have h3_div : (x - y) % 3 = 0 ∨ (x + y) % 3 = 0 := by omega
      rcases h3_div with hsub | hadd
      · have hd : 3 ∣ (x - y) * (x + y) :=
          Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hsub) (Nat.dvd_mul_right (x - y) (x + y))
        exact h_sub_mod (Nat.mod_eq_zero_of_dvd hd)
      · have hd : 3 ∣ (x - y) * (x + y) :=
          Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hadd) (Nat.dvd_mul_left (x + y) (x - y))
        exact h_sub_mod (Nat.mod_eq_zero_of_dvd hd)

/-! ============================================================================
    SECTION 3: W_S Convex-Arc Monotonicity (det > 0) & Non-Attacking Uniqueness
    ============================================================================ -/

/-- Strict Height Monotonicity (`x1 < x2 → y1 < y2`) inside `(S^2, S^2 + S]`. -/
theorem wedge_height_strict_mono (S x1 y1 x2 y2 : Nat)
    (hy1 : y1 ≤ x1) (_hy2 : y2 ≤ x2)
    (h1_lo : S * S < x1 * x1 - y1 * y1)
    (h2_hi : x2 * x2 - y2 * y2 ≤ S * S + S)
    (hx_lt : x1 < x2) : y1 < y2 := by
  by_cases hlt : y1 < y2
  · exact hlt
  · exfalso
    have hy21 : y2 ≤ y1 := by omega
    have hx_gt_S : S < x1 := by
      have hxsq : S * S < x1 * x1 := by omega
      by_cases hgt : S < x1
      · exact hgt
      · exfalso
        have hm := Nat.mul_le_mul (by omega : x1 ≤ S) (by omega : x1 ≤ S)
        omega
    have hy2_sq : y2 * y2 ≤ y1 * y1 := Nat.mul_le_mul hy21 hy21
    have hx1_sq : (x1 + 1) * (x1 + 1) ≤ x2 * x2 := Nat.mul_le_mul (by omega) (by omega)
    have hexp : (x1 + 1) * (x1 + 1) = x1 * x1 + 2 * x1 + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

/-- Exact identity `2 * (x1*y2 - x2*y1) = (x1 - y1)*(x2 + y2) - (x2 - y2)*(x1 + y1)` in `Int`. -/
theorem wedge_det_twice_eq (x1 y1 x2 y2 : Int) :
    2 * (x1 * y2 - x2 * y1) = (x1 - y1) * (x2 + y2) - (x2 - y2) * (x1 + y1) := by
  have h1 : (x1 - y1) * (x2 + y2) = x1 * x2 + x1 * y2 - y1 * x2 - y1 * y2 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (x2 - y2) * (x1 + y1) = x2 * x1 + x2 * y1 - y2 * x1 - y2 * y1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1, h2]
  have hc1 : x1 * x2 = x2 * x1 := Int.mul_comm x1 x2
  have hc2 : y1 * y2 = y2 * y1 := Int.mul_comm y1 y2
  have hc3 : y1 * x2 = x2 * y1 := Int.mul_comm y1 x2
  have hc4 : y2 * x1 = x1 * y2 := Int.mul_comm y2 x1
  omega

/-- Same-ray determinant positivity (`u1 = u2 > 0`, `v1 < v2` implies `x1 * y2 > x2 * y1`). -/
theorem wedge_det_pos_same_ray (x1 y1 x2 y2 : Nat)
    (hy1 : y1 ≤ x1) (hy2 : y2 ≤ x2)
    (hu_pos : 0 < x1 - y1) (hu_eq : x1 - y1 = x2 - y2) (hv_lt : x1 + y1 < x2 + y2) :
    x2 * y1 < x1 * y2 := by
  have hdet : (2 : Int) * ((x1 : Int) * y2 - (x2 : Int) * y1) =
      ((x1 - y1 : Nat) : Int) * ((x2 + y2 : Nat) : Int) -
      ((x2 - y2 : Nat) : Int) * ((x1 + y1 : Nat) : Int) := by
    have h0 := wedge_det_twice_eq x1 y1 x2 y2
    have ha1 : ((x1 - y1 : Nat) : Int) = (x1 : Int) - y1 := Int.ofNat_sub hy1
    have ha2 : ((x2 - y2 : Nat) : Int) = (x2 : Int) - y2 := Int.ofNat_sub hy2
    rw [ha1, ha2]
    exact h0
  rw [hu_eq] at hdet
  have hpos : (0 : Int) < ((x2 - y2 : Nat) : Int) * (((x2 + y2 : Nat) : Int) - ((x1 + y1 : Nat) : Int)) := by
    apply Int.mul_pos <;> omega
  have hid : ((x2 - y2 : Nat) : Int) * ((x2 + y2 : Nat) : Int) - ((x2 - y2 : Nat) : Int) * ((x1 + y1 : Nat) : Int) =
      ((x2 - y2 : Nat) : Int) * (((x2 + y2 : Nat) : Int) - ((x1 + y1 : Nat) : Int)) := by
    rw [Int.mul_sub]
  omega

/-- Key `u`-Drop Determinant Theorem: `u2 + 2 ≤ u1` and `u2 ≤ S` inside `(S^2, S^2+S]` forces `u1 * v2 > u2 * v1`. -/
theorem wedge_det_pos_strict_u_drop (S u1 v1 u2 v2 : Nat)
    (hS : 1 ≤ S)
    (h1_hi : u1 * v1 ≤ S * S + S)
    (h2_lo : S * S < u2 * v2)
    (hu_drop : u2 + 2 ≤ u1) (hu2_le : u2 ≤ S) :
    u2 * v1 < u1 * v2 := by
  have hu2_pos : 0 < u2 := by
    by_cases hp : 0 < u2
    · exact hp
    · exfalso
      have hz : u2 = 0 := by omega
      rw [hz, Nat.zero_mul] at h2_lo; omega
  have hu1_pos : 0 < u1 := by omega
  have h_lhs : (u2 + 2) * (u2 + 2) * (S * S + 1) ≤ u1 * u1 * (u2 * v2) :=
    Nat.mul_le_mul (Nat.mul_le_mul hu_drop hu_drop) (by omega)
  have h_rhs : u2 * u2 * (u1 * v1) ≤ u2 * u2 * (S * S + S) :=
    Nat.mul_le_mul_left (u2 * u2) h1_hi
  have h_mid : u2 * u2 * (S * S + S) < (u2 + 2) * (u2 + 2) * (S * S + 1) := by
    have h_u2S : u2 * (u2 * S) ≤ u2 * (S * S) :=
      Nat.mul_le_mul_left u2 (Nat.mul_le_mul_right S hu2_le)
    have h_l : (u2 + 2) * (u2 + 2) = u2 * u2 + 4 * u2 + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h_r : u2 * u2 * (S * S + S) = u2 * u2 * (S * S) + u2 * (u2 * S) := by
      rw [Nat.mul_add, Nat.mul_assoc u2 u2 S]
    have h_ll : (u2 * u2 + 4 * u2 + 4) * (S * S + 1) =
        u2 * u2 * (S * S) + 4 * (u2 * (S * S)) + 4 * (S * S) + u2 * u2 + 4 * u2 + 4 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have ha : 4 * u2 * (S * S) = 4 * (u2 * (S * S)) := Nat.mul_assoc 4 u2 (S * S)
      omega
    rw [h_l, h_ll, h_r]
    have hS2_pos : 0 < u2 * (S * S) := Nat.mul_pos hu2_pos (Nat.mul_pos hS hS)
    omega
  have h_strict : u2 * u2 * (u1 * v1) < u1 * u1 * (u2 * v2) := by omega
  have hl_eq : u1 * u1 * (u2 * v2) = (u1 * u2) * (u1 * v2) := by
    calc u1 * u1 * (u2 * v2)
        = u1 * (u1 * (u2 * v2)) := Nat.mul_assoc u1 u1 (u2 * v2)
      _ = u1 * (u2 * (u1 * v2)) := by congr 1; exact Nat.mul_left_comm u1 u2 v2
      _ = (u1 * u2) * (u1 * v2) := (Nat.mul_assoc u1 u2 (u1 * v2)).symm
  have hr_eq : u2 * u2 * (u1 * v1) = (u1 * u2) * (u2 * v1) := by
    calc u2 * u2 * (u1 * v1)
        = u2 * (u2 * (u1 * v1)) := Nat.mul_assoc u2 u2 (u1 * v1)
      _ = u2 * (u1 * (u2 * v1)) := by congr 1; exact Nat.mul_left_comm u2 u1 v1
      _ = (u2 * u1) * (u2 * v1) := (Nat.mul_assoc u2 u1 (u2 * v1)).symm
      _ = (u1 * u2) * (u2 * v1) := by rw [Nat.mul_comm u2 u1]
  rw [hl_eq, hr_eq] at h_strict
  by_cases hlt : u2 * v1 < u1 * v2
  · exact hlt
  · exfalso
    have hm := Nat.mul_le_mul_left (u1 * u2) (by omega : u1 * v2 ≤ u2 * v1)
    omega

/-- Combined Convex-Arc Determinant Positivity in `(x, y)` coordinates (`x1*y2 > x2*y1`). -/
theorem wedge_xy_det_pos_of_u_drop (S x1 y1 x2 y2 : Nat)
    (hS : 1 ≤ S) (hy1 : y1 ≤ x1) (hy2 : y2 ≤ x2)
    (h1_hi : x1 * x1 - y1 * y1 ≤ S * S + S)
    (h2_lo : S * S < x2 * x2 - y2 * y2)
    (hu_drop : (x2 - y2) + 2 ≤ x1 - y1) (hu2_le : x2 - y2 ≤ S) :
    x2 * y1 < x1 * y2 := by
  have h1' : (x1 - y1) * (x1 + y1) ≤ S * S + S := by
    rwa [← diamond_sq_diff_eq_uv x1 y1 hy1]
  have h2' : S * S < (x2 - y2) * (x2 + y2) := by
    rwa [← diamond_sq_diff_eq_uv x2 y2 hy2]
  have huv := wedge_det_pos_strict_u_drop S (x1 - y1) (x1 + y1) (x2 - y2) (x2 + y2)
    hS h1' h2' hu_drop hu2_le
  have hdet : (2 : Int) * ((x1 : Int) * y2 - (x2 : Int) * y1) =
      ((x1 - y1 : Nat) : Int) * ((x2 + y2 : Nat) : Int) -
      ((x2 - y2 : Nat) : Int) * ((x1 + y1 : Nat) : Int) := by
    have h0 := wedge_det_twice_eq x1 y1 x2 y2
    have ha1 : ((x1 - y1 : Nat) : Int) = (x1 : Int) - y1 := Int.ofNat_sub hy1
    have ha2 : ((x2 - y2 : Nat) : Int) = (x2 : Int) - y2 := Int.ofNat_sub hy2
    rw [ha1, ha2]; exact h0
  omega

/-- Row Uniqueness: every horizontal row `y` holds at most one integer `x` in `S^2 < x^2 - y^2 ≤ S^2 + S`. -/
theorem wedge_row_at_most_one (S y x1 x2 : Nat)
    (h1_lo : S * S + y * y < x1 * x1) (h1_hi : x1 * x1 ≤ S * S + y * y + S)
    (h2_lo : S * S + y * y < x2 * x2) (h2_hi : x2 * x2 ≤ S * S + y * y + S) :
    x1 = x2 := by
  have hx1_gt : S < x1 := by
    by_cases hgt : S < x1
    · exact hgt
    · exfalso
      have hm := Nat.mul_le_mul (by omega : x1 ≤ S) (by omega : x1 ≤ S)
      omega
  have hx2_gt : S < x2 := by
    by_cases hgt : S < x2
    · exact hgt
    · exfalso
      have hm := Nat.mul_le_mul (by omega : x2 ≤ S) (by omega : x2 ≤ S)
      omega
  by_cases heq : x1 = x2
  · exact heq
  · exfalso
    rcases Nat.lt_or_gt_of_ne heq with h12 | h21
    · have hm := Nat.mul_le_mul (by omega : x1 + 1 ≤ x2) (by omega : x1 + 1 ≤ x2)
      have hexp : (x1 + 1) * (x1 + 1) = x1 * x1 + 2 * x1 + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega
    · have hm := Nat.mul_le_mul (by omega : x2 + 1 ≤ x1) (by omega : x2 + 1 ≤ x1)
      have hexp : (x2 + 1) * (x2 + 1) = x2 * x2 + 2 * x2 + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      omega

/-- Anti-Diagonal Uniqueness: every `v = x + y > S` holds at most one `u = x - y` in `(S^2, S^2+S]`. -/
theorem wedge_antidiag_at_most_one (S v u1 u2 : Nat) (hv : S < v)
    (h1_lo : S * S < u1 * v) (h1_hi : u1 * v ≤ S * S + S)
    (h2_lo : S * S < u2 * v) (h2_hi : u2 * v ≤ S * S + S) :
    u1 = u2 := by
  by_cases heq : u1 = u2
  · exact heq
  · exfalso
    rcases Nat.lt_or_gt_of_ne heq with h12 | h21
    · have hm : (u1 + 1) * v ≤ u2 * v := Nat.mul_le_mul_right v (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · have hm : (u2 + 1) * v ≤ u1 * v := Nat.mul_le_mul_right v (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega

/-- Zone II Column Uniqueness: for `4 * y1 > S`, `4 * y2 > S` of same parity on column `x`, `y1 = y2`. -/
theorem wedge_zone2_col_at_most_one (S x y1 y2 : Nat)
    (hp : y1 % 2 = y2 % 2)
    (hy1_z2 : S < 4 * y1) (hy2_z2 : S < 4 * y2)
    (h1_lo : S * S < x * x - y1 * y1) (h1_hi : x * x - y1 * y1 ≤ S * S + S)
    (h2_lo : S * S < x * x - y2 * y2) (h2_hi : x * x - y2 * y2 ≤ S * S + S) :
    y1 = y2 := by
  by_cases heq : y1 = y2
  · exact heq
  · exfalso
    rcases Nat.lt_or_gt_of_ne heq with h12 | h21
    · have hstep : y1 + 2 ≤ y2 := by omega
      have hm := Nat.mul_le_mul hstep hstep
      have hexp : (y1 + 2) * (y1 + 2) = y1 * y1 + 4 * y1 + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    · have hstep : y2 + 2 ≤ y1 := by omega
      have hm := Nat.mul_le_mul hstep hstep
      have hexp : (y2 + 2) * (y2 + 2) = y2 * y2 + 4 * y2 + 4 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega

/-! ============================================================================
    SECTION 4: Near-Pythagorean Law & Asymptotic Branch Bound
    ============================================================================ -/

/-- Near-Pythagorean Law: `S^2 < x^2 - y^2 ≤ S^2 + S` is equivalent to `0 < x - sqrt(S^2+y^2) < 1/2`. -/
theorem near_pythagorean_bounds (S x y : Nat) (hS : 1 ≤ S)
    (hlo : S * S < x * x - y * y) (hhi : x * x - y * y ≤ S * S + S) :
    S * S + y * y < x * x ∧ (2 * x - 1) * (2 * x - 1) < 4 * (S * S + y * y) := by
  have hx_gt_S : S < x := by
    by_cases hgt : S < x
    · exact hgt
    · exfalso
      have hm := Nat.mul_le_mul (by omega : x ≤ S) (by omega : x ≤ S)
      omega
  have h1 : S * S + y * y < x * x := by omega
  have h2 : (2 * x - 1) * (2 * x - 1) < 4 * (S * S + y * y) := by
    have h4x2 : 4 * (x * x) = (2 * x) * (2 * x) := by
      rw [Nat.mul_assoc 2 x (2 * x), Nat.mul_left_comm x 2 x, ← Nat.mul_assoc 2 2]
    have hid : (2 * x - 1) * (2 * x - 1) + 4 * x = 4 * (x * x) + 1 := by
      have h2x1 : 2 * x = (2 * x - 1) + 1 := by omega
      have ha : ((2 * x - 1) + 1) * ((2 * x - 1) + 1) =
          (2 * x - 1) * (2 * x - 1) + 2 * (2 * x - 1) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
      rw [← h2x1, ← h4x2] at ha
      omega
    have hx_minus_S : x * x - S ≤ S * S + y * y := by omega
    omega
  exact ⟨h1, h2⟩

/-- Asymptotic branch bound: if `y ≥ S` and `x^2 - y^2 ≤ S^2 + S` (`S ≥ 5`), then `2 * (x - y) < S`. -/
theorem asymptotic_branch_u_lt_half_S (S x y : Nat) (hS : 5 ≤ S) (hyx : y ≤ x)
    (hyS : S ≤ y) (hhi : x * x - y * y ≤ S * S + S) :
    2 * (x - y) < S := by
  rw [diamond_sq_diff_eq_uv x y hyx] at hhi
  by_cases hlt : 2 * (x - y) < S
  · exact hlt
  · exfalso
    have hu_ge : S ≤ 2 * (x - y) := by omega
    have hquad : 5 * (S * S) ≤ 4 * ((x - y) * (x + y)) := by
      have h4a : 5 * S ≤ 2 * (x + y) := by omega
      have hm2 : S * (5 * S) ≤ (2 * (x - y)) * (2 * (x + y)) := Nat.mul_le_mul hu_ge h4a
      have hL : S * (5 * S) = 5 * (S * S) := by rw [Nat.mul_left_comm]
      have hR : (2 * (x - y)) * (2 * (x + y)) = 4 * ((x - y) * (x + y)) := by
        calc (2 * (x - y)) * (2 * (x + y))
            = 2 * ((x - y) * (2 * (x + y))) := Nat.mul_assoc 2 (x - y) (2 * (x + y))
          _ = 2 * (2 * ((x - y) * (x + y))) := by rw [Nat.mul_left_comm (x - y) 2 (x + y)]
          _ = 4 * ((x - y) * (x + y)) := by rw [← Nat.mul_assoc]
      omega
    have h5S : 5 * S ≤ S * S := Nat.mul_le_mul_right S hS
    have hS2 : 5 * (S * S) ≤ 4 * (S * S + S) := by omega
    omega

/-! ============================================================================
    SECTION 5: Ray Span Bound & Exact Circle-Hyperbola Identity
    ============================================================================ -/

/-- Along any fixed ray `u`, valid cofactors `v1 ≤ v2` satisfy `u * (v2 - v1) < S`. -/
theorem v_span_bound_on_u_ray (S u v1 v2 : Nat) (hv12 : v1 ≤ v2)
    (h1_lo : S * S < u * v1) (h2_hi : u * v2 ≤ S * S + S) :
    u * (v2 - v1) < S := by
  have hm : u * v1 ≤ u * v2 := Nat.mul_le_mul_left u hv12
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Excess Identity on `n ≡ 1 (mod 4)` in `W_S`: `N_circle - W_{S,1} = C_{1x1} - C_{3x3}`. -/
theorem circle_hyperbola_excess_int (WS1 P1 C11 C33 Ncirc : Nat)
    (hWS : WS1 = P1 + C11 + C33)
    (hCirc : Ncirc = P1 + 2 * C11) :
    (Ncirc : Int) - (WS1 : Int) = (C11 : Int) - (C33 : Int) := by
  omega

/-- Prime Isolation Identity on `n ≡ 1 (mod 4)` in `W_S`: `2*W_{S,1} - N_circle = P_1 + 2*C_{3x3}`. -/
theorem circle_hyperbola_prime_isolation (WS1 P1 C11 C33 Ncirc : Nat)
    (hWS : WS1 = P1 + C11 + C33)
    (hCirc : Ncirc = P1 + 2 * C11) :
    2 * (WS1 : Int) - (Ncirc : Int) = (P1 : Int) + 2 * (C33 : Int) := by
  omega

/-- List-level Circle Representation Sum over `c : Nat → Nat` with values in `{0, 1, 2}`. -/
def circleSum (c : Nat → Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => c n + circleSum c ns

/-- Count slots in `xs` having exact circle representation multiplicity `k`. -/
def countWithRep (c : Nat → Nat) (k : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => (if c n = k then 1 else 0) + countWithRep c k ns

/-- Constructive List Identity: `2 * xs.length - circleSum c xs = count(1) + 2 * count(0)`. -/
theorem circle_hyperbola_list_identity (c : Nat → Nat) (xs : List Nat)
    (hc : ∀ n ∈ xs, c n = 0 ∨ c n = 1 ∨ c n = 2) :
    (2 * (xs.length : Int) - (circleSum c xs : Int)) =
      (countWithRep c 1 xs : Int) + 2 * (countWithRep c 0 xs : Int) := by
  induction xs with
  | nil => simp [circleSum, countWithRep]
  | cons n ns ih =>
    have hcn := hc n (List.Mem.head ns)
    have hns : ∀ m ∈ ns, c m = 0 ∨ c m = 1 ∨ c m = 2 :=
      fun m hm => hc m (List.Mem.tail n hm)
    have ih' := ih hns
    simp only [List.length_cons, circleSum, countWithRep]
    rcases hcn with h0 | h1 | h2
    · simp [h0]; omega
    · simp [h1]; omega
    · simp [h2]; omega

end HyperbolicWedgeGeometry


/- === Module merged cleanly into unified Part file === -/
/-
  PlateauResidualGeometry.lean
  Author: Udaybhansinh Rathod (ORCID: 0009-0005-5042-4586)
  Lean Version: Standalone Lean 4.36.0 (0 external imports, 0 sorry, 0 custom axioms)

  Formalizes the exact geometric-algebraic laws of the hyperbolic shell
  S^2 < x^2 - y^2 <= S^2 + S and zero-squares circle-hyperbola chamber duality:
    1. h-layer parabola positivity (h >= 1) and y^2 + k = 2*S*h + h^2.
    2. Twin-chamber coprime divisor lock on (S^2 - k, S^2 + k).
    3. Plateau-residual coordinates (S = Q*u + r):
       - Exact identity: u * t_Q - r^2 = k, equivalently t_Q * (S - r) - Q * r^2 = Q * k.
       - Strict positivity: t_Q >= 1 across all plateaus Q >= 1.
       - Exact parity alternation (even S, odd u, k): Q even <-> t_Q odd.
       - Exact upper ceiling: t_Q <= S/2 - 2 for all even S = 2*M >= 10 and 3 <= u < S.
    4. Zero-squares chamber parity:
       - No square lies in (S^2, S^2 + S].
       - Fixed-point-free divisor pairing (d != n/d) and mod-4 cofactor parity split.
-/

namespace PlateauResidualGeometry

/-- 1. Every composite factorization `x^2 - y^2 = S^2 + k` (`k ≥ 1`) forces `S < x`,
    so the parabola layer index `h = x - S` is strictly positive. -/
theorem h_layer_positive (S k x y : Nat)
    (hk : 1 ≤ k)
    (hdiff : S * S + k + y * y = x * x) :
    S < x := by
  by_cases hle : x ≤ S
  · have hsq : x * x ≤ S * S := Nat.mul_le_mul hle hle
    omega
  · omega

/-- 2. Exact `h`-layer parabola identity: setting `x = S + h` converts
    `(S + h)^2 - y^2 = S^2 + k` into `y^2 + k = 2 * S * h + h^2`. -/
theorem h_layer_parabola (S h y k : Nat)
    (hprod : (S + h) * (S + h) = S * S + k + y * y) :
    y * y + k = 2 * S * h + h * h := by
  have hexp : (S + h) * (S + h) = S * S + 2 * (S * h) + h * h := by
    simp only [Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm h S]
    omega
  have hassoc : 2 * S * h = 2 * (S * h) := Nat.mul_assoc 2 S h
  omega

/-- Helper: an odd divisor of `2 * n` divides `n`. -/
theorem odd_dvd_of_dvd_two_mul (p n : Nat)
    (hp_odd : p % 2 = 1)
    (h : p ∣ 2 * n) :
    p ∣ n := by
  obtain ⟨q, hq⟩ := h
  have hq_even : q % 2 = 0 := by
    have hmod : (p * q) % 2 = 0 := by omega
    rw [Nat.mul_mod, hp_odd] at hmod
    omega
  refine ⟨q / 2, ?_⟩
  have hq2 : q = 2 * (q / 2) := by omega
  have hmul : p * (2 * (q / 2)) = 2 * (p * (q / 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_assoc]
  rw [hq2, hmul] at hq
  omega

/-- 3. Twin-chamber coprime lock: any odd divisor `p` dividing both `S^2 - k` (`= a`)
    and `S^2 + k` must divide both `k` and `S^2`. -/
theorem twin_chamber_shared_divisor (S k a p : Nat)
    (hp_odd : p % 2 = 1)
    (ha : a + k = S * S)
    (h1 : p ∣ a)
    (h2 : p ∣ S * S + k) :
    p ∣ k ∧ p ∣ S * S := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  have hle : q1 ≤ q2 := by
    by_cases h : q1 ≤ q2
    · exact h
    · have hge : q2 + 1 ≤ q1 := by omega
      have hm : p * (q2 + 1) ≤ p * q1 := Nat.mul_le_mul_left p hge
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  have h2k : p ∣ 2 * k := by
    refine ⟨q2 - q1, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have h2S2 : p ∣ 2 * (S * S) := by
    refine ⟨q2 + q1, ?_⟩
    rw [Nat.mul_add]
    omega
  exact ⟨odd_dvd_of_dvd_two_mul p k hp_odd h2k,
         odd_dvd_of_dvd_two_mul p (S * S) hp_odd h2S2⟩

/-- 4. Plateau-residual vertical coordinate `t_Q = v - 2*Q*S + Q^2*u`. -/
def plateauCoord (Q S u v : Nat) : Int :=
  (v : Int) - 2 * (Q : Int) * (S : Int) + (Q : Int) * (Q : Int) * (u : Int)

/-- 5. Exact Plateau-Residual Identity: dividing `S = Q*u + r` turns `S^2 + k = u*v`
    into `u * t_Q - r^2 = k`. -/
theorem plateau_residual_identity (S Q u r v k : Nat)
    (hS : S = Q * u + r)
    (huv : S * S + k = u * v) :
    (u : Int) * plateauCoord Q S u v - (r : Int) * (r : Int) = (k : Int) := by
  unfold plateauCoord
  have hSi : (S : Int) = (Q : Int) * (u : Int) + (r : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hS
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have huvi : (S : Int) * (S : Int) + (k : Int) = (u : Int) * (v : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) huv
    simpa [Int.natCast_add, Int.natCast_mul] using this
  have hS2 :
      (S : Int) * (S : Int) =
        (Q : Int) * (Q : Int) * ((u : Int) * (u : Int)) +
        2 * ((Q : Int) * (u : Int) * (r : Int)) + (r : Int) * (r : Int) := by
    rw [hSi]
    simp only [Int.add_mul, Int.mul_add]
    have h1 : (Q : Int) * (u : Int) * ((Q : Int) * (u : Int)) =
        (Q : Int) * (Q : Int) * ((u : Int) * (u : Int)) := by
      rw [Int.mul_assoc (Q : Int) (u : Int), Int.mul_left_comm (u : Int) (Q : Int) (u : Int),
          ← Int.mul_assoc (Q : Int) (Q : Int)]
    have h2 : (r : Int) * ((Q : Int) * (u : Int)) = (Q : Int) * (u : Int) * (r : Int) :=
      Int.mul_comm _ _
    omega
  have hQuS :
      (u : Int) * ((v : Int) - 2 * (Q : Int) * (S : Int) + (Q : Int) * (Q : Int) * (u : Int)) =
        (u : Int) * (v : Int) - 2 * ((Q : Int) * (u : Int) * (S : Int)) +
        (Q : Int) * (Q : Int) * ((u : Int) * (u : Int)) := by
    rw [Int.mul_add, Int.mul_sub]
    have ha : (u : Int) * (2 * (Q : Int) * (S : Int)) = 2 * ((Q : Int) * (u : Int) * (S : Int)) := by
      calc (u : Int) * (2 * (Q : Int) * (S : Int))
          = (u : Int) * (2 * ((Q : Int) * (S : Int))) := by rw [Int.mul_assoc]
        _ = 2 * ((u : Int) * ((Q : Int) * (S : Int))) := Int.mul_left_comm _ _ _
        _ = 2 * ((u : Int) * (Q : Int) * (S : Int)) := by rw [← Int.mul_assoc (u : Int) (Q : Int) (S : Int)]
        _ = 2 * ((Q : Int) * (u : Int) * (S : Int)) := by rw [Int.mul_comm (u : Int) (Q : Int)]
    have hb : (u : Int) * ((Q : Int) * (Q : Int) * (u : Int)) =
        (Q : Int) * (Q : Int) * ((u : Int) * (u : Int)) := by
      rw [Int.mul_comm (u : Int), Int.mul_assoc ((Q : Int) * (Q : Int)) (u : Int) (u : Int)]
    omega
  have hcross :
      2 * ((Q : Int) * (u : Int) * (S : Int)) =
        2 * ((Q : Int) * (Q : Int) * ((u : Int) * (u : Int))) +
        2 * ((Q : Int) * (u : Int) * (r : Int)) := by
    rw [hSi, Int.mul_add, Int.mul_add]
    have hc : (Q : Int) * (u : Int) * ((Q : Int) * (u : Int)) =
        (Q : Int) * (Q : Int) * ((u : Int) * (u : Int)) := by
      rw [Int.mul_assoc (Q : Int) (u : Int), Int.mul_left_comm (u : Int) (Q : Int) (u : Int),
          ← Int.mul_assoc (Q : Int) (Q : Int)]
    omega
  omega

/-- 6. Dual eliminated-`u` polynomial law: `t_Q * (S - r) - Q * r^2 = Q * k`. -/
theorem plateau_eliminated_u_law (S Q u r v k : Nat)
    (hS : S = Q * u + r)
    (huv : S * S + k = u * v) :
    plateauCoord Q S u v * ((S : Int) - (r : Int)) -
      (Q : Int) * ((r : Int) * (r : Int)) = (Q : Int) * (k : Int) := by
  have hid := plateau_residual_identity S Q u r v k hS huv
  have hSr : (S : Int) - (r : Int) = (Q : Int) * (u : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) hS
    simp only [Int.natCast_add, Int.natCast_mul] at this
    omega
  rw [hSr]
  have hassoc : plateauCoord Q S u v * ((Q : Int) * (u : Int)) =
      (Q : Int) * ((u : Int) * plateauCoord Q S u v) := by
    rw [Int.mul_comm (plateauCoord Q S u v) ((Q : Int) * (u : Int)),
        Int.mul_assoc (Q : Int) (u : Int)]
  rw [hassoc, ← Int.mul_sub]
  exact congrArg ((Q : Int) * ·) hid

/-- 7. Strict positivity `1 ≤ plateauCoord Q S u v` whenever `1 ≤ k` and `1 ≤ u`. -/
theorem plateau_tQ_pos (S Q u r v k : Nat)
    (_hu : 1 ≤ u) (hk : 1 ≤ k)
    (hS : S = Q * u + r)
    (huv : S * S + k = u * v) :
    1 ≤ plateauCoord Q S u v := by
  have hid := plateau_residual_identity S Q u r v k hS huv
  have hr2 : 0 ≤ (r : Int) * (r : Int) := Int.mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg r)
  have hut : 1 ≤ (u : Int) * plateauCoord Q S u v := by omega
  by_cases hgt : 1 ≤ plateauCoord Q S u v
  · exact hgt
  · exfalso
    have ht0 : plateauCoord Q S u v ≤ 0 := by omega
    have hm : (u : Int) * plateauCoord Q S u v ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg u) ht0
    omega

/-- 8. Exact parity alternation: for even `S` and odd `u, k`, `Q` is even iff `t_Q` is odd. -/
theorem plateau_residual_parity (S Q u r v k : Nat)
    (hSe : S % 2 = 0) (huo : u % 2 = 1) (hko : k % 2 = 1)
    (hS : S = Q * u + r)
    (huv : S * S + k = u * v) :
    (Q % 2 = 0 ↔ plateauCoord Q S u v % 2 = 1) ∧
    (Q % 2 = 1 ↔ plateauCoord Q S u v % 2 = 0) := by
  have hid := plateau_residual_identity S Q u r v k hS huv
  have hQu_mod : (Q * u) % 2 = Q % 2 := by
    rw [Nat.mul_mod, huo, Nat.mul_one, Nat.mod_mod]
  have hrn : r % 2 = Q % 2 := by omega
  have hr_mod : (r : Int) % 2 = ((Q % 2 : Nat) : Int) := by
    have : (r : Int) % 2 = ((r % 2 : Nat) : Int) := rfl
    rw [this, hrn]
  have hr2_mod : ((r : Int) * (r : Int)) % 2 = ((Q % 2 : Nat) : Int) := by
    rw [Int.mul_emod, hr_mod]
    rcases Nat.mod_two_eq_zero_or_one Q with h0 | h1
    · simp [h0]
    · simp [h1]
  have hu_mod : (u : Int) % 2 = 1 := by
    have : (u : Int) % 2 = ((u % 2 : Nat) : Int) := rfl
    rw [this, huo]; rfl
  have hk_mod : (k : Int) % 2 = 1 := by
    have : (k : Int) % 2 = ((k % 2 : Nat) : Int) := rfl
    rw [this, hko]; rfl
  have hprod_mod : ((u : Int) * plateauCoord Q S u v) % 2 =
      plateauCoord Q S u v % 2 := by
    rw [Int.mul_emod, hu_mod, Int.one_mul, Int.emod_emod]
  have hmod : ((u : Int) * plateauCoord Q S u v - (r : Int) * (r : Int)) % 2 =
      (k : Int) % 2 := congrArg (· % 2) hid
  rw [Int.sub_emod, hprod_mod, hr2_mod, hk_mod] at hmod
  have ht : plateauCoord Q S u v % 2 = 0 ∨ plateauCoord Q S u v % 2 = 1 := by omega
  rcases Nat.mod_two_eq_zero_or_one Q with hQ | hQ <;>
    rcases ht with ht | ht <;>
    simp [hQ, ht] at hmod <;>
    constructor <;> constructor <;> intro h <;> omega

/-- Helper: lift `a ≤ b` in `Nat` to `(a : Int) ≤ (b : Int)`. -/
private theorem nat_le_int {a b : Nat} (h : a ≤ b) : (a : Int) ≤ (b : Int) :=
  Int.ofNat_le.mpr h

/-- Helper: lift `a < b` in `Nat` to `(a : Int) < (b : Int)`. -/
private theorem nat_lt_int {a b : Nat} (h : a < b) : (a : Int) < (b : Int) :=
  Int.ofNat_lt.mpr h

/-- 9. Sharp upper bound `t_Q ≤ M - 2 = S/2 - 2` across the entire chamber
    for even `S = 2*M` (`M ≥ 5`, `S ≥ 10`), odd `u ∈ [3, S-1]`, and odd `k ∈ [1, S-1]`. -/
theorem plateau_tQ_le_half_S_sub_two (M Q u r v k : Nat)
    (hM : 5 ≤ M) (hu_lo : 3 ≤ u) (hu_hi : u ≤ 2 * M - 1) (huo : u % 2 = 1)
    (hr_lt : r < u) (hk_hi : k ≤ 2 * M - 1) (hko : k % 2 = 1)
    (hS : 2 * M = Q * u + r)
    (huv : (2 * M) * (2 * M) + k = u * v) :
    plateauCoord Q (2 * M) u v ≤ (M : Int) - 2 := by
  have hid := plateau_residual_identity (2 * M) Q u r v k hS huv
  have hpar := plateau_residual_parity (2 * M) Q u r v k (by omega) huo hko hS huv
  have ht_pos := plateau_tQ_pos (2 * M) Q u r v k (by omega) (by omega) hS huv
  by_cases hQ0 : Q = 0
  · subst hQ0; omega
  · by_cases hQ1 : Q = 1
    · subst hQ1
      have hpar_even : plateauCoord 1 (2 * M) u v % 2 = 0 := hpar.2.mp rfl
      have huM : M + 1 ≤ u := by omega
      have hru : r ≤ M - 1 := by omega
      have hr2 : r * r ≤ (M - 1) * (M - 1) := Nat.mul_le_mul hru hru
      have hM1sq : (M - 1) * (M - 1) + (2 * M - 1) = M * M := by
        have hM1 : M = (M - 1) + 1 := by omega
        have ha : ((M - 1) + 1) * ((M - 1) + 1) =
            (M - 1) * (M - 1) + 2 * (M - 1) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        rw [← hM1] at ha
        omega
      have hut_le_M2 : (u : Int) * plateauCoord 1 (2 * M) u v ≤ (M : Int) * (M : Int) := by
        have h1 : r * r + k ≤ M * M := by omega
        have h1i := nat_le_int h1
        simp only [Int.natCast_add, Int.natCast_mul] at h1i
        omega
      by_cases hle : plateauCoord 1 (2 * M) u v ≤ (M : Int) - 2
      · exact hle
      · exfalso
        have ht_ge : (M : Int) - 1 ≤ plateauCoord 1 (2 * M) u v := by omega
        by_cases hM_even : M % 2 = 0
        · have ht_ge_M : (M : Int) ≤ plateauCoord 1 (2 * M) u v := by omega
          have ha : ((M : Int) + 1) * (M : Int) = (M : Int) * (M : Int) + (M : Int) := by
            rw [Int.add_mul, Int.one_mul]
          have hb : ((M : Int) + 1) * (M : Int) ≤ (u : Int) * (M : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have hc : (u : Int) * (M : Int) ≤ (u : Int) * plateauCoord 1 (2 * M) u v :=
            Int.mul_le_mul_of_nonneg_left ht_ge_M (by omega)
          omega
        · have huM2 : M + 2 ≤ u := by omega
          have ha : ((M : Int) + 2) * ((M : Int) - 1) =
              (M : Int) * (M : Int) + (M : Int) - 2 := by
            rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_one]
            omega
          have hb : ((M : Int) + 2) * ((M : Int) - 1) ≤ (u : Int) * ((M : Int) - 1) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
          have hc : (u : Int) * ((M : Int) - 1) ≤ (u : Int) * plateauCoord 1 (2 * M) u v :=
            Int.mul_le_mul_of_nonneg_left ht_ge (by omega)
          omega
    · have hQu_le : Q * u ≤ 2 * M := by omega
      have h2u_le : 2 * u ≤ Q * u := Nat.mul_le_mul_right u (by omega : 2 ≤ Q)
      have hu_le_M : u ≤ M := by omega
      by_cases hle : plateauCoord Q (2 * M) u v ≤ (M : Int) - 2
      · exact hle
      · exfalso
        have ht_ge : (M : Int) - 1 ≤ plateauCoord Q (2 * M) u v := by omega
        by_cases huM : u = M
        · have hQ2 : Q = 2 := by
            by_cases hQ_ge3 : 3 ≤ Q
            · have h3m : 3 * M ≤ Q * M := Nat.mul_le_mul_right M hQ_ge3
              rw [← huM] at h3m
              omega
            · omega
          have hr0 : r = 0 := by rw [hQ2, huM] at hS; omega
          have hut_k : (M : Int) * plateauCoord Q (2 * M) M v = (k : Int) := by
            rw [huM, hr0] at hid; omega
          have ht_geM : (M : Int) - 1 ≤ plateauCoord Q (2 * M) M v := by
            rw [huM] at ht_ge; exact ht_ge
          have hm1 : (M : Int) * ((M : Int) - 1) ≤ (M : Int) * plateauCoord Q (2 * M) M v :=
            Int.mul_le_mul_of_nonneg_left ht_geM (by omega)
          have hm : 5 * M ≤ M * M := Nat.mul_le_mul_right M hM
          have hmi := nat_le_int hm
          simp only [Int.natCast_mul] at hmi
          have hm_sq : (M : Int) * ((M : Int) - 1) = (M : Int) * (M : Int) - (M : Int) := by
            rw [Int.mul_sub, Int.mul_one]
          omega
        · by_cases hQ2 : Q = 2
          · subst hQ2
            have hr_eq : r = 2 * M - 2 * u := by omega
            have hd_pos : 1 ≤ M - u := by omega
            have hM_ge_3d : 3 * (M - u) + 1 ≤ M := by omega
            have h_strict : 4 * ((M - u) * (M - u)) + (2 * M - 1) < u * (M - 1) := by
              have hM_eq : M = (M - (3 * (M - u) + 1)) + 3 * (M - u) + 1 := by omega
              have hu_eq : u = (M - (3 * (M - u) + 1)) + 2 * (M - u) + 1 := by omega
              have hrhs : u * (M - 1) =
                  (M - (3 * (M - u) + 1)) * (M - (3 * (M - u) + 1)) +
                  5 * ((M - (3 * (M - u) + 1)) * (M - u)) +
                  6 * ((M - u) * (M - u)) +
                  (M - (3 * (M - u) + 1)) + 3 * (M - u) := by
                have hM1 : M - 1 = (M - (3 * (M - u) + 1)) + 3 * (M - u) := by omega
                calc u * (M - 1)
                    = ((M - (3 * (M - u) + 1)) + 2 * (M - u) + 1) *
                        ((M - (3 * (M - u) + 1)) + 3 * (M - u)) := by rw [← hu_eq, ← hM1]
                  _ = _ := by
                      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
                      have h1 : 2 * (M - u) * (M - (3 * (M - u) + 1)) =
                          2 * ((M - (3 * (M - u) + 1)) * (M - u)) := by
                        rw [Nat.mul_assoc, Nat.mul_comm (M - u)]
                      have h2 : (M - (3 * (M - u) + 1)) * (3 * (M - u)) =
                          3 * ((M - (3 * (M - u) + 1)) * (M - u)) := by
                        rw [← Nat.mul_assoc, Nat.mul_comm _ 3, Nat.mul_assoc]
                      have h3 : 2 * (M - u) * (3 * (M - u)) = 6 * ((M - u) * (M - u)) := by
                        calc 2 * (M - u) * (3 * (M - u))
                            = 2 * ((M - u) * (3 * (M - u))) := Nat.mul_assoc _ _ _
                          _ = 2 * (3 * ((M - u) * (M - u))) := by rw [Nat.mul_left_comm (M - u) 3 (M - u)]
                          _ = 6 * ((M - u) * (M - u)) := by rw [← Nat.mul_assoc]
                      omega
              by_cases hd1 : M - u = 1
              · have ha1 : 1 ≤ M - (3 * (M - u) + 1) := by omega
                have haa : M - (3 * (M - u) + 1) ≤
                    (M - (3 * (M - u) + 1)) * (M - (3 * (M - u) + 1)) :=
                  Nat.le_mul_of_pos_left _ ha1
                have had : M - u ≤ (M - (3 * (M - u) + 1)) * (M - u) :=
                  Nat.le_mul_of_pos_left _ ha1
                omega
              · have hd2 : 2 ≤ M - u := by omega
                have hd2sq : 2 * (M - u) ≤ (M - u) * (M - u) := Nat.mul_le_mul_right _ hd2
                have haa : M - (3 * (M - u) + 1) ≤
                    (M - (3 * (M - u) + 1)) * (M - (3 * (M - u) + 1)) +
                    5 * ((M - (3 * (M - u) + 1)) * (M - u)) := by
                  by_cases ha0 : M - (3 * (M - u) + 1) = 0
                  · simp [ha0]
                  · have ha1 : 1 ≤ M - (3 * (M - u) + 1) := by omega
                    have : M - (3 * (M - u) + 1) ≤
                        (M - (3 * (M - u) + 1)) * (M - (3 * (M - u) + 1)) :=
                      Nat.le_mul_of_pos_left _ ha1
                    omega
                omega
            have hr_sq : r * r = 4 * ((M - u) * (M - u)) := by
              rw [hr_eq]
              have h2du : 2 * M - 2 * u = 2 * (M - u) := by omega
              rw [h2du]
              calc 2 * (M - u) * (2 * (M - u))
                  = 2 * ((M - u) * (2 * (M - u))) := Nat.mul_assoc _ _ _
                _ = 2 * (2 * ((M - u) * (M - u))) := by rw [Nat.mul_left_comm (M - u) 2 (M - u)]
                _ = 4 * ((M - u) * (M - u)) := by rw [← Nat.mul_assoc]
            have h4mul : 4 * (M - u) * (M - u) = 4 * ((M - u) * (M - u)) := Nat.mul_assoc 4 _ _
            have hut_lt_n : r * r + k < u * (M - 1) := by omega
            have hut_lt : (u : Int) * plateauCoord 2 (2 * M) u v < (u : Int) * ((M : Int) - 1) := by
              have h1i := nat_lt_int hut_lt_n
              simp only [Int.natCast_add, Int.natCast_mul] at h1i
              have hm1i : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
              rw [hm1i] at h1i
              omega
            have hm1 : (u : Int) * ((M : Int) - 1) ≤ (u : Int) * plateauCoord 2 (2 * M) u v :=
              Int.mul_le_mul_of_nonneg_left ht_ge (by omega)
            omega
          · have hQ3 : 3 ≤ Q := by omega
            have h3u_le : 3 * u ≤ 2 * M := by
              have h1 : 3 * u ≤ Q * u := Nat.mul_le_mul_right u hQ3
              omega
            by_cases hu3 : u = 3
            · subst hu3
              have hr_sq_le : r * r + k < 3 * (M - 1) := by
                by_cases hM5 : M = 5
                · subst hM5
                  have hQ3' : Q = 3 := by
                    by_cases hle2 : Q ≤ 2
                    · have hmul : Q * 3 ≤ 2 * 3 := Nat.mul_le_mul_right 3 hle2; omega
                    · by_cases hge4 : 4 ≤ Q
                      · have hmul : 4 * 3 ≤ Q * 3 := Nat.mul_le_mul_right 3 hge4; omega
                      · omega
                  have hr1 : r = 1 := by rw [hQ3'] at hS; omega
                  rw [hr1]; omega
                · by_cases hM6 : M = 6
                  · subst hM6
                    have hQ4 : Q = 4 := by
                      by_cases hle3 : Q ≤ 3
                      · have hmul : Q * 3 ≤ 3 * 3 := Nat.mul_le_mul_right 3 hle3; omega
                      · by_cases hge5 : 5 ≤ Q
                        · have hmul : 5 * 3 ≤ Q * 3 := Nat.mul_le_mul_right 3 hge5; omega
                        · omega
                    have hr0 : r = 0 := by rw [hQ4] at hS; omega
                    rw [hr0]; omega
                  · have hM7 : 7 ≤ M := by omega
                    have hr2 : r ≤ 2 := by omega
                    have hrsq : r * r ≤ 4 := Nat.mul_le_mul hr2 hr2
                    omega
              have hut_lt : (3 : Int) * plateauCoord Q (2 * M) 3 v < (3 : Int) * ((M : Int) - 1) := by
                have h1i := nat_lt_int hr_sq_le
                simp only [Int.natCast_add, Int.natCast_mul] at h1i
                have hm1i : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
                rw [hm1i] at h1i
                omega
              have hm1 : (3 : Int) * ((M : Int) - 1) ≤ (3 : Int) * plateauCoord Q (2 * M) 3 v :=
                Int.mul_le_mul_of_nonneg_left ht_ge (by omega)
              omega
            · have hu5 : 5 ≤ u := by omega
              have hM8 : 8 ≤ M := by omega
              have hr_le : r ≤ u - 1 := by omega
              have hrsq : r * r ≤ (u - 1) * (u - 1) := Nat.mul_le_mul hr_le hr_le
              have h_key : (u - 1) * (u - 1) + (2 * M - 1) < u * (M - 1) := by
                have hexp1 : 0 < (2 * M - 3 * u) * (u - 5) + u * (M - 8) + 4 * (M - u) := by
                  have hMu : 1 ≤ M - u := by omega
                  omega
                have h_alg : 3 * ((u - 1) * (u - 1) + (2 * M - 1)) +
                    ((2 * M - 3 * u) * (u - 5) + u * (M - 8) + 4 * (M - u)) =
                    3 * (u * (M - 1)) := by
                  have hu1 : (u - 1) * (u - 1) + 2 * u - 1 = u * u := by
                    have h1 : u = (u - 1) + 1 := by omega
                    have ha : ((u - 1) + 1) * ((u - 1) + 1) =
                        (u - 1) * (u - 1) + 2 * (u - 1) + 1 := by
                      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
                    rw [← h1] at ha; omega
                  have h3u1 : 3 * ((u - 1) * (u - 1)) + 6 * u = 3 * (u * u) + 3 := by
                    have h1 := congrArg (3 * ·) hu1
                    omega
                  have hc : (2 * M - 3 * u) * u + 3 * (u * u) = 2 * (u * M) := by
                    calc (2 * M - 3 * u) * u + 3 * (u * u)
                        = (2 * M - 3 * u) * u + (3 * u) * u := by rw [← Nat.mul_assoc 3 u u]
                      _ = ((2 * M - 3 * u) + 3 * u) * u := by rw [← Nat.add_mul]
                      _ = (2 * M) * u := by rw [show (2 * M - 3 * u) + 3 * u = 2 * M by omega]
                      _ = u * (2 * M) := Nat.mul_comm _ _
                      _ = 2 * (u * M) := Nat.mul_left_comm u 2 M
                  have hd : (2 * M - 3 * u) * (u - 5) + (2 * M - 3 * u) * 5 =
                      (2 * M - 3 * u) * u := by
                    rw [← Nat.mul_add, show (u - 5) + 5 = u by omega]
                  have he : (2 * M - 3 * u) * 5 + 15 * u = 10 * M := by omega
                  have hf : u * (M - 8) + 8 * u = u * M := by
                    rw [Nat.mul_comm 8 u, ← Nat.mul_add, show (M - 8) + 8 = M by omega]
                  have hg : u * (M - 1) + u = u * M := by
                    calc u * (M - 1) + u = u * (M - 1) + u * 1 := by rw [Nat.mul_one]
                      _ = u * ((M - 1) + 1) := by rw [← Nat.mul_add]
                      _ = u * M := by rw [show (M - 1) + 1 = M by omega]
                  omega
                omega
              have hr_sq_lt : r * r + k < u * (M - 1) := by omega
              have hut_lt : (u : Int) * plateauCoord Q (2 * M) u v < (u : Int) * ((M : Int) - 1) := by
                have h1i := nat_lt_int hr_sq_lt
                simp only [Int.natCast_add, Int.natCast_mul] at h1i
                have hm1i : ((M - 1 : Nat) : Int) = (M : Int) - 1 := by omega
                rw [hm1i] at h1i
                omega
              have hm1 : (u : Int) * ((M : Int) - 1) ≤ (u : Int) * plateauCoord Q (2 * M) u v :=
                Int.mul_le_mul_of_nonneg_left ht_ge (by omega)
              omega

/-- 10. Zero perfect squares lie in `(S^2, S^2 + S]`. -/
theorem no_square_in_post_chamber (S m : Nat)
    (hlo : S * S < m * m) (hhi : m * m ≤ S * S + S) : False := by
  by_cases hm : m ≤ S
  · have hsq := Nat.mul_le_mul hm hm
    omega
  · have hm1 : S + 1 ≤ m := by omega
    have hsq := Nat.mul_le_mul hm1 hm1
    have hexp : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    omega

/-- 11. Fixed-point-free divisor pairing: in `(S^2, S^2 + S]`, no factorization `d * e = n` has `d = e`. -/
theorem chamber_divisor_ne_cofactor (S n d e : Nat)
    (hlo : S * S < n) (hhi : n ≤ S * S + S) (hde : d * e = n) : d ≠ e := by
  intro h
  subst h
  exact no_square_in_post_chamber S d (by omega) (by omega)

/-- 12. Mod-4 cofactor parity split on `(S^2, S^2 + S]`:
    if `n % 4 = 1`, complementary divisors agree mod 4; if `n % 4 = 3`, they differ mod 4. -/
theorem chamber_mod4_cofactor_dichotomy (n d e : Nat)
    (hde : d * e = n) :
    (n % 4 = 1 → ((d % 4 = 1 ∧ e % 4 = 1) ∨ (d % 4 = 3 ∧ e % 4 = 3))) ∧
    (n % 4 = 3 → ((d % 4 = 1 ∧ e % 4 = 3) ∨ (d % 4 = 3 ∧ e % 4 = 1))) := by
  have hm : (d * e) % 4 = n % 4 := congrArg (· % 4) hde
  rw [Nat.mul_mod] at hm
  rcases (show d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 by omega) with hd | hd | hd | hd <;>
    rcases (show e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 by omega) with he | he | he | he <;>
    simp [hd, he] at hm <;>
    constructor <;> intro hn <;> omega

end PlateauResidualGeometry


/- === Module merged cleanly into unified Part file === -/
/-
  GPS_SizeLockCofactor.lean
  Standalone zero-Mathlib Lean 4 formalization of:
  1. Exact Size-Lock Cofactor Identity: for S = m * p + r and k + r^2 = c * p,
       S^2 + k = p * (m * (S + r) + c).
  2. Size-Lock Small-Prime Collision Transfer: any divisor d of the linear
     cofactor (m * (S + r) + c) automatically divides S^2 + k (forcing a collision with p).
  3. Exact Anti-Collision Exclusion Zone: no two factors p1, p2 <= S with
     S^2 + S < 3 * (p1 * p2) can have their product p1 * p2 divide any odd
     slot S^2 + k in (S^2, S^2 + S].
-/

namespace GPSSizeLockCofactor

/-- 1. Exact Size-Lock Cofactor Identity (zero Nat subtraction):
    Writing S = m * p + r, whenever k + r^2 = c * p we have
    (m * p + r)^2 + k = p * (m * (m * p + r + r) + c). -/
theorem size_lock_cofactor (m p r k c : Nat)
    (hc : k + r * r = c * p) :
    (m * p + r) * (m * p + r) + k = p * (m * (m * p + r + r) + c) := by
  have h1 : (m * p + r) * (m * p + r) = m * p * (m * p) + 2 * (m * p * r) + r * r := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm r (m * p)]
    omega
  have h2 : p * (m * (m * p + r + r) + c) = p * (m * (m * p)) + 2 * (p * (m * r)) + p * c := by
    simp only [Nat.mul_add]
    omega
  have hA : p * (m * (m * p)) = m * p * (m * p) := by
    calc p * (m * (m * p))
        = (p * m) * (m * p) := (Nat.mul_assoc p m (m * p)).symm
      _ = (m * p) * (m * p) := by rw [Nat.mul_comm p m]
  have hB : p * (m * r) = m * p * r := by
    calc p * (m * r)
        = (p * m) * r := (Nat.mul_assoc p m r).symm
      _ = (m * p) * r := by rw [Nat.mul_comm p m]
  have hC : p * c = c * p := Nat.mul_comm p c
  omega

/-- 2. Small-Prime Collision Transfer:
    Under S = m * p + r and k + r^2 = c * p, any divisor d of the Size-Lock
    cofactor m * (S + r) + c divides S^2 + k (creating a collision between p and d). -/
theorem size_lock_cofactor_collision (m p r k c d : Nat)
    (hc : k + r * r = c * p)
    (hd : d ∣ m * (m * p + r + r) + c) :
    d ∣ (m * p + r) * (m * p + r) + k := by
  obtain ⟨t, ht⟩ := hd
  refine ⟨p * t, ?_⟩
  rw [size_lock_cofactor m p r k c hc, ht]
  rw [← Nat.mul_assoc, Nat.mul_comm p d, Nat.mul_assoc]

/-- 3. Exact Anti-Collision Exclusion Zone:
    No product p1 * p2 (with p1 <= S, p2 <= S and S^2 + S < 3 * (p1 * p2))
    can divide an odd chamber slot S^2 + k (1 <= k <= S). -/
theorem no_collision_above_third_chamber (S k p1 p2 q : Nat)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ S)
    (hn_odd : (S * S + k) % 2 = 1)
    (hp1 : p1 ≤ S) (hp2 : p2 ≤ S)
    (hprod_big : S * S + S < 3 * (p1 * p2))
    (hdvd : S * S + k = (p1 * p2) * q) :
    False := by
  have hq_odd : q % 2 = 1 := by
    have hmod : ((p1 * p2) * q) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hmod
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · simp [hq0] at hmod
    · exact hq1
  have hp12_le : p1 * p2 ≤ S * S := Nat.mul_le_mul hp1 hp2
  by_cases hq1 : q = 1
  · rw [hq1, Nat.mul_one] at hdvd
    omega
  · have hq3 : 3 ≤ q := by omega
    have hmul : (p1 * p2) * 3 ≤ (p1 * p2) * q := Nat.mul_le_mul_left (p1 * p2) hq3
    have hcomm : (p1 * p2) * 3 = 3 * (p1 * p2) := Nat.mul_comm (p1 * p2) 3
    omega

end GPSSizeLockCofactor


/- === Module merged cleanly into unified Part file === -/
/-
  GPS_QuadraticRepulsion.lean
  Standalone zero-Mathlib Lean 4 formalization of the ~2*sqrt(S) odd-slot
  Quadratic Repulsion Dead Zone around S and the 4-factor ceiling above sqrt(S):
  1. dead_zone_below_S: any odd divisor p = S - t with t^2 + 2*t < S jumps
     completely over all odd slots in (S^2, S^2 + S].
  2. dead_zone_above_S: any odd divisor p = S + t with 1 <= t <= S and t^2 < S + 2*t
     jumps completely over all odd slots in (S^2, S^2 + S].
  3. no_four_factors_above_sqrt_S: if S < (z + 1)^2, no product of four integers
     all >= z + 1 can land in (S^2, S^2 + S].
-/

namespace GPSQuadraticRepulsion

/-- 1. Quadratic Repulsion Dead Zone Below `S`:
    Any odd factor `p = S - t` with `t < S` and `t^2 + 2*t < S` jumps from
    `(S - t) * (S + t) = S^2 - t^2 ≤ S^2` straight to
    `(S - t) * (S + t + 2) = S^2 + 2*S - (t^2 + 2*t) > S^2 + S`,
    missing every odd slot `S^2 + k` in `(S^2, S^2 + S]`. -/
theorem dead_zone_below_S (S t k q : Nat)
    (ht_lt : t < S)
    (hp_odd : (S - t) % 2 = 1)
    (ht_dead : t * t + 2 * t < S)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ S)
    (hn_odd : (S * S + k) % 2 = 1)
    (hdvd : S * S + k = (S - t) * q) :
    False := by
  have hq_odd : q % 2 = 1 := by
    have hmod : ((S - t) * q) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hmod
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · simp [hq0] at hmod
    · exact hq1
  have hSt_odd : (S + t) % 2 = 1 := by omega
  have hdiff_sq : (S - t) * (S + t) + t * t = S * S := by
    have h1 : (S - t) * (S + t) = (S - t) * S + (S - t) * t := Nat.mul_add (S - t) S t
    have h2 : (S - t) * S + t * S = S * S := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h3 : (S - t) * t + t * t = S * t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h4 : t * S = S * t := Nat.mul_comm t S
    omega
  by_cases hq_le : q ≤ S + t
  · have hmul : (S - t) * q ≤ (S - t) * (S + t) := Nat.mul_le_mul_left (S - t) hq_le
    omega
  · have hq_ge : S + t + 2 ≤ q := by omega
    have hmul : (S - t) * (S + t + 2) ≤ (S - t) * q := Nat.mul_le_mul_left (S - t) hq_ge
    have hexp : (S - t) * (S + t + 2) + t * t + 2 * t = S * S + 2 * S := by
      have h1 : (S - t) * (S + t + 2) = (S - t) * (S + t) + (S - t) * 2 :=
        Nat.mul_add (S - t) (S + t) 2
      have h2 : (S - t) * 2 + 2 * t = 2 * S := by omega
      omega
    omega

/-- 2. Quadratic Repulsion Dead Zone Above `S`:
    Any odd factor `p = S + t` with `1 ≤ t ≤ S` and `t^2 < S + 2*t` jumps from
    `(S + t) * (S - t) = S^2 - t^2 ≤ S^2` straight to
    `(S + t) * (S - t + 2) = S^2 + 2*S + 2*t - t^2 > S^2 + S`,
    missing every odd slot `S^2 + k` in `(S^2, S^2 + S]`. -/
theorem dead_zone_above_S (S t k q : Nat)
    (_ht_lo : 1 ≤ t) (ht_hi : t ≤ S)
    (hp_odd : (S + t) % 2 = 1)
    (ht_dead : t * t < S + 2 * t)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ S)
    (hn_odd : (S * S + k) % 2 = 1)
    (hdvd : S * S + k = (S + t) * q) :
    False := by
  have hq_odd : q % 2 = 1 := by
    have hmod : ((S + t) * q) % 2 = 1 := by omega
    rw [Nat.mul_mod] at hmod
    rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
    · simp [hq0] at hmod
    · exact hq1
  have hSmt_odd : (S - t) % 2 = 1 := by omega
  have hdiff_sq : (S + t) * (S - t) + t * t = S * S := by
    have h1 : (S + t) * (S - t) = S * (S - t) + t * (S - t) := Nat.add_mul S t (S - t)
    have h2 : S * (S - t) + S * t = S * S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ht_hi]
    have h3 : t * (S - t) + t * t = t * S := by
      rw [← Nat.mul_add, Nat.sub_add_cancel ht_hi]
    have h4 : S * t = t * S := Nat.mul_comm S t
    omega
  by_cases hq_le : q ≤ S - t
  · have hmul : (S + t) * q ≤ (S + t) * (S - t) := Nat.mul_le_mul_left (S + t) hq_le
    omega
  · have hq_ge : S - t + 2 ≤ q := by omega
    have hmul : (S + t) * (S - t + 2) ≤ (S + t) * q := Nat.mul_le_mul_left (S + t) hq_ge
    have hexp : (S + t) * (S - t + 2) + t * t = S * S + 2 * S + 2 * t := by
      have h1 : (S + t) * (S - t + 2) = (S + t) * (S - t) + (S + t) * 2 :=
        Nat.mul_add (S + t) (S - t) 2
      omega
    omega

/-- 3. Four-Factor Ceiling Above `⌊√S⌋`:
    If `S < (z + 1)^2` and four factors `p1, p2, p3, p4` all exceed `z`,
    then their product exceeds `S^2 + S`. Thus every `z`-rough composite in
    `(S^2, S^2 + S]` has `Ω(n) ∈ {2, 3}`. -/
theorem no_four_factors_above_sqrt_S (S z p1 p2 p3 p4 : Nat)
    (hz : S < (z + 1) * (z + 1))
    (hp1 : z < p1) (hp2 : z < p2) (hp3 : z < p3) (hp4 : z < p4) :
    S * S + S < p1 * p2 * p3 * p4 := by
  have h12 : (z + 1) * (z + 1) ≤ p1 * p2 := Nat.mul_le_mul hp1 hp2
  have h34 : (z + 1) * (z + 1) ≤ p3 * p4 := Nat.mul_le_mul hp3 hp4
  have h1234 : ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) ≤ (p1 * p2) * (p3 * p4) :=
    Nat.mul_le_mul h12 h34
  have hS1 : (S + 1) * (S + 1) ≤ ((z + 1) * (z + 1)) * ((z + 1) * (z + 1)) :=
    Nat.mul_le_mul hz hz
  have hexp : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  have hassoc : (p1 * p2) * (p3 * p4) = p1 * p2 * p3 * p4 :=
    (Nat.mul_assoc (p1 * p2) p3 p4).symm
  omega

end GPSQuadraticRepulsion


/- === Module merged cleanly into unified Part file === -/
/-
  GPS_SquareTwoLock.lean
  Standalone zero-Mathlib Lean 4 formalization of the mod-4 and 2-square gnomon laws:
  1. sq_mod4: every integer square satisfies n^2 ≡ 0 or 1 (mod 4).
  2. unique_x_per_y_in_gnomon: for any fixed y, at most one integer x satisfies
     S^2 < x^2 - y^2 ≤ S^2 + S (spacing between consecutive gnomon layers is ≥ 2*S + 3 > S).
  3. mod4_h_parity_decoupling: if x^2 - y^2 = 2*h + 1, then h ≡ 0 (mod 2) forces
     (x odd, y even), while h ≡ 1 (mod 2) forces (x even, y odd).
-/

namespace GPSSquareTwoLock

/-- 1. Mod-4 Quadratic Residue Dichotomy: every natural square is 0 or 1 mod 4. -/
theorem sq_mod4 (n : Nat) : (n * n) % 4 = 0 ∨ (n * n) % 4 = 1 := by
  have hmod : (n * n) % 4 = ((n % 4) * (n % 4)) % 4 := Nat.mul_mod n n 4
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with h | h | h | h <;>
    simp [hmod, h]

/-- 2. Unique `x` per `y` in the Chamber Gnomon Band `(S^2, S^2 + S]`:
    For any fixed `y`, consecutive differences `(x + 1)^2 - x^2 = 2*x + 1 ≥ 2*S + 3 > S`
    exceed the entire chamber width `S`, so at most one `x` lands in `(S^2, S^2 + S]`. -/
theorem unique_x_per_y_in_gnomon (S y x1 x2 : Nat)
    (h1_lo : S * S < x1 * x1 - y * y) (h1_hi : x1 * x1 - y * y ≤ S * S + S)
    (h2_lo : S * S < x2 * x2 - y * y) (h2_hi : x2 * x2 - y * y ≤ S * S + S) :
    x1 = x2 := by
  have hx1_gt : S < x1 := by
    by_cases hle : x1 ≤ S
    · have hsq := Nat.mul_le_mul hle hle
      omega
    · omega
  have hx2_gt : S < x2 := by
    by_cases hle : x2 ≤ S
    · have hsq := Nat.mul_le_mul hle hle
      omega
    · omega
  rcases Nat.lt_trichotomy x1 x2 with hlt | heq | hgt
  · have hx2_ge : x1 + 1 ≤ x2 := hlt
    have hsq := Nat.mul_le_mul hx2_ge hx2_ge
    have hexp : (x1 + 1) * (x1 + 1) = x1 * x1 + 2 * x1 + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega
  · exact heq
  · have hx1_ge : x2 + 1 ≤ x1 := hgt
    have hsq := Nat.mul_le_mul hx1_ge hx1_ge
    have hexp : (x2 + 1) * (x2 + 1) = x2 * x2 + 2 * x2 + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega

/-- 3. Mod-4 `h`-Parity Checkerboard Decoupling:
    Writing an odd integer as `x^2 - y^2 = 2*h + 1`, the parity of `h` uniquely
    locks the parities of `(x, y)` into two disjoint sublattices:
    `h` even (`n ≡ 1 mod 4`) forces `(x odd, y even)`, and
    `h` odd (`n ≡ 3 mod 4`) forces `(x even, y odd)`. -/
theorem mod4_h_parity_decoupling (x y h : Nat)
    (hn : x * x = y * y + (2 * h + 1)) :
    (h % 2 = 0 → x % 2 = 1 ∧ y % 2 = 0) ∧
    (h % 2 = 1 → x % 2 = 0 ∧ y % 2 = 1) := by
  have hm : (x * x) % 4 = (y * y + (2 * h + 1)) % 4 := congrArg (· % 4) hn
  have hx : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Nat.mul_mod x x 4
  have hy : (y * y) % 4 = ((y % 4) * (y % 4)) % 4 := Nat.mul_mod y y 4
  rw [hx, Nat.add_mod, hy] at hm
  rcases (show x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 by omega) with hx4 | hx4 | hx4 | hx4 <;>
    rcases (show y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 by omega) with hy4 | hy4 | hy4 | hy4 <;>
    simp [hx4, hy4] at hm <;>
    constructor <;> intro hpar <;> omega

end GPSSquareTwoLock


/- === Module merged cleanly into unified Part file === -/
/-
  GPS_CircleAndCarryLock.lean
  Standalone zero-Mathlib Lean 4 formalization of:
  1. Base-S Carry-Layer Bijection: S = a * u + R and u * b = R * S + k
     imply u * (a * S + b) = S^2 + k, with b < S automatically.
  2. Half-Height Carry Ceiling: 2 * R < S for every divisor u in [1, S - 1].
  3. Exact Upper-Band Sparsity: every even carry layer R >= S / 3 has
     zero odd divisors u > R dividing S - R.
  4. Circle Annulus Mod-4 Lock: every odd sum a^2 + b^2 = S^2 + k (S even)
     lands strictly in Sub-chamber A (k % 4 = 1).
  5. Euler's Circle-Collision Identity (subtraction-free):
     two distinct lattice points (a1, b1), (a2, b2) on the same circle radius
     satisfy da * (2 * a2 + da) = db * (2 * b1 + db).
-/

namespace GPSCircleAndCarryLock

/-- Helper: every integer square satisfies `(n * n) % 4 = n % 2`. -/
private theorem sq_mod4_aux (n : Nat) : (n * n) % 4 = n % 2 := by
  rw [Nat.mul_mod]
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with h | h | h | h
  · rw [h]; omega
  · rw [h]; omega
  · rw [h]; omega
  · rw [h]; omega

/-- 1a. Base-S Carry-Layer Identity:
    `S = a * u + R` and `u * b = R * S + k` imply `u * (a * S + b) = S^2 + k`. -/
theorem carry_layer_identity (S a u R b k : Nat)
    (hS : a * u + R = S)
    (hub : u * b = R * S + k) :
    u * (a * S + b) = S * S + k := by
  have h1 : u * (a * S + b) = u * (a * S) + u * b := Nat.mul_add u (a * S) b
  have h2 : u * (a * S) = (a * u) * S := by
    rw [← Nat.mul_assoc, Nat.mul_comm u a]
  have h3 : S * S = (a * u) * S + R * S := by
    calc S * S = (a * u + R) * S := by rw [hS]
      _ = (a * u) * S + R * S := Nat.add_mul (a * u) R S
  omega

/-- 1b. Boundedness in the `S × S` box:
    Whenever `R < u` and `k < S`, the carry coordinate `b` automatically satisfies `b < S`. -/
theorem carry_b_lt_S (S u R b k : Nat)
    (hR : R < u)
    (hk : k < S)
    (hub : u * b = R * S + k) :
    b < S := by
  have hle : R + 1 ≤ u := by omega
  have hmul : (R + 1) * S ≤ u * S := Nat.mul_le_mul_right S hle
  have hexp : (R + 1) * S = R * S + S := by
    rw [Nat.add_mul, Nat.one_mul]
  have hlt : u * b < u * S := by omega
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- 2. Half-Height Carry Ceiling:
    For any divisor `u` with quotient `a ≥ 1` and remainder `R < u`, `2 * R < S`. -/
theorem carry_layer_below_half (S a u R : Nat)
    (ha : 1 ≤ a)
    (hR : R < u)
    (hS : a * u + R = S) :
    2 * R < S := by
  have hu : u ≤ a * u := by
    have h := Nat.mul_le_mul_right u ha
    rw [Nat.one_mul] at h
    exact h
  omega

/-- 3. Exact Upper-Band Sparsity:
    For even `S`, any even carry layer `R` with `3 * R ≥ S` has zero odd divisors
    `u > R` dividing `S - R` (i.e., `a * u + R = S` with `a ≥ 1` forces `u ≤ R`). -/
theorem even_carry_above_third_empty (S a u R : Nat)
    (hS_even : S % 2 = 0)
    (hR_even : R % 2 = 0)
    (hR_ge : S ≤ 3 * R)
    (ha_pos : 1 ≤ a)
    (hu_odd : u % 2 = 1)
    (hS : a * u + R = S) :
    u ≤ R := by
  have hau_even : (a * u) % 2 = 0 := by omega
  have ha_even : a % 2 = 0 := by
    rw [Nat.mul_mod, hu_odd] at hau_even
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
    · exact ha0
    · rw [ha1] at hau_even; omega
  have ha_ge2 : 2 ≤ a := by omega
  have h2u : 2 * u ≤ a * u := Nat.mul_le_mul_right u ha_ge2
  omega

/-- 4. Circle Annulus Mod-4 Lock:
    Any odd sum of two squares `a^2 + b^2 = S^2 + k` (with `S` even)
    strictly lands in Sub-chamber A (`k % 4 = 1`). -/
theorem circle_annulus_subA_mod4 (S a b k : Nat)
    (hS_even : S % 2 = 0)
    (hk_odd : k % 2 = 1)
    (heq : a * a + b * b = S * S + k) :
    k % 4 = 1 := by
  have ha4 : (a * a) % 4 = a % 2 := sq_mod4_aux a
  have hb4 : (b * b) % 4 = b % 2 := sq_mod4_aux b
  have hS4 : (S * S) % 4 = S % 2 := sq_mod4_aux S
  omega

/-- 5. Euler's Circle-Collision Identity (subtraction-free):
    Two distinct circle points `(a1, b1)` and `(a2, b2)` with `a1 = a2 + da`,
    `b2 = b1 + db` landing on the same radius satisfy
      `da * (2 * a2 + da) = db * (2 * b1 + db)`. -/
theorem circle_collision_euler_identity (a1 a2 da b1 b2 db : Nat)
    (ha : a2 + da = a1)
    (hb : b1 + db = b2)
    (heq : a1 * a1 + b1 * b1 = a2 * a2 + b2 * b2) :
    da * (2 * a2 + da) = db * (2 * b1 + db) := by
  have expand : ∀ x d : Nat, (x + d) * (x + d) = x * x + d * (2 * x + d) := fun x d => by
    have h1 : (x + d) * (x + d) = x * x + x * d + (d * x + d * d) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h2 : x * d = d * x := Nat.mul_comm x d
    have h3 : d * (2 * x + d) = d * (2 * x) + d * d := Nat.mul_add d (2 * x) d
    have h4 : d * (2 * x) = 2 * (d * x) := by
      rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
    omega
  have ha_sq : a1 * a1 = a2 * a2 + da * (2 * a2 + da) := by
    rw [← ha]; exact expand a2 da
  have hb_sq : b2 * b2 = b1 * b1 + db * (2 * b1 + db) := by
    rw [← hb]; exact expand b1 db
  omega

end GPSCircleAndCarryLock


/- === Module merged cleanly into unified Part file === -/
/-
  GPS_Giuga_Wedge_Firoozbakht.lean
  Lean 4.36.0 — Core Init only (zero Mathlib, zero Classical, zero sorry).

  Bundle C — Four Unified GPS Chamber & Conjecture Results:
    Part 1: Giuga & Agoh–Giuga Conjecture inside GPS Chambers
            - Odd-only lock for Agoh–Giuga counterexamples (`even_with_odd_prime_not_korselt`)
            - Upper half-chamber ceiling `p ≤ S` on `(S^2, S^2+S]` and `p < S` on `(S^2, S^2+S)`
            - Cubic Agoh–Giuga Lock `p^2 * (p - 1) + p ≤ n` (`S^{2/3}` ceiling inside chambers)
            - Impossibility of 2, 3, or 4 distinct odd prime factors for Giuga numbers
    Part 2: Exact Parabolic Shell Wedge Equivalence (`InWedge S u k`) & Odd-Shell Vanishing Law
            - `k` odd hits ONLY even integers in `(S^2, S^2+S)`
            - Exact iff characterization of Upper Half-Chamber Oppermann via Wedge misses
    Part 3: Goldbach Square-Wall Locks (`p + q = 2 * S^2`)
            - Mod-3 double lock (`p ≡ q ≡ 1 (mod 3)` for `3 ∤ S`)
            - Offset `S^2 - p` cannot be a square `v^2` (`1 ≤ v ≤ S - 2`)
    Part 4: Firoozbakht Conjecture Multi-Tier Linear-Gap Theorem
            - Pure-`Nat` Euler bound `(n + 1)^n < 3 * n^n` for all `1 ≤ n`
            - Generalized bound `(n + k)^n < 3^k * n^n` for all `1 ≤ n, 1 ≤ k`
            - Multi-tier Firoozbakht criterion `3^k ≤ p1 ∧ n*(p2 - p1) ≤ k*p1 => p2^n < p1^(n+1)`
-/

namespace GPS.BundleC

-- ============================================================
-- PART 0: Constructive Primality & Coprime Infrastructure
-- ============================================================

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem primes_coprime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.Coprime p q := by
  have hg1 : p.gcd q ∣ p := Nat.gcd_dvd_left p q
  have hg2 : p.gcd q ∣ q := Nat.gcd_dvd_right p q
  rcases hp.2 (p.gcd q) hg1 with h1 | h2
  · exact h1
  · exfalso
    rw [h2] at hg2
    rcases hq.2 p hg2 with ha | hb
    · have := hp.1; omega
    · exact hne hb

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  cases ha : decide (p ∣ a) with
  | true => exact Or.inl (of_decide_eq_true ha)
  | false =>
    have hnd : ¬ (p ∣ a) := of_decide_eq_false ha
    have hcop : Nat.Coprime p a := by
      have hg1 : p.gcd a ∣ p := Nat.gcd_dvd_left p a
      have hg2 : p.gcd a ∣ a := Nat.gcd_dvd_right p a
      rcases hp.2 (p.gcd a) hg1 with h1 | h2
      · exact h1
      · exfalso; rw [h2] at hg2; exact hnd hg2
    exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hcop h)

-- ============================================================
-- PART 1: Giuga & Agoh–Giuga Chamber Theorems
-- ============================================================

def IsGiugaFactor (n p : Nat) : Prop :=
  2 ≤ p ∧ p ∣ n ∧ p < n ∧ p ∣ (n / p - 1)

def IsKorseltFactor (n p : Nat) : Prop :=
  2 ≤ p ∧ p ∣ n ∧ p < n ∧ (p - 1) ∣ (n / p - 1)

/-- Any even `n ≥ 1` with an odd prime factor `p ≥ 3` cannot satisfy Korselt's criterion
    `(p - 1) ∣ (n - 1)`, so every Agoh–Giuga counterexample must be odd. -/
theorem even_with_odd_prime_not_korselt {n p : Nat} (hn : 1 ≤ n)
    (heven : n % 2 = 0) (hp3 : 3 ≤ p) (hpodd : p % 2 = 1) :
    ¬ ((p - 1) ∣ (n - 1)) := by
  intro hkor
  have h2p : 2 ∣ (p - 1) := ⟨(p - 1) / 2, by have := Nat.div_add_mod (p - 1) 2; omega⟩
  have h2n : 2 ∣ (n - 1) := Nat.dvd_trans h2p hkor
  obtain ⟨k, hk⟩ := h2n
  omega

/-- Every Giuga prime factor `p` (`p ∣ (n / p - 1)`) satisfies `p * (p + 1) ≤ n`. -/
theorem giuga_factor_gnomon_le {n p : Nat} (hg : IsGiugaFactor n p) :
    p * (p + 1) ≤ n := by
  rcases hg with ⟨hp2, ⟨m, hm⟩, hlt, hgd⟩
  have hm_eq : n / p = m := by
    have hp_pos : 0 < p := by omega
    rw [hm, Nat.mul_comm p m, Nat.mul_div_cancel m hp_pos]
  rw [hm_eq] at hgd
  have hm2 : 2 ≤ m := by
    cases m with
    | zero => rw [Nat.mul_zero] at hm; omega
    | succ m' =>
      cases m' with
      | zero => rw [Nat.mul_one] at hm; omega
      | succ _ => omega
  have hle : p ≤ m - 1 := Nat.le_of_dvd (by omega) hgd
  have hle2 : p + 1 ≤ m := by omega
  calc p * (p + 1) ≤ p * m := Nat.mul_le_mul_left p hle2
    _ = n := hm.symm

/-- On `(S^2, S^2 + S]` every Giuga factor satisfies `p ≤ S`; strictly inside `(S^2, S^2 + S)`, `p < S`. -/
theorem giuga_factor_lt_S_in_upper_chamber {S n p : Nat}
    (_hn1 : S * S < n) (hn2 : n < S * S + S) (hg : IsGiugaFactor n p) : p < S := by
  have hgn : p * (p + 1) ≤ n := giuga_factor_gnomon_le hg
  rcases Nat.lt_or_ge p S with hlt | hge
  · exact hlt
  · have h1 : S * (S + 1) ≤ p * (p + 1) := Nat.mul_le_mul hge (by omega)
    have h2 : S * S + S = S * (S + 1) := by rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Elementary coprimality of `p` and `p - 1`: if `p ∣ a` and `(p - 1) ∣ a` with `2 ≤ p`,
    then `p * (p - 1) ∣ a`. -/
theorem mul_pred_dvd_of_dvd_of_dvd {p a : Nat} (hp : 2 ≤ p)
    (h1 : p ∣ a) (h2 : (p - 1) ∣ a) : p * (p - 1) ∣ a := by
  obtain ⟨k, hk⟩ := h1
  have hsplit : a = (p - 1) * k + k := by
    calc a = p * k := hk
      _ = ((p - 1) + 1) * k := by congr 1; omega
      _ = (p - 1) * k + 1 * k := Nat.add_mul _ _ _
      _ = (p - 1) * k + k := by rw [Nat.one_mul]
  have hk_dvd : (p - 1) ∣ k := (Nat.dvd_add_right ⟨k, rfl⟩).mp (hsplit ▸ h2)
  obtain ⟨q, hq⟩ := hk_dvd
  refine ⟨q, ?_⟩
  rw [hk, hq, ← Nat.mul_assoc]

/-- **Cubic Agoh–Giuga Chamber Lock:**
    If `p` is BOTH a Giuga factor and a Korselt factor of `n`, then `p * p * (p - 1) + p ≤ n`,
    forcing every prime factor `p ≤ O(n^{1/3}) ~ S^{2/3}` inside GPS chambers. -/
theorem agoh_giuga_cubic_lock {n p : Nat}
    (hg : IsGiugaFactor n p) (hk : IsKorseltFactor n p) :
    p * p * (p - 1) + p ≤ n := by
  rcases hg with ⟨hp2, ⟨m, hm⟩, hlt, hgd⟩
  have hkor := hk.2.2.2
  have hp_pos : 0 < p := by omega
  have hm_eq : n / p = m := by rw [hm, Nat.mul_comm p m, Nat.mul_div_cancel m hp_pos]
  rw [hm_eq] at hgd hkor
  have hm2 : 2 ≤ m := by
    cases m with
    | zero => rw [Nat.mul_zero] at hm; omega
    | succ m' =>
      cases m' with
      | zero => rw [Nat.mul_one] at hm; omega
      | succ _ => omega
  have hprod : p * (p - 1) ∣ (m - 1) := mul_pred_dvd_of_dvd_of_dvd hp2 hgd hkor
  have hle : p * (p - 1) ≤ m - 1 := Nat.le_of_dvd (by omega) hprod
  have hm_ge : p * (p - 1) + 1 ≤ m := by omega
  calc p * p * (p - 1) + p
      = p * (p * (p - 1)) + p * 1 := by rw [Nat.mul_assoc, Nat.mul_one]
    _ = p * (p * (p - 1) + 1) := (Nat.mul_add _ _ _).symm
    _ ≤ p * m := Nat.mul_le_mul_left p hm_ge
    _ = n := hm.symm

/-- No product of `2` primes `p1 < p2` can satisfy Giuga's condition at `p2`. -/
theorem giuga_not_two_primes {p1 p2 : Nat} (_hp1 : 2 ≤ p1) (hlt : p1 < p2) :
    ¬ IsGiugaFactor (p1 * p2) p2 := by
  rintro ⟨_, _, _, hgd⟩
  have hp2_pos : 0 < p2 := by omega
  have hdiv : (p1 * p2) / p2 = p1 := Nat.mul_div_cancel p1 hp2_pos
  rw [hdiv] at hgd
  have hle : p2 ≤ p1 - 1 := Nat.le_of_dvd (by omega) hgd
  omega

/-- No product of `3` distinct odd primes `3 ≤ p1 < p2 < p3` can be a Giuga number. -/
theorem giuga_not_three_odd_primes {p1 p2 p3 : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3)
    (hodd1 : 3 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3)
    (hg1 : IsGiugaFactor (p1 * p2 * p3) p1)
    (hg2 : IsGiugaFactor (p1 * p2 * p3) p2)
    (hg3 : IsGiugaFactor (p1 * p2 * p3) p3) : False := by
  have hp1_pos : 0 < p1 := by omega
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have h5 : 5 ≤ p2 := by
    have hp2_odd : p2 % 2 = 1 := by
      cases h : p2 % 2 with
      | zero =>
        have hd : 2 ∣ p2 := ⟨p2 / 2, by have := Nat.div_add_mod p2 2; omega⟩
        rcases hp2.2 2 hd with h1 | h2 <;> omega
      | succ _ => omega
    omega
  have h7 : 7 ≤ p3 := by
    have hp3_odd : p3 % 2 = 1 := by
      cases h : p3 % 2 with
      | zero =>
        have hd : 2 ∣ p3 := ⟨p3 / 2, by have := Nat.div_add_mod p3 2; omega⟩
        rcases hp3.2 2 hd with h1 | h2 <;> omega
      | succ _ => omega
    omega
  have hd1 : p1 ∣ p2 * p3 - 1 := by
    have heq : (p1 * p2 * p3) / p1 = p2 * p3 := by
      rw [Nat.mul_assoc p1 p2 p3, Nat.mul_comm p1 (p2 * p3), Nat.mul_div_cancel _ hp1_pos]
    exact heq ▸ hg1.2.2.2
  have hd2 : p2 ∣ p1 * p3 - 1 := by
    have heq : (p1 * p2 * p3) / p2 = p1 * p3 := by
      rw [Nat.mul_right_comm p1 p2 p3, Nat.mul_div_cancel _ hp2_pos]
    exact heq ▸ hg2.2.2.2
  have hd3 : p3 ∣ p1 * p2 - 1 := by
    have heq : (p1 * p2 * p3) / p3 = p1 * p2 := Nat.mul_div_cancel _ hp3_pos
    exact heq ▸ hg3.2.2.2
  let S := p1 * p2 + p1 * p3 + p2 * p3
  have hS_ge : 1 ≤ S := by
    have : 15 ≤ p1 * p2 := Nat.mul_le_mul hodd1 h5
    dsimp [S]; omega
  have hP1 : p1 ∣ S - 1 := by
    have heq : S - 1 = p1 * (p2 + p3) + (p2 * p3 - 1) := by
      have : 1 ≤ p2 * p3 := Nat.mul_pos hp2_pos hp3_pos
      dsimp [S]; rw [Nat.mul_add]; omega
    exact heq ▸ Nat.dvd_add ⟨p2 + p3, rfl⟩ hd1
  have hP2 : p2 ∣ S - 1 := by
    have heq : S - 1 = p2 * (p1 + p3) + (p1 * p3 - 1) := by
      have : 1 ≤ p1 * p3 := Nat.mul_pos hp1_pos hp3_pos
      dsimp [S]; rw [Nat.mul_add, Nat.mul_comm p2 p1]; omega
    exact heq ▸ Nat.dvd_add ⟨p1 + p3, rfl⟩ hd2
  have hP3 : p3 ∣ S - 1 := by
    have heq : S - 1 = p3 * (p1 + p2) + (p1 * p2 - 1) := by
      have : 1 ≤ p1 * p2 := Nat.mul_pos hp1_pos hp2_pos
      dsimp [S]; rw [Nat.mul_add, Nat.mul_comm p3 p1, Nat.mul_comm p3 p2]; omega
    exact heq ▸ Nat.dvd_add ⟨p1 + p2, rfl⟩ hd3
  have hc12 : Nat.Coprime p1 p2 := primes_coprime hp1 hp2 (by omega)
  have h12d : p1 * p2 ∣ S - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc12 hP1 hP2
  have hc123 : Nat.Coprime (p1 * p2) p3 :=
    Nat.Coprime.mul_left (primes_coprime hp1 hp3 (by omega)) (primes_coprime hp2 hp3 (by omega))
  have hPd : p1 * p2 * p3 ∣ S - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc123 h12d hP3
  have hS1_gt : 0 < S - 1 := by
    have : 15 ≤ p1 * p2 := Nat.mul_le_mul hodd1 h5
    dsimp [S]; omega
  have hle_P : p1 * p2 * p3 ≤ S - 1 := Nat.le_of_dvd hS1_gt hPd
  have hb1 : 7 * (p1 * p2) ≤ p3 * (p1 * p2) := Nat.mul_le_mul_right _ h7
  have hb2 : 5 * (p1 * p3) ≤ p2 * (p1 * p3) := Nat.mul_le_mul_right _ h5
  have hb3 : 3 * (p2 * p3) ≤ p1 * (p2 * p3) := Nat.mul_le_mul_right _ hodd1
  have h105_1 : 105 * (p1 * p2) ≤ 15 * (p1 * p2 * p3) := by
    calc 105 * (p1 * p2) = (15 * 7) * (p1 * p2) := rfl
      _ = 15 * (7 * (p1 * p2)) := Nat.mul_assoc _ _ _
      _ ≤ 15 * (p3 * (p1 * p2)) := Nat.mul_le_mul_left 15 hb1
      _ = 15 * (p1 * p2 * p3) := by rw [Nat.mul_comm p3 (p1 * p2)]
  have h105_2 : 105 * (p1 * p3) ≤ 21 * (p1 * p2 * p3) := by
    calc 105 * (p1 * p3) = (21 * 5) * (p1 * p3) := rfl
      _ = 21 * (5 * (p1 * p3)) := Nat.mul_assoc _ _ _
      _ ≤ 21 * (p2 * (p1 * p3)) := Nat.mul_le_mul_left 21 hb2
      _ = 21 * (p1 * p2 * p3) := by
          congr 1; rw [← Nat.mul_assoc, Nat.mul_comm p2 p1, Nat.mul_assoc]
  have h105_3 : 105 * (p2 * p3) ≤ 35 * (p1 * p2 * p3) := by
    calc 105 * (p2 * p3) = (35 * 3) * (p2 * p3) := rfl
      _ = 35 * (3 * (p2 * p3)) := Nat.mul_assoc _ _ _
      _ ≤ 35 * (p1 * (p2 * p3)) := Nat.mul_le_mul_left 35 hb3
      _ = 35 * (p1 * p2 * p3) := by rw [← Nat.mul_assoc p1 p2 p3]
  have h105S : 105 * S ≤ 71 * (p1 * p2 * p3) := by
    have h71 : 15 * (p1 * p2 * p3) + 21 * (p1 * p2 * p3) + 35 * (p1 * p2 * p3) = 71 * (p1 * p2 * p3) := by
      rw [← Nat.add_mul, ← Nat.add_mul]
    calc 105 * S = 105 * (p1 * p2) + 105 * (p1 * p3) + 105 * (p2 * p3) := by
          dsimp [S]; rw [Nat.mul_add, Nat.mul_add]
      _ ≤ 15 * (p1 * p2 * p3) + 21 * (p1 * p2 * p3) + 35 * (p1 * p2 * p3) :=
          Nat.add_le_add (Nat.add_le_add h105_1 h105_2) h105_3
      _ = 71 * (p1 * p2 * p3) := h71
  have hP_pos : 0 < p1 * p2 * p3 := Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos
  have h105P : 105 * (p1 * p2 * p3) ≤ 105 * S := by omega
  omega

/-- Even `4` distinct odd primes `3 ≤ p1 < p2 < p3 < p4` cannot form a Giuga number
    (`1155 * S ≤ 886 * P < 1155 * P`). -/
theorem giuga_not_four_odd_primes {p1 p2 p3 p4 : Nat}
    (hp1 : IsPrime p1) (hp2 : IsPrime p2) (hp3 : IsPrime p3) (hp4 : IsPrime p4)
    (hodd1 : 3 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hg1 : IsGiugaFactor (p1 * p2 * p3 * p4) p1)
    (hg2 : IsGiugaFactor (p1 * p2 * p3 * p4) p2)
    (hg3 : IsGiugaFactor (p1 * p2 * p3 * p4) p3)
    (hg4 : IsGiugaFactor (p1 * p2 * p3 * p4) p4) : False := by
  have hp1_pos : 0 < p1 := by omega
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have hp4_pos : 0 < p4 := by omega
  have odd_of_ge3 : ∀ {q : Nat}, IsPrime q → 3 ≤ q → q % 2 = 1 := by
    intro q hqp hq3
    cases h : q % 2 with
    | zero =>
      have hd : 2 ∣ q := ⟨q / 2, by have := Nat.div_add_mod q 2; omega⟩
      rcases hqp.2 2 hd with h1 | h2 <;> omega
    | succ _ => omega
  have h5 : 5 ≤ p2 := by have := odd_of_ge3 hp2 (by omega); omega
  have h7 : 7 ≤ p3 := by have := odd_of_ge3 hp3 (by omega); omega
  have h11 : 11 ≤ p4 := by
    have hp4_odd := odd_of_ge3 hp4 (by omega)
    have h9 : 9 ≤ p4 := by omega
    have hne9 : p4 ≠ 9 := by
      intro h9eq; rw [h9eq] at hp4
      rcases hp4.2 3 ⟨3, rfl⟩ with ha | hb <;> omega
    omega
  have hd1 : p1 ∣ p2 * p3 * p4 - 1 := by
    have heq : (p1 * p2 * p3 * p4) / p1 = p2 * p3 * p4 := by
      calc (p1 * p2 * p3 * p4) / p1
          = (p1 * (p2 * p3 * p4)) / p1 := by rw [Nat.mul_assoc p1 p2 p3, Nat.mul_assoc p1 (p2 * p3) p4]
        _ = ((p2 * p3 * p4) * p1) / p1 := by rw [Nat.mul_comm]
        _ = p2 * p3 * p4 := Nat.mul_div_cancel _ hp1_pos
    exact heq ▸ hg1.2.2.2
  have hd2 : p2 ∣ p1 * p3 * p4 - 1 := by
    have heq : (p1 * p2 * p3 * p4) / p2 = p1 * p3 * p4 := by
      calc (p1 * p2 * p3 * p4) / p2
          = ((p1 * p3 * p4) * p2) / p2 := by
            congr 1; rw [Nat.mul_right_comm p1 p2 p3, Nat.mul_right_comm (p1 * p3) p2 p4]
        _ = p1 * p3 * p4 := Nat.mul_div_cancel _ hp2_pos
    exact heq ▸ hg2.2.2.2
  have hd3 : p3 ∣ p1 * p2 * p4 - 1 := by
    have heq : (p1 * p2 * p3 * p4) / p3 = p1 * p2 * p4 := by
      calc (p1 * p2 * p3 * p4) / p3
          = ((p1 * p2 * p4) * p3) / p3 := by rw [Nat.mul_right_comm (p1 * p2) p3 p4]
        _ = p1 * p2 * p4 := Nat.mul_div_cancel _ hp3_pos
    exact heq ▸ hg3.2.2.2
  have hd4 : p4 ∣ p1 * p2 * p3 - 1 := by
    have heq : (p1 * p2 * p3 * p4) / p4 = p1 * p2 * p3 := Nat.mul_div_cancel _ hp4_pos
    exact heq ▸ hg4.2.2.2
  let t1 := p2 * p3 * p4
  let t2 := p1 * p3 * p4
  let t3 := p1 * p2 * p4
  let t4 := p1 * p2 * p3
  let S := t1 + t2 + t3 + t4
  let P := p1 * p2 * p3 * p4
  have ht1_pos : 1 ≤ t1 := Nat.mul_pos (Nat.mul_pos hp2_pos hp3_pos) hp4_pos
  have ht2_pos : 1 ≤ t2 := Nat.mul_pos (Nat.mul_pos hp1_pos hp3_pos) hp4_pos
  have ht3_pos : 1 ≤ t3 := Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp4_pos
  have ht4_pos : 1 ≤ t4 := Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos
  have hp1_div_t234 : p1 ∣ t2 + t3 + t4 := by
    refine ⟨p3 * p4 + p2 * p4 + p2 * p3, ?_⟩
    dsimp [t2, t3, t4]
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have hp2_div_t134 : p2 ∣ t1 + t3 + t4 := by
    refine ⟨p3 * p4 + p1 * p4 + p1 * p3, ?_⟩
    dsimp [t1, t3, t4]
    rw [Nat.mul_add, Nat.mul_add]
    have hx : p2 * (p3 * p4) = p2 * p3 * p4 := (Nat.mul_assoc _ _ _).symm
    have hy : p2 * (p1 * p4) = p1 * p2 * p4 := by rw [← Nat.mul_assoc, Nat.mul_comm p2 p1]
    have hz : p2 * (p1 * p3) = p1 * p2 * p3 := by rw [← Nat.mul_assoc, Nat.mul_comm p2 p1]
    rw [hx, hy, hz]
  have hP1 : p1 ∣ S - 1 := by
    have heq : S - 1 = (t2 + t3 + t4) + (t1 - 1) := by dsimp [S]; omega
    exact heq ▸ Nat.dvd_add hp1_div_t234 hd1
  have hP2 : p2 ∣ S - 1 := by
    have heq : S - 1 = (t1 + t3 + t4) + (t2 - 1) := by dsimp [S]; omega
    exact heq ▸ Nat.dvd_add hp2_div_t134 hd2
  have hp3_div_t124 : p3 ∣ t1 + t2 + t4 := by
    refine ⟨p2 * p4 + p1 * p4 + p1 * p2, ?_⟩
    dsimp [t1, t2, t4]
    rw [Nat.mul_add, Nat.mul_add]
    have hx : p3 * (p2 * p4) = p2 * p3 * p4 := by rw [← Nat.mul_assoc, Nat.mul_comm p3 p2]
    have hy : p3 * (p1 * p4) = p1 * p3 * p4 := by rw [← Nat.mul_assoc, Nat.mul_comm p3 p1]
    have hz : p3 * (p1 * p2) = p1 * p2 * p3 := Nat.mul_comm p3 (p1 * p2)
    rw [hx, hy, hz]
  have hP3 : p3 ∣ S - 1 := by
    have heq : S - 1 = (t1 + t2 + t4) + (t3 - 1) := by dsimp [S]; omega
    exact heq ▸ Nat.dvd_add hp3_div_t124 hd3
  have hp4_div_t123 : p4 ∣ t1 + t2 + t3 := by
    refine ⟨p2 * p3 + p1 * p3 + p1 * p2, ?_⟩
    dsimp [t1, t2, t3]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm p4 (p2 * p3), Nat.mul_comm p4 (p1 * p3), Nat.mul_comm p4 (p1 * p2)]
  have hP4 : p4 ∣ S - 1 := by
    have heq : S - 1 = (t1 + t2 + t3) + (t4 - 1) := by dsimp [S]; omega
    exact heq ▸ Nat.dvd_add hp4_div_t123 hd4
  have hc12 : Nat.Coprime p1 p2 := primes_coprime hp1 hp2 (by omega)
  have h12d : p1 * p2 ∣ S - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc12 hP1 hP2
  have hc123 : Nat.Coprime (p1 * p2) p3 :=
    Nat.Coprime.mul_left (primes_coprime hp1 hp3 (by omega)) (primes_coprime hp2 hp3 (by omega))
  have h123d : p1 * p2 * p3 ∣ S - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc123 h12d hP3
  have hc1234 : Nat.Coprime (p1 * p2 * p3) p4 :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (primes_coprime hp1 hp4 (by omega)) (primes_coprime hp2 hp4 (by omega)))
      (primes_coprime hp3 hp4 (by omega))
  have hPd : P ∣ S - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc1234 h123d hP4
  have hS1_pos : 0 < S - 1 := by dsimp [S]; omega
  have hle_P : P ≤ S - 1 := Nat.le_of_dvd hS1_pos hPd
  have ht1P : 3 * t1 ≤ P := by
    calc 3 * t1 ≤ p1 * t1 := Nat.mul_le_mul_right t1 hodd1
      _ = P := by dsimp [t1, P]; rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have ht2P : 5 * t2 ≤ P := by
    calc 5 * t2 ≤ p2 * t2 := Nat.mul_le_mul_right t2 h5
      _ = P := by dsimp [t2, P]; rw [← Nat.mul_assoc, Nat.mul_left_comm p2 p1 p3, Nat.mul_assoc p1 p2 p3, ← Nat.mul_assoc]
  have ht3P : 7 * t3 ≤ P := by
    calc 7 * t3 ≤ p3 * t3 := Nat.mul_le_mul_right t3 h7
      _ = P := by dsimp [t3, P]; rw [← Nat.mul_assoc, Nat.mul_comm p3 (p1 * p2), Nat.mul_assoc (p1 * p2) p3 p4]
  have ht4P : 11 * t4 ≤ P := by
    calc 11 * t4 ≤ p4 * t4 := Nat.mul_le_mul_right t4 h11
      _ = P := by dsimp [t4, P]; exact Nat.mul_comm p4 (p1 * p2 * p3)
  have hb1 : 1155 * t1 ≤ 385 * P := by
    calc 1155 * t1 = (385 * 3) * t1 := rfl
      _ = 385 * (3 * t1) := Nat.mul_assoc _ _ _
      _ ≤ 385 * P := Nat.mul_le_mul_left 385 ht1P
  have hb2 : 1155 * t2 ≤ 231 * P := by
    calc 1155 * t2 = (231 * 5) * t2 := rfl
      _ = 231 * (5 * t2) := Nat.mul_assoc _ _ _
      _ ≤ 231 * P := Nat.mul_le_mul_left 231 ht2P
  have hb3 : 1155 * t3 ≤ 165 * P := by
    calc 1155 * t3 = (165 * 7) * t3 := rfl
      _ = 165 * (7 * t3) := Nat.mul_assoc _ _ _
      _ ≤ 165 * P := Nat.mul_le_mul_left 165 ht3P
  have hb4 : 1155 * t4 ≤ 105 * P := by
    calc 1155 * t4 = (105 * 11) * t4 := rfl
      _ = 105 * (11 * t4) := Nat.mul_assoc _ _ _
      _ ≤ 105 * P := Nat.mul_le_mul_left 105 ht4P
  have h1155S : 1155 * S ≤ 886 * P := by
    have h886 : 385 * P + 231 * P + 165 * P + 105 * P = 886 * P := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    calc 1155 * S = 1155 * t1 + 1155 * t2 + 1155 * t3 + 1155 * t4 := by
          dsimp [S]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
      _ ≤ 385 * P + 231 * P + 165 * P + 105 * P :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb1 hb2) hb3) hb4
      _ = 886 * P := h886
  have hP_pos : 0 < P := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1_pos hp2_pos) hp3_pos) hp4_pos
  omega

-- ============================================================
-- PART 2: Exact Parabolic Shell Wedge Equivalence & Odd-Shell Law
-- ============================================================

def InWedge (S u k : Nat) : Prop :=
  1 ≤ u ∧ u + 2 ≤ S ∧ 1 ≤ k ∧ (k - 1) * S < u * (u + k) ∧ u * (u + k) < k * S

def wedgeY (S u k : Nat) : Nat :=
  (S - u) * (S + u + k)

/-- Fundamental Parabolic Shell identity: `(S - u)*(S + u + k) + u^2 = S^2 + k*(S - u)`. -/
theorem wedgeY_eq_gnomon_shift {S u k : Nat} (hu : u ≤ S) :
    wedgeY S u k + u * u = S * S + k * (S - u) := by
  dsimp [wedgeY]
  let a := S - u
  have hS : S = a + u := (Nat.sub_add_cancel hu).symm
  have h1 : S + u + k = a + (2 * u + k) := by rw [hS]; omega
  have hl : a * (a + (2 * u + k)) + u * u = a * a + 2 * (a * u) + a * k + u * u := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm a 2 u, ← Nat.mul_assoc]
    omega
  have hr : (a + u) * (a + u) + k * a = a * a + 2 * (a * u) + a * k + u * u := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm u a, Nat.mul_comm k a]
    omega
  calc a * (S + u + k) + u * u
      = a * (a + (2 * u + k)) + u * u := by rw [h1]
    _ = a * a + 2 * (a * u) + a * k + u * u := hl
    _ = (a + u) * (a + u) + k * a := hr.symm
    _ = S * S + k * (S - u) := by rw [← hS]

/-- **Odd-Shell Vanishing Law:** Every lattice point `(u, k)` in the wedge with odd tilt `k`
    produces an even composite `wedgeY S u k`. -/
theorem odd_tilt_shell_even_only (S u k : Nat) (hk : k % 2 = 1) (hu : u ≤ S) :
    (wedgeY S u k) % 2 = 0 := by
  dsimp [wedgeY]
  let a := S - u
  have hS : S = a + u := (Nat.sub_add_cancel hu).symm
  have hsum : a + (S + u + k) = 2 * (a + u) + k := by rw [hS]; omega
  cases ha : a % 2 with
  | zero =>
    have h2a : 2 ∣ a := ⟨a / 2, by have := Nat.div_add_mod a 2; omega⟩
    have hmul : 2 ∣ a * (S + u + k) := Nat.dvd_trans h2a ⟨S + u + k, rfl⟩
    obtain ⟨t, ht⟩ := hmul
    show (a * (S + u + k)) % 2 = 0
    rw [ht]; omega
  | succ _ =>
    have ha1 : a % 2 = 1 := by omega
    have hb0 : (S + u + k) % 2 = 0 := by omega
    have h2b : 2 ∣ (S + u + k) := ⟨(S + u + k) / 2, by have := Nat.div_add_mod (S + u + k) 2; omega⟩
    have hmul : 2 ∣ a * (S + u + k) := Nat.dvd_trans h2b ⟨a, Nat.mul_comm _ _⟩
    obtain ⟨t, ht⟩ := hmul
    show (a * (S + u + k)) % 2 = 0
    rw [ht]; omega

/-- Every composite `y = a * b` (`2 ≤ a ≤ b`) in `(S^2, S^2 + S)` maps to a lattice point `(u, k)`
    inside the Parabolic Shell Wedge with `wedgeY S u k = y`. -/
theorem composite_upper_chamber_in_wedge {S y a b : Nat}
    (ha2 : 2 ≤ a) (hab : a ≤ b) (hy : y = a * b) (hy1 : S * S < y) (hy2 : y < S * S + S) :
    ∃ u k : Nat, InWedge S u k ∧ wedgeY S u k = y := by
  have ha_lt_S : a < S := by
    rcases Nat.lt_or_ge a S with hlt | hge
    · exact hlt
    · exfalso
      rcases Nat.eq_or_lt_of_le hge with haS | ha_gt
      · rw [← haS] at hy
        rcases Nat.lt_or_ge b (S + 1) with hb_lt | hb_ge
        · have : y ≤ S * S := hy ▸ Nat.mul_le_mul_left S (by omega)
          omega
        · have : S * (S + 1) ≤ y := hy ▸ Nat.mul_le_mul_left S hb_ge
          have hSS : S * S + S = S * (S + 1) := by rw [Nat.mul_add, Nat.mul_one]
          omega
      · have h1 : (S + 1) * (S + 1) ≤ a * b := Nat.mul_le_mul ha_gt (by omega)
        have h2 : S * S + S < (S + 1) * (S + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        omega
  let u := S - a
  have hu1 : 1 ≤ u := by dsimp [u]; omega
  have huS : u + 2 ≤ S := by dsimp [u]; omega
  have ha_eq : a = S - u := by dsimp [u]; omega
  have hb_gt : S + u < b := by
    rcases Nat.lt_or_ge (S + u) b with hlt | hle
    · exact hlt
    · exfalso
      have h1 : (S - u) * b ≤ (S - u) * (S + u) := Nat.mul_le_mul_left _ hle
      have hdiff : (S - u) * (S + u) + u * u = S * S := by
        have h := wedgeY_eq_gnomon_shift (S := S) (u := u) (k := 0) (by omega)
        dsimp [wedgeY] at h
        rw [Nat.zero_mul, Nat.add_zero] at h
        exact h
      have h2 : y ≤ (S - u) * (S + u) := by
        calc y = a * b := hy
          _ = (S - u) * b := by rw [ha_eq]
          _ ≤ (S - u) * (S + u) := h1
      omega
  let k := b - (S + u)
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hy_w : wedgeY S u k = y := by
    dsimp [wedgeY, k]; rw [← ha_eq, hy]; congr 1; omega
  have hsh : y + u * u = S * S + k * (S - u) := by
    rw [← hy_w]; exact wedgeY_eq_gnomon_shift (S := S) (u := u) (k := k) (by omega)
  have hupper : u * (u + k) < k * S := by
    have hmul : k * (S - u) + k * u = k * S := by
      rw [← Nat.mul_add]; congr 1; omega
    have h1 : u * u < k * (S - u) := by omega
    have h2 : u * (u + k) = u * u + u * k := Nat.mul_add _ _ _
    rw [h2, Nat.mul_comm u k]; omega
  have hlower : (k - 1) * S < u * (u + k) := by
    have hmul : k * (S - u) + k * u = k * S := by
      rw [← Nat.mul_add]; congr 1; omega
    have hpred : (k - 1) * S + S = k * S := by
      have : k = (k - 1) + 1 := by omega
      calc (k - 1) * S + S = (k - 1) * S + 1 * S := by rw [Nat.one_mul]
        _ = ((k - 1) + 1) * S := (Nat.add_mul _ _ _).symm
        _ = k * S := by rw [← this]
    have h1 : k * (S - u) < S + u * u := by omega
    have h2 : u * (u + k) = u * u + k * u := by rw [Nat.mul_add, Nat.mul_comm u k]
    omega
  exact ⟨u, k, ⟨hu1, huS, hk1, hlower, hupper⟩, hy_w⟩

/-- Every lattice point `(u, k)` in the Parabolic Shell Wedge produces a composite in `(S^2, S^2 + S)`. -/
theorem in_wedge_is_composite_upper {S u k : Nat} (hw : InWedge S u k) :
    S * S < wedgeY S u k ∧ wedgeY S u k < S * S + S ∧ ¬ IsPrime (wedgeY S u k) := by
  rcases hw with ⟨hu1, huS, hk1, hlo, hhi⟩
  have hsh : wedgeY S u k + u * u = S * S + k * (S - u) := wedgeY_eq_gnomon_shift (by omega)
  have hmul : k * (S - u) + k * u = k * S := by rw [← Nat.mul_add]; congr 1; omega
  have hpred : (k - 1) * S + S = k * S := by
    have : k = (k - 1) + 1 := by omega
    calc (k - 1) * S + S = (k - 1) * S + 1 * S := by rw [Nat.one_mul]
      _ = ((k - 1) + 1) * S := (Nat.add_mul _ _ _).symm
      _ = k * S := by rw [← this]
  have hu2 : u * (u + k) = u * u + k * u := by rw [Nat.mul_add, Nat.mul_comm u k]
  have hy1 : S * S < wedgeY S u k := by omega
  have hy2 : wedgeY S u k < S * S + S := by omega
  have hnp : ¬ IsPrime (wedgeY S u k) := by
    intro hp
    have hdvd : (S - u) ∣ wedgeY S u k := ⟨S + u + k, rfl⟩
    rcases hp.2 (S - u) hdvd with h1 | h2
    · omega
    · have hgt : 1 < S + u + k := by omega
      have hpos : 0 < S - u := by omega
      have hlt : S - u < (S - u) * (S + u + k) := by
        calc S - u = (S - u) * 1 := (Nat.mul_one _).symm
          _ < (S - u) * (S + u + k) := Nat.mul_lt_mul_of_pos_left hgt hpos
      dsimp [wedgeY] at h2; omega
  exact ⟨hy1, hy2, hnp⟩

/-- **Wedge-Shadow Oppermann Equivalence:**
    For odd `y ∈ (S^2, S^2 + S)` (`3 ≤ S`, `y % 2 = 1`), `y` is prime iff `y` is missed by ALL
    even-tilt projections `wedgeY S u (2 * m)` in the Parabolic Shell Wedge. -/
theorem odd_upper_chamber_prime_iff_wedge_miss {S y : Nat}
    (_hS : 3 ≤ S) (hy_odd : y % 2 = 1) (hy1 : S * S < y) (hy2 : y < S * S + S) :
    IsPrime y ↔ (∀ u m : Nat, InWedge S u (2 * m) → wedgeY S u (2 * m) ≠ y) := by
  constructor
  · intro hp u m hw heq
    have hc := (in_wedge_is_composite_upper hw).2.2
    rw [heq] at hc
    exact hc hp
  · intro hmiss
    have hy_ge2 : 2 ≤ y := by
      have : 9 ≤ S * S := Nat.mul_le_mul _hS _hS
      omega
    refine ⟨hy_ge2, fun d hdvd => ?_⟩
    cases Nat.eq_or_lt_of_le (Nat.zero_le d) with
    | inl h0 =>
      rw [← h0] at hdvd; obtain ⟨t, ht⟩ := hdvd; rw [Nat.zero_mul] at ht; omega
    | inr hd_pos =>
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with
        | zero => rw [Nat.mul_zero] at hq; omega
        | succ _ => omega
      rcases Nat.lt_or_ge d 2 with hd1 | hd2
      · exact Or.inl (by omega)
      · rcases Nat.lt_or_ge q 2 with hq1 | hq2
        · have : q = 1 := by omega
          rw [this, Nat.mul_one] at hq
          exact Or.inr hq.symm
        · exfalso
          rcases Nat.le_total d q with hdq | hqd
          · obtain ⟨u, k, hw, heq⟩ := composite_upper_chamber_in_wedge hd2 hdq hq hy1 hy2
            have hk_even : k % 2 = 0 := by
              cases hkmod : k % 2 with
              | zero => rfl
              | succ r =>
                have hk1 : k % 2 = 1 := by omega
                have hev := odd_tilt_shell_even_only S u k hk1 (by rcases hw with ⟨_, huS, _⟩; omega)
                rw [heq] at hev; omega
            let m := k / 2
            have hk2m : k = 2 * m := by have := Nat.div_add_mod k 2; omega
            rw [hk2m] at hw heq
            exact hmiss u m hw heq
          · have hq' : y = q * d := by rw [hq, Nat.mul_comm]
            obtain ⟨u, k, hw, heq⟩ := composite_upper_chamber_in_wedge hq2 hqd hq' hy1 hy2
            have hk_even : k % 2 = 0 := by
              cases hkmod : k % 2 with
              | zero => rfl
              | succ r =>
                have hk1 : k % 2 = 1 := by omega
                have hev := odd_tilt_shell_even_only S u k hk1 (by rcases hw with ⟨_, huS, _⟩; omega)
                rw [heq] at hev; omega
            let m := k / 2
            have hk2m : k = 2 * m := by have := Nat.div_add_mod k 2; omega
            rw [hk2m] at hw heq
            exact hmiss u m hw heq

-- ============================================================
-- PART 3: Goldbach Square-Wall Locks (`p + q = 2 * S^2`)
-- ============================================================

/-- For any Goldbach partition `p + q = 2 * S^2` (`3 < p`, `3 < q`) at a square `S` with `3 ∤ S`,
    both primes are forced into the `1 (mod 3)` lane: `p % 3 = 1 ∧ q % 3 = 1`. -/
theorem goldbach_square_double_mod3_lock {S p q : Nat}
    (hS : S % 3 ≠ 0) (hp3 : 3 < p) (hq3 : 3 < q) (hp : IsPrime p) (hq : IsPrime q)
    (hsum : p + q = 2 * S * S) : p % 3 = 1 ∧ q % 3 = 1 := by
  have mod3_ne0 : ∀ {x : Nat}, 3 < x → IsPrime x → x % 3 ≠ 0 := by
    intro x hx3 hxp h0
    have hd : 3 ∣ x := ⟨x / 3, by have := Nat.div_add_mod x 3; omega⟩
    rcases hxp.2 3 hd with h1 | h2 <;> omega
  have hp_ne : p % 3 ≠ 0 := mod3_ne0 hp3 hp
  have hq_ne : q % 3 ≠ 0 := mod3_ne0 hq3 hq
  have hS2_mod3 : (S * S) % 3 = 1 := by
    let r := S % 3
    let q := S / 3
    have hdiv : S = 3 * q + r := (Nat.div_add_mod S 3).symm
    have heq : S * S = 3 * (3 * q * q + 2 * q * r) + r * r := by
      rw [hdiv]
      calc (3 * q + r) * (3 * q + r)
          = 3 * q * (3 * q) + 3 * q * r + r * (3 * q) + r * r := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        _ = 3 * (3 * q * q + 2 * q * r) + r * r := by
            have ha : 3 * q * (3 * q) = 3 * (3 * q * q) := by
              rw [Nat.mul_assoc 3 q (3 * q), Nat.mul_left_comm q 3 q, ← Nat.mul_assoc 3 3 (q * q),
                  Nat.mul_assoc 3 3 (q * q), ← Nat.mul_assoc 3 q q]
            have hb : 3 * q * r + r * (3 * q) = 3 * (2 * q * r) := by
              rw [Nat.mul_comm r (3 * q), Nat.mul_assoc 3 q r, ← Nat.mul_add]
              congr 1
              calc q * r + q * r = (1 * (q * r) + 1 * (q * r)) := by rw [Nat.one_mul]
                _ = 2 * (q * r) := by rw [← Nat.add_mul]
                _ = 2 * q * r := (Nat.mul_assoc 2 q r).symm
            rw [Nat.mul_add 3 (3 * q * q) (2 * q * r), ← ha, ← hb]
            omega
    have hr_cases : r = 1 ∨ r = 2 := by
      have hlt : S % 3 < 3 := Nat.mod_lt S (by omega)
      cases hr : S % 3 with
      | zero => exfalso; exact hS hr
      | succ r' =>
        cases r' with
        | zero => exact Or.inl (by dsimp [r]; exact hr)
        | succ r'' =>
          cases r'' with
          | zero => exact Or.inr (by dsimp [r]; exact hr)
          | succ _ => exfalso; omega
    rcases hr_cases with hr1 | hr2
    · rw [heq, hr1]; omega
    · rw [heq, hr2]; omega
  have h2S2 : (2 * S * S) % 3 = 2 := by
    let t := (S * S) / 3
    have hdiv2 : S * S = 3 * t + 1 := by
      have := Nat.div_add_mod (S * S) 3; dsimp [t]; omega
    calc (2 * S * S) % 3 = (2 * (S * S)) % 3 := by rw [Nat.mul_assoc]
      _ = (2 * (3 * t + 1)) % 3 := congrArg (fun z => (2 * z) % 3) hdiv2
      _ = (3 * (2 * t) + 2) % 3 := by
          rw [Nat.mul_add, Nat.mul_left_comm 2 3 t, Nat.mul_one]
      _ = 2 % 3 := Nat.mul_add_mod 3 (2 * t) 2
      _ = 2 := rfl
  have hdiv_p := (Nat.div_add_mod p 3).symm
  have hdiv_q := (Nat.div_add_mod q 3).symm
  have hlt_p : p % 3 < 3 := Nat.mod_lt p (by omega)
  have hlt_q : q % 3 < 3 := Nat.mod_lt q (by omega)
  cases hpr : p % 3 with
  | zero => exfalso; exact hp_ne hpr
  | succ p' =>
    cases hqr : q % 3 with
    | zero => exfalso; exact hq_ne hqr
    | succ q' =>
      cases p' with
      | zero =>
        cases q' with
        | zero => exact ⟨rfl, rfl⟩
        | succ q'' =>
          cases q'' with
          | zero =>
            exfalso
            have hmod_sum : (p + q) % 3 = 0 := by
              rw [hdiv_p, hdiv_q, hpr, hqr]
              have h3 : 3 * (p / 3) + 1 + (3 * (q / 3) + 2) = 3 * (p / 3 + q / 3 + 1) + 0 := by omega
              rw [h3, Nat.mul_add_mod]
            rw [hsum, h2S2] at hmod_sum; contradiction
          | succ _ => exfalso; omega
      | succ p'' =>
        cases p'' with
        | zero =>
          cases q' with
          | zero =>
            exfalso
            have hmod_sum : (p + q) % 3 = 0 := by
              rw [hdiv_p, hdiv_q, hpr, hqr]
              have h3 : 3 * (p / 3) + 2 + (3 * (q / 3) + 1) = 3 * (p / 3 + q / 3 + 1) + 0 := by omega
              rw [h3, Nat.mul_add_mod]
            rw [hsum, h2S2] at hmod_sum; contradiction
          | succ q'' =>
            cases q'' with
            | zero =>
              exfalso
              have hmod_sum : (p + q) % 3 = 1 := by
                rw [hdiv_p, hdiv_q, hpr, hqr]
                have h3 : 3 * (p / 3) + 2 + (3 * (q / 3) + 2) = 3 * (p / 3 + q / 3 + 1) + 1 := by omega
                rw [h3, Nat.mul_add_mod]
              rw [hsum, h2S2] at hmod_sum; contradiction
            | succ _ => exfalso; omega
        | succ _ => exfalso; omega

/-- In any Goldbach pair `(S^2 - d, S^2 + d)` around `S^2`, `d` cannot be a square `v^2` for `1 ≤ v ≤ S - 2`. -/
theorem goldbach_square_offset_not_square {S d v : Nat}
    (hv : 1 ≤ v) (hvs : v ≤ S) (hd : d = v * v) (hp : IsPrime (S * S - d)) :
    S - 1 ≤ v := by
  rcases Nat.lt_or_ge v (S - 1) with hlt | hge
  · exfalso
    have hfac : S * S - d = (S - v) * (S + v) := by
      have hu : S - v + v = S := Nat.sub_add_cancel hvs
      calc S * S - d = S * S - v * v := by rw [hd]
        _ = (S - v) * (S + v) := by
            have h := wedgeY_eq_gnomon_shift (S := S) (u := v) (k := 0) hvs
            dsimp [wedgeY] at h
            rw [Nat.zero_mul, Nat.add_zero] at h
            omega
    have hdvd : (S - v) ∣ S * S - d := ⟨S + v, hfac⟩
    rcases hp.2 (S - v) hdvd with h1 | h2
    · omega
    · have hgt : 1 < S + v := by omega
      have hpos : 0 < S - v := by omega
      have : S - v < (S - v) * (S + v) := by
        calc S - v = (S - v) * 1 := (Nat.mul_one _).symm
          _ < (S - v) * (S + v) := Nat.mul_lt_mul_of_pos_left hgt hpos
      omega
  · exact hge

-- ============================================================
-- PART 4: Firoozbakht Multi-Tier Linear-Gap Theorem (Pure Nat)
-- ============================================================

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' => rfl
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      unfold binom
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_one : ∀ n : Nat, binom n 1 = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => unfold binom; rw [binom_zero, ih]; omega

theorem mul_binom_complement_eq : ∀ n k : Nat,
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  intro n
  induction n with
  | zero =>
    intro k
    have : binom 0 (k + 1) = 0 := rfl
    rw [this, Nat.mul_zero, Nat.zero_sub, Nat.zero_mul]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [Nat.zero_add, Nat.one_mul, binom_one, binom_zero, Nat.sub_zero, Nat.mul_one]
    | succ j =>
      unfold binom
      rw [Nat.mul_add, ih (j + 1)]
      cases Nat.lt_or_ge n (j + 1) with
      | inl hlt =>
        have hz : binom n (j + 1) = 0 := binom_eq_zero_of_lt n (j + 1) hlt
        rw [hz, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
        have hnz : n + 1 - (j + 1) = 0 := by omega
        rw [hnz, Nat.zero_mul]
      | inr hle =>
        have ihj := ih j
        have hl : (j + 1 + 1) * binom n (j + 1) + (n - (j + 1)) * binom n (j + 1) =
            (n + 1) * binom n (j + 1) := by
          rw [← Nat.add_mul]
          congr 1; omega
        have hr : (n + 1 - (j + 1)) * (binom n j + binom n (j + 1)) =
            (n + 1) * binom n (j + 1) := by
          have hnj : n + 1 - (j + 1) = n - j := by omega
          rw [hnj, Nat.mul_add, ← ihj, ← Nat.add_mul]
          congr 1; omega
        rw [hl, hr]

/-- Key Euler bound ingredient: `2^(k - 1) * binom n k ≤ n^k` for all `1 ≤ k`. -/
theorem pow2_mul_binom_le (n : Nat) : ∀ k : Nat, 1 ≤ k → 2 ^ (k - 1) * binom n k ≤ n ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.one_mul, binom_one, Nat.pow_one]
      exact Nat.le_refl n
    | succ j' =>
      have ih' := ih (by omega)
      have hsub1 : j' + 1 + 1 - 1 = (j' + 1 - 1) + 1 := by omega
      have hsub2 : j' + 1 - 1 = j' := by omega
      have h2le : 2 * binom n (j' + 2) ≤ (j' + 2) * binom n (j' + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      have hcomp := mul_binom_complement_eq n (j' + 1)
      have hsub_le : (n - (j' + 1)) * binom n (j' + 1) ≤ n * binom n (j' + 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le n (j' + 1))
      have hstep : 2 * binom n (j' + 2) ≤ n * binom n (j' + 1) :=
        Nat.le_trans h2le (hcomp ▸ hsub_le)
      calc 2 ^ (j' + 1 + 1 - 1) * binom n (j' + 1 + 1)
          = (2 ^ j' * 2) * binom n (j' + 2) := by rw [hsub1, hsub2, Nat.pow_succ]
        _ = 2 ^ j' * (2 * binom n (j' + 2)) := Nat.mul_assoc _ _ _
        _ ≤ 2 ^ j' * (n * binom n (j' + 1)) := Nat.mul_le_mul_left _ hstep
        _ = n * (2 ^ j' * binom n (j' + 1)) := Nat.mul_left_comm _ _ _
        _ ≤ n * n ^ (j' + 1) := Nat.mul_le_mul_left n (hsub2 ▸ ih')
        _ = n ^ (j' + 1 + 1) := by rw [Nat.mul_comm n (n ^ (j' + 1)), ← Nat.pow_succ]

private def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRange f m + f m

private theorem sumRange_add (f g : Nat → Nat) (m : Nat) :
    sumRange (fun k => f k + g k) m = sumRange f m + sumRange g m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold sumRange; rw [ih]; omega

private theorem sumRange_mul_left (c : Nat) (f : Nat → Nat) (m : Nat) :
    sumRange (fun k => c * f k) m = c * sumRange f m := by
  induction m with
  | zero => rw [sumRange, sumRange, Nat.mul_zero]
  | succ m ih => unfold sumRange; rw [ih, Nat.mul_add]

private theorem sumRange_shift (f : Nat → Nat) (m : Nat) :
    sumRange f (m + 1) = f 0 + sumRange (fun k => f (k + 1)) m := by
  induction m with
  | zero => rw [sumRange, sumRange, sumRange, Nat.zero_add, Nat.add_zero]
  | succ m ih =>
    calc sumRange f (m + 2) = sumRange f (m + 1) + f (m + 1) := rfl
      _ = f 0 + sumRange (fun k => f (k + 1)) m + f (m + 1) := by rw [ih]
      _ = f 0 + (sumRange (fun k => f (k + 1)) m + f (m + 1)) := Nat.add_assoc _ _ _
      _ = f 0 + sumRange (fun k => f (k + 1)) (m + 1) := rfl

private theorem sumRange_congr {f g : Nat → Nat} (m : Nat) (h : ∀ k, k < m → f k = g k) :
    sumRange f m = sumRange g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold sumRange
    rw [ih (fun k hk => h k (by omega)), h m (by omega)]

/-- Binomial expansion `(a + 1)^n = ∑_{k=0}^n C(n, k) * a^(n - k)`. -/
theorem binomial_add_one (a : Nat) : ∀ n : Nat,
    (a + 1) ^ n = sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) := by
  intro n
  induction n with
  | zero => simp [sumRange, binom_zero]
  | succ n ih =>
    have hsplit : sumRange (fun k => binom (n + 1) k * a ^ (n + 1 - k)) (n + 2) =
        binom (n + 1) 0 * a ^ (n + 1) +
        sumRange (fun k => binom (n + 1) (k + 1) * a ^ (n - k)) (n + 1) := by
      have hs := sumRange_shift (fun k => binom (n + 1) k * a ^ (n + 1 - k)) (n + 1)
      rw [Nat.sub_zero] at hs
      rw [hs]
      congr 1
      apply sumRange_congr
      intro k _
      have : n + 1 - (k + 1) = n - k := by omega
      rw [this]
    have hmid : sumRange (fun k => binom (n + 1) (k + 1) * a ^ (n - k)) (n + 1) =
        sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) +
        sumRange (fun k => binom n (k + 1) * a ^ (n - k)) (n + 1) := by
      rw [← sumRange_add]
      apply sumRange_congr
      intro k _
      calc binom (n + 1) (k + 1) * a ^ (n - k)
          = (binom n k + binom n (k + 1)) * a ^ (n - k) := rfl
        _ = binom n k * a ^ (n - k) + binom n (k + 1) * a ^ (n - k) := Nat.add_mul _ _ _
    have htail : sumRange (fun k => binom n (k + 1) * a ^ (n - k)) (n + 1) =
        a * sumRange (fun k => binom n (k + 1) * a ^ (n - (k + 1))) n := by
      have hlast : sumRange (fun k => binom n (k + 1) * a ^ (n - k)) (n + 1) =
          sumRange (fun k => binom n (k + 1) * a ^ (n - k)) n := by
        have h0 : binom n (n + 1) * a ^ (n - n) = 0 := by
          rw [binom_eq_zero_of_lt n (n + 1) (by omega), Nat.zero_mul]
        calc sumRange (fun k => binom n (k + 1) * a ^ (n - k)) (n + 1)
            = sumRange (fun k => binom n (k + 1) * a ^ (n - k)) n + binom n (n + 1) * a ^ (n - n) := rfl
          _ = sumRange (fun k => binom n (k + 1) * a ^ (n - k)) n + 0 := by rw [h0]
          _ = sumRange (fun k => binom n (k + 1) * a ^ (n - k)) n := Nat.add_zero _
      rw [hlast, ← sumRange_mul_left]
      apply sumRange_congr
      intro k hk
      have hpow : n - k = (n - (k + 1)) + 1 := by omega
      rw [hpow, Nat.pow_succ, Nat.mul_comm (a ^ (n - (k + 1))) a, Nat.mul_left_comm (binom n (k + 1)) a _]
    have hrecombine : binom (n + 1) 0 * a ^ (n + 1) +
        a * sumRange (fun k => binom n (k + 1) * a ^ (n - (k + 1))) n =
        a * sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) := by
      have hs := sumRange_shift (fun k => binom n k * a ^ (n - k)) n
      rw [Nat.sub_zero] at hs
      rw [hs, Nat.mul_add, binom_zero, Nat.one_mul, binom_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (a ^ n) a]
    rw [Nat.pow_succ, Nat.mul_comm ((a + 1) ^ n) (a + 1), Nat.add_mul, Nat.one_mul, ih]
    rw [hsplit, hmid, htail]
    symm
    calc binom (n + 1) 0 * a ^ (n + 1) +
          (sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) +
           a * sumRange (fun k => binom n (k + 1) * a ^ (n - (k + 1))) n)
        = (binom (n + 1) 0 * a ^ (n + 1) +
           a * sumRange (fun k => binom n (k + 1) * a ^ (n - (k + 1))) n) +
           sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) := by omega
      _ = a * sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) +
          sumRange (fun k => binom n k * a ^ (n - k)) (n + 1) := by rw [hrecombine]

private theorem lt_of_mul_lt_mul_left_nat {c a b : Nat} (h : c * a < c * b) : a < b := by
  rcases Nat.lt_or_ge a b with hlt | hge
  · exact hlt
  · have := Nat.mul_le_mul_left c hge
    omega

/-- **Pure-`Nat` Euler Upper Bound:** For every `n ≥ 1`, `(n + 1)^n < 3 * n^n` (`(1 + 1/n)^n < 3`). -/
theorem nat_one_add_inv_pow_lt_three {n : Nat} (hn : 1 ≤ n) :
    (n + 1) ^ n < 3 * n ^ n := by
  have hsum_bound : ∀ m : Nat, m ≤ n →
      2 ^ (n - 1) * sumRange (fun k => binom n (k + 1) * n ^ (n - (k + 1))) m ≤
        (2 ^ n - 2 ^ (n - m)) * n ^ n := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [sumRange, Nat.mul_zero, Nat.sub_zero, Nat.sub_self, Nat.zero_mul]
      exact Nat.le_refl 0
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      unfold sumRange
      rw [Nat.mul_add]
      have hk := pow2_mul_binom_le n (m + 1) (by omega)
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hk
      have hn1_eq : n - 1 = m + (n - (m + 1)) := by omega
      have hn_eq : n = (m + 1) + (n - (m + 1)) := by omega
      have hpow2 : 2 ^ (n - 1) = 2 ^ m * 2 ^ (n - (m + 1)) := by
        calc 2 ^ (n - 1) = 2 ^ (m + (n - (m + 1))) := congrArg (2 ^ ·) hn1_eq
          _ = 2 ^ m * 2 ^ (n - (m + 1)) := Nat.pow_add _ _ _
      have hpown : n ^ n = n ^ (m + 1) * n ^ (n - (m + 1)) := by
        calc n ^ n = n ^ ((m + 1) + (n - (m + 1))) := congrArg (n ^ ·) hn_eq
          _ = n ^ (m + 1) * n ^ (n - (m + 1)) := Nat.pow_add _ _ _
      have hterm : 2 ^ (n - 1) * (binom n (m + 1) * n ^ (n - (m + 1))) ≤
          2 ^ (n - (m + 1)) * n ^ n := by
        calc 2 ^ (n - 1) * (binom n (m + 1) * n ^ (n - (m + 1)))
            = (2 ^ (n - (m + 1)) * n ^ (n - (m + 1))) * (2 ^ m * binom n (m + 1)) := by
              rw [hpow2]
              calc 2 ^ m * 2 ^ (n - (m + 1)) * (binom n (m + 1) * n ^ (n - (m + 1)))
                  = 2 ^ (n - (m + 1)) * (2 ^ m * (binom n (m + 1) * n ^ (n - (m + 1)))) := by
                    rw [Nat.mul_comm (2 ^ m) (2 ^ (n - (m + 1))), Nat.mul_assoc]
                _ = 2 ^ (n - (m + 1)) * (n ^ (n - (m + 1)) * (2 ^ m * binom n (m + 1))) := by
                    congr 1
                    calc 2 ^ m * (binom n (m + 1) * n ^ (n - (m + 1)))
                        = (2 ^ m * binom n (m + 1)) * n ^ (n - (m + 1)) := (Nat.mul_assoc _ _ _).symm
                      _ = n ^ (n - (m + 1)) * (2 ^ m * binom n (m + 1)) := Nat.mul_comm _ _
                _ = (2 ^ (n - (m + 1)) * n ^ (n - (m + 1))) * (2 ^ m * binom n (m + 1)) :=
                    (Nat.mul_assoc _ _ _).symm
          _ ≤ (2 ^ (n - (m + 1)) * n ^ (n - (m + 1))) * n ^ (m + 1) :=
              Nat.mul_le_mul_left _ hk
          _ = 2 ^ (n - (m + 1)) * n ^ n := by
              rw [hpown, Nat.mul_assoc, Nat.mul_comm (n ^ (n - (m + 1))) (n ^ (m + 1))]
      have h2m_pow : 2 ^ (n - m) = 2 * 2 ^ (n - (m + 1)) := by
        have : n - m = (n - (m + 1)) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have h2le : 2 ^ (n - m) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have h2le2 : 2 ^ (n - (m + 1)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
      have hcomb : (2 ^ n - 2 ^ (n - m)) * n ^ n + 2 ^ (n - (m + 1)) * n ^ n =
          (2 ^ n - 2 ^ (n - (m + 1))) * n ^ n := by
        rw [← Nat.add_mul]
        congr 1; omega
      exact hcomb ▸ Nat.add_le_add ih' hterm
  have hmain := hsum_bound n (Nat.le_refl n)
  rw [Nat.sub_self, Nat.pow_zero] at hmain
  have hbin := binomial_add_one n n
  have hsh := sumRange_shift (fun k => binom n k * n ^ (n - k)) n
  rw [Nat.sub_zero, binom_zero, Nat.one_mul] at hsh
  rw [hsh] at hbin
  have h2pos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega)
  have hnpow : 0 < n ^ n := Nat.pow_pos (by omega)
  have h2n_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [← this]
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
      _ = 2 * 2 ^ (n - 1) := Nat.mul_comm _ _
  have hfull : 2 ^ (n - 1) * (n + 1) ^ n < 2 ^ (n - 1) * (3 * n ^ n) := by
    calc 2 ^ (n - 1) * (n + 1) ^ n
        = 2 ^ (n - 1) * n ^ n + 2 ^ (n - 1) * sumRange (fun k => binom n (k + 1) * n ^ (n - (k + 1))) n := by
          rw [hbin, Nat.mul_add]
      _ ≤ 2 ^ (n - 1) * n ^ n + (2 ^ n - 1) * n ^ n := Nat.add_le_add_left hmain _
      _ < 2 ^ (n - 1) * n ^ n + 2 ^ n * n ^ n := by
          have h1lt : 2 ^ n - 1 < 2 ^ n := by have : 1 ≤ 2 ^ n := Nat.pow_pos (by omega); omega
          exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right h1lt hnpow) _
      _ = 2 ^ (n - 1) * (3 * n ^ n) := by
          rw [h2n_eq, Nat.mul_assoc 2 (2 ^ (n - 1)) (n ^ n)]
          calc 2 ^ (n - 1) * n ^ n + 2 * (2 ^ (n - 1) * n ^ n)
              = 1 * (2 ^ (n - 1) * n ^ n) + 2 * (2 ^ (n - 1) * n ^ n) := by rw [Nat.one_mul]
            _ = (1 + 2) * (2 ^ (n - 1) * n ^ n) := (Nat.add_mul 1 2 _).symm
            _ = 2 ^ (n - 1) * (3 * n ^ n) := by
                have : (1 : Nat) + 2 = 3 := rfl
                rw [this, Nat.mul_left_comm]
  exact lt_of_mul_lt_mul_left_nat hfull

theorem nat_linear_le_pow_succ (n : Nat) : ∀ k : Nat, 1 ≤ k →
    n ^ (k - 1) * (n + k) ≤ (n + 1) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add, Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.pow_one]
      exact Nat.le_refl _
    | succ k' =>
      have ih' := ih (by omega)
      have hk1 : k' + 1 - 1 = k' := by omega
      have hk2 : k' + 1 + 1 - 1 = k' + 1 := by omega
      have hpow_le : n ^ (k' + 1) ≤ (n + 1) ^ (k' + 1) :=
        Nat.pow_le_pow_left (Nat.le_succ n) (k' + 1)
      calc n ^ (k' + 1 + 1 - 1) * (n + (k' + 1 + 1))
          = n ^ (k' + 1) * (n + (k' + 1)) + n ^ (k' + 1) := by
            rw [hk2, show n + (k' + 1 + 1) = (n + (k' + 1)) + 1 from by omega, Nat.mul_add, Nat.mul_one]
        _ = n * (n ^ k' * (n + (k' + 1))) + n ^ (k' + 1) := by
            rw [Nat.pow_succ, Nat.mul_comm (n ^ k') n, Nat.mul_assoc]
        _ ≤ n * (n + 1) ^ (k' + 1) + (n + 1) ^ (k' + 1) := by
            rw [hk1] at ih'
            exact Nat.add_le_add (Nat.mul_le_mul_left n ih') hpow_le
        _ = (n + 1) * (n + 1) ^ (k' + 1) := by
            calc n * (n + 1) ^ (k' + 1) + (n + 1) ^ (k' + 1)
                = n * (n + 1) ^ (k' + 1) + 1 * (n + 1) ^ (k' + 1) := by rw [Nat.one_mul]
              _ = (n + 1) * (n + 1) ^ (k' + 1) := (Nat.add_mul _ _ _).symm
        _ = (n + 1) ^ (k' + 1 + 1) := by rw [Nat.mul_comm (n + 1) _, ← Nat.pow_succ]

/-- Generalized Euler bound: `(n + k)^n < 3^k * n^n` for all `1 ≤ n, 1 ≤ k`. -/
theorem nat_pow_add_lt_pow3 {n k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n + k) ^ n < 3 ^ k * n ^ n := by
  have hlin := nat_linear_le_pow_succ n k hk
  have h1 : (n ^ (k - 1)) ^ n * (n + k) ^ n ≤ ((n + 1) ^ n) ^ k := by
    calc (n ^ (k - 1)) ^ n * (n + k) ^ n
        = (n ^ (k - 1) * (n + k)) ^ n := (Nat.mul_pow _ _ _).symm
      _ ≤ ((n + 1) ^ k) ^ n := Nat.pow_le_pow_left hlin n
      _ = (n + 1) ^ (k * n) := (Nat.pow_mul _ _ _).symm
      _ = (n + 1) ^ (n * k) := by rw [Nat.mul_comm k n]
      _ = ((n + 1) ^ n) ^ k := Nat.pow_mul _ _ _
  have heul := nat_one_add_inv_pow_lt_three hn
  have h2 : ((n + 1) ^ n) ^ k < (3 * n ^ n) ^ k :=
    Nat.pow_lt_pow_left heul (by omega)
  have hk1 : k = (k - 1) + 1 := by omega
  have h3 : (n ^ (k - 1)) ^ n * (n + k) ^ n < (n ^ (k - 1)) ^ n * (3 ^ k * n ^ n) := by
    calc (n ^ (k - 1)) ^ n * (n + k) ^ n
        ≤ ((n + 1) ^ n) ^ k := h1
      _ < (3 * n ^ n) ^ k := h2
      _ = 3 ^ k * (n ^ n) ^ k := Nat.mul_pow _ _ _
      _ = 3 ^ k * n ^ (n * k) := by rw [← Nat.pow_mul]
      _ = 3 ^ k * n ^ (n * ((k - 1) + 1)) := congrArg (fun t => 3 ^ k * n ^ (n * t)) hk1
      _ = 3 ^ k * (n ^ (n * (k - 1)) * n ^ n) := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      _ = 3 ^ k * ((n ^ (k - 1)) ^ n * n ^ n) := by rw [Nat.mul_comm n (k - 1), Nat.pow_mul]
      _ = (n ^ (k - 1)) ^ n * (3 ^ k * n ^ n) := Nat.mul_left_comm _ _ _
  exact lt_of_mul_lt_mul_left_nat h3

/-- **Firoozbakht Conjecture Multi-Tier Linear-Gap Theorem:**
    Whenever `1 ≤ n`, `1 ≤ k`, `3^k ≤ p1`, `p1 ≤ p2`, and `n * (p2 - p1) ≤ k * p1`,
    Firoozbakht's inequality `p2^n < p1^(n + 1)` holds unconditionally. -/
theorem firoozbakht_multi_tier {n k p1 p2 : Nat}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hp3k : 3 ^ k ≤ p1) (hle : p1 ≤ p2)
    (hgap : n * (p2 - p1) ≤ k * p1) : p2 ^ n < p1 ^ (n + 1) := by
  have hp1_pos : 0 < p1 := by
    have : 1 ≤ 3 ^ k := Nat.pow_pos (by omega)
    omega
  have hlin : n * p2 ≤ (n + k) * p1 := by
    calc n * p2 = n * (p1 + (p2 - p1)) := by congr 1; omega
      _ = n * p1 + n * (p2 - p1) := Nat.mul_add _ _ _
      _ ≤ n * p1 + k * p1 := Nat.add_le_add_left hgap _
      _ = (n + k) * p1 := (Nat.add_mul _ _ _).symm
  have hpow := Nat.pow_le_pow_left hlin n
  have hlt := nat_pow_add_lt_pow3 hn hk
  have hp1_pow_pos : 0 < p1 ^ n := Nat.pow_pos hp1_pos
  have hfull : n ^ n * p2 ^ n < n ^ n * p1 ^ (n + 1) := by
    calc n ^ n * p2 ^ n
        = (n * p2) ^ n := (Nat.mul_pow _ _ _).symm
      _ ≤ ((n + k) * p1) ^ n := hpow
      _ = (n + k) ^ n * p1 ^ n := Nat.mul_pow _ _ _
      _ < (3 ^ k * n ^ n) * p1 ^ n := Nat.mul_lt_mul_of_pos_right hlt hp1_pow_pos
      _ = n ^ n * (3 ^ k * p1 ^ n) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ n ^ n * (p1 * p1 ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp3k)
      _ = n ^ n * p1 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm p1 (p1 ^ n)]
  exact lt_of_mul_lt_mul_left_nat hfull

/-- **Twin-Prime Firoozbakht Corollary:**
    Every twin-prime pair `p2 = p1 + 2` with `3 ≤ p1` and `2 * n ≤ p1` (`1 ≤ n`) satisfies `p2^n < p1^(n+1)`. -/
theorem firoozbakht_twin_primes {n p1 : Nat} (hn : 1 ≤ n) (hp3 : 3 ≤ p1) (h2n : 2 * n ≤ p1) :
    (p1 + 2) ^ n < p1 ^ (n + 1) := by
  have hsub : p1 + 2 - p1 = 2 := by omega
  have hgap : n * (p1 + 2 - p1) ≤ 1 * p1 := by
    rw [Nat.one_mul, hsub, Nat.mul_comm]
    exact h2n
  exact firoozbakht_multi_tier (n := n) (k := 1) (p1 := p1) (p2 := p1 + 2)
    hn (by omega) (by rw [Nat.pow_one]; exact hp3) (by omega) hgap

end GPS.BundleC



namespace QuadraticWallMobiusKernel

theorem bezout_chamber_walls_int (S : Int) :
    4 * (S * S) - (2 * S + 1) * (2 * S - 1) = 1 := by
  have h1 : (2 * S + 1) * (2 * S - 1) = 2 * S * (2 * S) - 1 := by
    simp [Int.mul_sub, Int.add_mul]
    omega
  have h2 : 2 * S * (2 * S) = 4 * (S * S) := by
    calc 2 * S * (2 * S) = 2 * (S * (2 * S)) := Int.mul_assoc 2 S (2 * S)
      _ = 2 * (2 * S * S) := by rw [Int.mul_comm S (2 * S)]
      _ = 2 * (2 * (S * S)) := by rw [Int.mul_assoc 2 S S]
      _ = (2 * 2) * (S * S) := (Int.mul_assoc 2 2 (S * S)).symm
      _ = 4 * (S * S) := rfl
  omega

theorem no_square_in_RS (S d n : Nat) (hlo : S * S < n) (hhi : n ≤ S * S + S) :
    d * d ≠ n := by
  intro heq
  subst heq
  rcases Nat.lt_or_ge S d with h1 | hle
  · have h2 : S + 1 ≤ d := h1
    have h3 : (S + 1) * (S + 1) ≤ d * d := Nat.mul_le_mul h2 h2
    have h4 : S * S + 2 * S + 1 ≤ (S + 1) * (S + 1) := by
      simp [Nat.add_mul, Nat.mul_add]
      omega
    omega
  · have hle2 : d * d ≤ S * S := Nat.mul_le_mul hle hle
    omega

theorem divisor_involution_RS (S n d : Nat) (hlo : S * S < n) (hhi : n ≤ S * S + S)
    (hdvd : d ∣ n) (hd0 : 0 < d) :
    d ≤ S ↔ S < n / d := by
  rcases hdvd with ⟨q, hq⟩
  have hnq : n / d = q := by rw [hq, Nat.mul_div_cancel_left q hd0]
  rw [hnq]
  constructor
  · intro hdle
    rcases Nat.lt_or_ge S q with hgt | hqle
    · exact hgt
    · have : d * q ≤ S * S := Nat.mul_le_mul hdle hqle
      omega
  · intro hqgt
    rcases Nat.lt_or_ge S d with hdgt | hdle
    · have hd' : S + 1 ≤ d := hdgt
      have hq' : S + 1 ≤ q := hqgt
      have hmul : (S + 1) * (S + 1) ≤ d * q := Nat.mul_le_mul hd' hq'
      have h4 : S * S + 2 * S + 1 ≤ (S + 1) * (S + 1) := by
        simp [Nat.add_mul, Nat.mul_add]
        omega
      omega
    · exact hdle

def muSmall : Nat → Int
  | 1 => 1
  | 2 => -1
  | 3 => -1
  | 5 => -1
  | 6 => 1
  | 7 => -1
  | 10 => 1
  | _ => 0

def M10 (n : Nat) : Int :=
  [1,2,3,4,5,6,7,8,9,10].foldl (fun acc d => if n % d == 0 then acc + muSmall d else acc) 0

theorem exact_M10_chamber_sum :
    M10 101 = 1 ∧ M10 102 = 0 ∧ M10 103 = 1 ∧ M10 104 = 0 ∧ M10 105 = -2 ∧
    M10 106 = 0 ∧ M10 107 = 1 ∧ M10 108 = 0 ∧ M10 109 = 1 ∧ M10 110 = 0 := by
  decide

end QuadraticWallMobiusKernel
