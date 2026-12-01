import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5263

def bit (v : Bool) : ZMod 4 := if v then 1 else 0

def R : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p =>
    (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈
      ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat))

def Slo : Finset (Fin 6 → Bool) := R.filter (fun p => (p 1 == p 2) == false)
def Shi : Finset (Fin 6 → Bool) := R.filter (fun p => (p 1 == p 2) == true)

def lin (a : Fin 6 → ZMod 4) (x : Fin 6 → Bool) : ZMod 4 :=
  ∑ k : Fin 6, a k * bit (x k)

def a1lo : Fin 6 → ZMod 4 := ![0, 0, 0, 1, 2, 1]
def a2lo : Fin 6 → ZMod 4 := ![0, 1, 1, 0, 0, 0]
def a1hi : Fin 6 → ZMod 4 := ![0, 1, 1, 0, 1, 1]
def a2hi : Fin 6 → ZMod 4 := ![1, 0, 0, 0, 0, 1]

lemma affine_linear {S : Finset (Fin 6 → Bool)} {c : (Fin 6 → Bool) → ZMod 4}
    (hc : ∑ p ∈ S, c p = 1) (a : Fin 6 → ZMod 4) (b : ZMod 4)
    (hS : ∀ p ∈ S, lin a p = b) (x : Fin 6 → Bool)
    (hx : ∀ k : Fin 6, ∑ p ∈ S, c p * bit (p k) = bit (x k)) :
    lin a x = b := by
  unfold lin
  calc
    ∑ k : Fin 6, a k * bit (x k)
        = ∑ k : Fin 6, a k * (∑ p ∈ S, c p * bit (p k)) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [hx k]
    _ = ∑ k : Fin 6, ∑ p ∈ S, a k * (c p * bit (p k)) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.mul_sum]
    _ = ∑ p ∈ S, ∑ k : Fin 6, a k * (c p * bit (p k)) := by
            rw [Finset.sum_comm]
    _ = ∑ p ∈ S, c p * (∑ k : Fin 6, a k * bit (p k)) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
    _ = ∑ p ∈ S, c p * b := by
            apply Finset.sum_congr rfl
            intro p hp
            exact congrArg (fun t => c p * t) (hS p hp)
    _ = (∑ p ∈ S, c p) * b := by rw [Finset.sum_mul]
    _ = b := by rw [hc, one_mul]

lemma cert_lo : ∀ x : Fin 6 → Bool,
    (lin a1lo x = 2 ∧ lin a2lo x = 1) ↔ x ∈ Slo := by
  decide +kernel

lemma cert_hi : ∀ x : Fin 6 → Bool,
    (lin a1hi x = 0 ∧ lin a2hi x = 1) ↔ x ∈ Shi := by
  decide +kernel

end PEqualNP.Outside.L_lib_5263

theorem PEqualNP.Outside.L_lib_5263 : (let R : Finset (Fin 6 → Bool) := Finset.univ.filter (fun p => (∑ i : Fin 6, if p i then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 9, 18, 19, 20, 21, 42, 43, 44, 45, 54, 62} : Finset Nat)); let bit := fun (v : Bool) => if v then (1 : ZMod 4) else 0; ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool, let S := R.filter (fun p => (p i == p j) == flag); ∀ x : Fin 6 → Bool, x ∈ S ↔ ∃ c : (Fin 6 → Bool) → ZMod 4, (∑ p ∈ S, c p) = 1 ∧ ∀ k : Fin 6, (∑ p ∈ S, c p * bit (p k)) = bit (x k)) := by
  dsimp only
  change ∃ i j : Fin 6, i < j ∧ ∀ flag : Bool,
    ∀ x : Fin 6 → Bool,
      x ∈ (PEqualNP.Outside.L_lib_5263.R.filter (fun p => (p i == p j) == flag)) ↔
        ∃ c : (Fin 6 → Bool) → ZMod 4,
          (∑ p ∈ PEqualNP.Outside.L_lib_5263.R.filter (fun p => (p i == p j) == flag), c p) = 1 ∧
          ∀ k : Fin 6,
            (∑ p ∈ PEqualNP.Outside.L_lib_5263.R.filter (fun p => (p i == p j) == flag),
              c p * PEqualNP.Outside.L_lib_5263.bit (p k)) = PEqualNP.Outside.L_lib_5263.bit (x k)
  refine ⟨1, 2, by decide, ?_⟩
  intro flag
  cases flag
  · change ∀ x : Fin 6 → Bool,
      x ∈ PEqualNP.Outside.L_lib_5263.Slo ↔
        ∃ c : (Fin 6 → Bool) → ZMod 4,
          (∑ p ∈ PEqualNP.Outside.L_lib_5263.Slo, c p) = 1 ∧
          ∀ k : Fin 6,
            (∑ p ∈ PEqualNP.Outside.L_lib_5263.Slo,
              c p * PEqualNP.Outside.L_lib_5263.bit (p k)) = PEqualNP.Outside.L_lib_5263.bit (x k)
    intro x
    constructor
    · intro hx
      refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single x]
        · simp
        · intro p _ hpx
          simp [hpx]
        · intro hxnot
          exact (hxnot hx).elim
      · intro k
        rw [Finset.sum_eq_single x]
        · simp
        · intro p _ hpx
          simp [hpx]
        · intro hxnot
          exact (hxnot hx).elim
    · rintro ⟨c, hc, hx⟩
      have e1 : PEqualNP.Outside.L_lib_5263.lin PEqualNP.Outside.L_lib_5263.a1lo x = 2 :=
        PEqualNP.Outside.L_lib_5263.affine_linear hc _ 2 (by decide) x hx
      have e2 : PEqualNP.Outside.L_lib_5263.lin PEqualNP.Outside.L_lib_5263.a2lo x = 1 :=
        PEqualNP.Outside.L_lib_5263.affine_linear hc _ 1 (by decide) x hx
      exact (PEqualNP.Outside.L_lib_5263.cert_lo x).mp ⟨e1, e2⟩
  · change ∀ x : Fin 6 → Bool,
      x ∈ PEqualNP.Outside.L_lib_5263.Shi ↔
        ∃ c : (Fin 6 → Bool) → ZMod 4,
          (∑ p ∈ PEqualNP.Outside.L_lib_5263.Shi, c p) = 1 ∧
          ∀ k : Fin 6,
            (∑ p ∈ PEqualNP.Outside.L_lib_5263.Shi,
              c p * PEqualNP.Outside.L_lib_5263.bit (p k)) = PEqualNP.Outside.L_lib_5263.bit (x k)
    intro x
    constructor
    · intro hx
      refine ⟨fun p => if p = x then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_eq_single x]
        · simp
        · intro p _ hpx
          simp [hpx]
        · intro hxnot
          exact (hxnot hx).elim
      · intro k
        rw [Finset.sum_eq_single x]
        · simp
        · intro p _ hpx
          simp [hpx]
        · intro hxnot
          exact (hxnot hx).elim
    · rintro ⟨c, hc, hx⟩
      have e1 : PEqualNP.Outside.L_lib_5263.lin PEqualNP.Outside.L_lib_5263.a1hi x = 0 :=
        PEqualNP.Outside.L_lib_5263.affine_linear hc _ 0 (by decide) x hx
      have e2 : PEqualNP.Outside.L_lib_5263.lin PEqualNP.Outside.L_lib_5263.a2hi x = 1 :=
        PEqualNP.Outside.L_lib_5263.affine_linear hc _ 1 (by decide) x hx
      exact (PEqualNP.Outside.L_lib_5263.cert_hi x).mp ⟨e1, e2⟩
