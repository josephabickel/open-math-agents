import OMAReductions.R_mo_313007_R1

-- Credit: @josephabickel

namespace MO313007H3

noncomputable section

open CategoryTheory OMA.S_mo_313007

/-- 8-dimensional radical-square-zero quiver algebra over `ℚ` with vertices `{0,1,2,3}`
and arrows `0 → 1`, `0 → 3`, `1 → 2`, `2 → 3`, modulo all length-2 paths. -/
structure Alg8 where
  e0 : ℚ
  e1 : ℚ
  e2 : ℚ
  e3 : ℚ
  a01 : ℚ
  a03 : ℚ
  a12 : ℚ
  a23 : ℚ

namespace Alg8

lemma ext {x y : Alg8}
    (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2) (h3 : x.e3 = y.e3)
    (h4 : x.a01 = y.a01) (h5 : x.a03 = y.a03) (h6 : x.a12 = y.a12) (h7 : x.a23 = y.a23) :
    x = y := by
  cases x; cases y; simp_all

instance : Zero Alg8 := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One Alg8 := ⟨⟨1, 1, 1, 1, 0, 0, 0, 0⟩⟩
instance : Add Alg8 := ⟨fun x y =>
  ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.e3 + y.e3,
   x.a01 + y.a01, x.a03 + y.a03, x.a12 + y.a12, x.a23 + y.a23⟩⟩
instance : Neg Alg8 := ⟨fun x =>
  ⟨-x.e0, -x.e1, -x.e2, -x.e3, -x.a01, -x.a03, -x.a12, -x.a23⟩⟩
instance : Sub Alg8 := ⟨fun x y =>
  ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.e3 - y.e3,
   x.a01 - y.a01, x.a03 - y.a03, x.a12 - y.a12, x.a23 - y.a23⟩⟩
instance : Mul Alg8 := ⟨fun x y =>
  ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2, x.e3 * y.e3,
   x.e0 * y.a01 + x.a01 * y.e1,
   x.e0 * y.a03 + x.a03 * y.e3,
   x.e1 * y.a12 + x.a12 * y.e2,
   x.e2 * y.a23 + x.a23 * y.e3⟩⟩
instance : SMul ℚ Alg8 := ⟨fun q x =>
  ⟨q * x.e0, q * x.e1, q * x.e2, q * x.e3,
   q * x.a01, q * x.a03, q * x.a12, q * x.a23⟩⟩

@[simp] lemma zero_e0 : (0 : Alg8).e0 = 0 := rfl
@[simp] lemma zero_e1 : (0 : Alg8).e1 = 0 := rfl
@[simp] lemma zero_e2 : (0 : Alg8).e2 = 0 := rfl
@[simp] lemma zero_e3 : (0 : Alg8).e3 = 0 := rfl
@[simp] lemma zero_a01 : (0 : Alg8).a01 = 0 := rfl
@[simp] lemma zero_a03 : (0 : Alg8).a03 = 0 := rfl
@[simp] lemma zero_a12 : (0 : Alg8).a12 = 0 := rfl
@[simp] lemma zero_a23 : (0 : Alg8).a23 = 0 := rfl

@[simp] lemma one_e0 : (1 : Alg8).e0 = 1 := rfl
@[simp] lemma one_e1 : (1 : Alg8).e1 = 1 := rfl
@[simp] lemma one_e2 : (1 : Alg8).e2 = 1 := rfl
@[simp] lemma one_e3 : (1 : Alg8).e3 = 1 := rfl
@[simp] lemma one_a01 : (1 : Alg8).a01 = 0 := rfl
@[simp] lemma one_a03 : (1 : Alg8).a03 = 0 := rfl
@[simp] lemma one_a12 : (1 : Alg8).a12 = 0 := rfl
@[simp] lemma one_a23 : (1 : Alg8).a23 = 0 := rfl

@[simp] lemma add_e0 (x y : Alg8) : (x + y).e0 = x.e0 + y.e0 := rfl
@[simp] lemma add_e1 (x y : Alg8) : (x + y).e1 = x.e1 + y.e1 := rfl
@[simp] lemma add_e2 (x y : Alg8) : (x + y).e2 = x.e2 + y.e2 := rfl
@[simp] lemma add_e3 (x y : Alg8) : (x + y).e3 = x.e3 + y.e3 := rfl
@[simp] lemma add_a01 (x y : Alg8) : (x + y).a01 = x.a01 + y.a01 := rfl
@[simp] lemma add_a03 (x y : Alg8) : (x + y).a03 = x.a03 + y.a03 := rfl
@[simp] lemma add_a12 (x y : Alg8) : (x + y).a12 = x.a12 + y.a12 := rfl
@[simp] lemma add_a23 (x y : Alg8) : (x + y).a23 = x.a23 + y.a23 := rfl

@[simp] lemma neg_e0 (x : Alg8) : (-x).e0 = -x.e0 := rfl
@[simp] lemma neg_e1 (x : Alg8) : (-x).e1 = -x.e1 := rfl
@[simp] lemma neg_e2 (x : Alg8) : (-x).e2 = -x.e2 := rfl
@[simp] lemma neg_e3 (x : Alg8) : (-x).e3 = -x.e3 := rfl
@[simp] lemma neg_a01 (x : Alg8) : (-x).a01 = -x.a01 := rfl
@[simp] lemma neg_a03 (x : Alg8) : (-x).a03 = -x.a03 := rfl
@[simp] lemma neg_a12 (x : Alg8) : (-x).a12 = -x.a12 := rfl
@[simp] lemma neg_a23 (x : Alg8) : (-x).a23 = -x.a23 := rfl

@[simp] lemma sub_e0 (x y : Alg8) : (x - y).e0 = x.e0 - y.e0 := rfl
@[simp] lemma sub_e1 (x y : Alg8) : (x - y).e1 = x.e1 - y.e1 := rfl
@[simp] lemma sub_e2 (x y : Alg8) : (x - y).e2 = x.e2 - y.e2 := rfl
@[simp] lemma sub_e3 (x y : Alg8) : (x - y).e3 = x.e3 - y.e3 := rfl
@[simp] lemma sub_a01 (x y : Alg8) : (x - y).a01 = x.a01 - y.a01 := rfl
@[simp] lemma sub_a03 (x y : Alg8) : (x - y).a03 = x.a03 - y.a03 := rfl
@[simp] lemma sub_a12 (x y : Alg8) : (x - y).a12 = x.a12 - y.a12 := rfl
@[simp] lemma sub_a23 (x y : Alg8) : (x - y).a23 = x.a23 - y.a23 := rfl

@[simp] lemma mul_e0 (x y : Alg8) : (x * y).e0 = x.e0 * y.e0 := rfl
@[simp] lemma mul_e1 (x y : Alg8) : (x * y).e1 = x.e1 * y.e1 := rfl
@[simp] lemma mul_e2 (x y : Alg8) : (x * y).e2 = x.e2 * y.e2 := rfl
@[simp] lemma mul_e3 (x y : Alg8) : (x * y).e3 = x.e3 * y.e3 := rfl
@[simp] lemma mul_a01 (x y : Alg8) : (x * y).a01 = x.e0 * y.a01 + x.a01 * y.e1 := rfl
@[simp] lemma mul_a03 (x y : Alg8) : (x * y).a03 = x.e0 * y.a03 + x.a03 * y.e3 := rfl
@[simp] lemma mul_a12 (x y : Alg8) : (x * y).a12 = x.e1 * y.a12 + x.a12 * y.e2 := rfl
@[simp] lemma mul_a23 (x y : Alg8) : (x * y).a23 = x.e2 * y.a23 + x.a23 * y.e3 := rfl

@[simp] lemma smul_e0 (q : ℚ) (x : Alg8) : (q • x).e0 = q * x.e0 := rfl
@[simp] lemma smul_e1 (q : ℚ) (x : Alg8) : (q • x).e1 = q * x.e1 := rfl
@[simp] lemma smul_e2 (q : ℚ) (x : Alg8) : (q • x).e2 = q * x.e2 := rfl
@[simp] lemma smul_e3 (q : ℚ) (x : Alg8) : (q • x).e3 = q * x.e3 := rfl
@[simp] lemma smul_a01 (q : ℚ) (x : Alg8) : (q • x).a01 = q * x.a01 := rfl
@[simp] lemma smul_a03 (q : ℚ) (x : Alg8) : (q • x).a03 = q * x.a03 := rfl
@[simp] lemma smul_a12 (q : ℚ) (x : Alg8) : (q • x).a12 = q * x.a12 := rfl
@[simp] lemma smul_a23 (q : ℚ) (x : Alg8) : (q • x).a23 = q * x.a23 := rfl

instance : Ring Alg8 where
  add_assoc a b c := by apply Alg8.ext <;> simp <;> ring
  zero_add a := by apply Alg8.ext <;> simp
  add_zero a := by apply Alg8.ext <;> simp
  add_comm a b := by apply Alg8.ext <;> simp <;> ring
  neg_add_cancel a := by apply Alg8.ext <;> simp
  sub_eq_add_neg a b := by apply Alg8.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply Alg8.ext <;> simp <;> ring
  one_mul a := by apply Alg8.ext <;> simp
  mul_one a := by apply Alg8.ext <;> simp
  zero_mul a := by apply Alg8.ext <;> simp
  mul_zero a := by apply Alg8.ext <;> simp
  left_distrib a b c := by apply Alg8.ext <;> simp <;> ring
  right_distrib a b c := by apply Alg8.ext <;> simp <;> ring

instance : Algebra ℚ Alg8 where
  algebraMap :=
    { toFun := fun q => ⟨q, q, q, q, 0, 0, 0, 0⟩
      map_one' := by apply Alg8.ext <;> simp
      map_mul' := fun a b => by apply Alg8.ext <;> simp
      map_zero' := by apply Alg8.ext <;> simp
      map_add' := fun a b => by apply Alg8.ext <;> simp }
  smul := (· • ·)
  smul_def' q x := by apply Alg8.ext <;> simp
  commutes' q x := by apply Alg8.ext <;> simp <;> ring

@[simp] lemma algebraMap_e0 (q : ℚ) : (algebraMap ℚ Alg8 q).e0 = q := rfl
@[simp] lemma algebraMap_e1 (q : ℚ) : (algebraMap ℚ Alg8 q).e1 = q := rfl
@[simp] lemma algebraMap_e2 (q : ℚ) : (algebraMap ℚ Alg8 q).e2 = q := rfl
@[simp] lemma algebraMap_e3 (q : ℚ) : (algebraMap ℚ Alg8 q).e3 = q := rfl
@[simp] lemma algebraMap_a01 (q : ℚ) : (algebraMap ℚ Alg8 q).a01 = 0 := rfl
@[simp] lemma algebraMap_a03 (q : ℚ) : (algebraMap ℚ Alg8 q).a03 = 0 := rfl
@[simp] lemma algebraMap_a12 (q : ℚ) : (algebraMap ℚ Alg8 q).a12 = 0 := rfl
@[simp] lemma algebraMap_a23 (q : ℚ) : (algebraMap ℚ Alg8 q).a23 = 0 := rfl

def equivFin8 : Alg8 ≃ₗ[ℚ] (Fin 8 → ℚ) where
  toFun x := ![x.e0, x.e1, x.e2, x.e3, x.a01, x.a03, x.a12, x.a23]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩
  left_inv x := by apply Alg8.ext <;> rfl
  right_inv v := by
    funext i
    fin_cases i <;> rfl
  map_add' x y := by
    funext i
    fin_cases i <;> rfl
  map_smul' q x := by
    funext i
    fin_cases i <;> rfl

lemma finiteDimensional : FiniteDimensional ℚ Alg8 :=
  Module.Finite.equiv equivFin8.symm

def E0 : Alg8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩
def E1 : Alg8 := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩
def E2 : Alg8 := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
def E3 : Alg8 := ⟨0, 0, 0, 1, 0, 0, 0, 0⟩
def A01 : Alg8 := ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
def A03 : Alg8 := ⟨0, 0, 0, 0, 0, 1, 0, 0⟩
def A12 : Alg8 := ⟨0, 0, 0, 0, 0, 0, 1, 0⟩
def A23 : Alg8 := ⟨0, 0, 0, 0, 0, 0, 0, 1⟩

def vertexCoord (r : Alg8) : Fin 4 → ℚ
  | 0 => r.e0
  | 1 => r.e1
  | 2 => r.e2
  | 3 => r.e3

@[simp] lemma vertexCoord_0 (r : Alg8) : r.vertexCoord 0 = r.e0 := rfl
@[simp] lemma vertexCoord_1 (r : Alg8) : r.vertexCoord 1 = r.e1 := rfl
@[simp] lemma vertexCoord_2 (r : Alg8) : r.vertexCoord 2 = r.e2 := rfl
@[simp] lemma vertexCoord_3 (r : Alg8) : r.vertexCoord 3 = r.e3 := rfl

end Alg8

open Alg8

/-! ### Part 2: Finite global dimension (`d = 3`) via the 4-step vertex filtration -/

/-- Simple-isotypic module concentrated at vertex `k : Fin 4` indexed by `ι`. -/
structure SimpleIso (k : Fin 4) (ι : Type) where
  val : ι →₀ ℚ

namespace SimpleIso

lemma ext {k : Fin 4} {ι : Type} {x y : SimpleIso k ι} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp_all

instance (k : Fin 4) (ι : Type) : Zero (SimpleIso k ι) := ⟨⟨0⟩⟩
instance (k : Fin 4) (ι : Type) : Add (SimpleIso k ι) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance (k : Fin 4) (ι : Type) : Neg (SimpleIso k ι) := ⟨fun x => ⟨-x.val⟩⟩
instance (k : Fin 4) (ι : Type) : Sub (SimpleIso k ι) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance (k : Fin 4) (ι : Type) : SMul Alg8 (SimpleIso k ι) := ⟨fun r x => ⟨r.vertexCoord k • x.val⟩⟩

@[simp] lemma zero_val {k : Fin 4} {ι : Type} : (0 : SimpleIso k ι).val = 0 := rfl
@[simp] lemma add_val {k : Fin 4} {ι : Type} (x y : SimpleIso k ι) : (x + y).val = x.val + y.val := rfl
@[simp] lemma neg_val {k : Fin 4} {ι : Type} (x : SimpleIso k ι) : (-x).val = -x.val := rfl
@[simp] lemma sub_val {k : Fin 4} {ι : Type} (x y : SimpleIso k ι) : (x - y).val = x.val - y.val := rfl
@[simp] lemma smul_val {k : Fin 4} {ι : Type} (r : Alg8) (x : SimpleIso k ι) :
    (r • x).val = r.vertexCoord k • x.val := rfl

instance (k : Fin 4) (ι : Type) : AddCommGroup (SimpleIso k ι) where
  add_assoc a b c := SimpleIso.ext (add_assoc _ _ _)
  zero_add a := SimpleIso.ext (zero_add _)
  add_zero a := SimpleIso.ext (add_zero _)
  add_comm a b := SimpleIso.ext (add_comm _ _)
  neg_add_cancel a := SimpleIso.ext (neg_add_cancel _)
  sub_eq_add_neg a b := SimpleIso.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (k : Fin 4) (ι : Type) : Module Alg8 (SimpleIso k ι) where
  one_smul x := SimpleIso.ext (by fin_cases k <;> simp)
  mul_smul r s x := SimpleIso.ext (by fin_cases k <;> simp [mul_smul])
  smul_zero r := SimpleIso.ext (by simp)
  smul_add r x y := SimpleIso.ext (by simp [smul_add])
  add_smul r s x := SimpleIso.ext (by fin_cases k <;> simp [add_smul])
  zero_smul x := SimpleIso.ext (by fin_cases k <;> simp)

end SimpleIso

/-- Direct sum of copies of `P(1) = Alg8 * E1`. -/
structure Proj1 (ι : Type) where
  c0 : ι →₀ ℚ
  c1 : ι →₀ ℚ

namespace Proj1

lemma ext {ι : Type} {x y : Proj1 ι} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by
  cases x; cases y; simp_all

instance (ι : Type) : Zero (Proj1 ι) := ⟨⟨0, 0⟩⟩
instance (ι : Type) : Add (Proj1 ι) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩
instance (ι : Type) : Neg (Proj1 ι) := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩
instance (ι : Type) : Sub (Proj1 ι) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩
instance (ι : Type) : SMul Alg8 (Proj1 ι) := ⟨fun r x => ⟨r.e0 • x.c0 + r.a01 • x.c1, r.e1 • x.c1⟩⟩

@[simp] lemma zero_c0 {ι : Type} : (0 : Proj1 ι).c0 = 0 := rfl
@[simp] lemma zero_c1 {ι : Type} : (0 : Proj1 ι).c1 = 0 := rfl
@[simp] lemma add_c0 {ι : Type} (x y : Proj1 ι) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 {ι : Type} (x y : Proj1 ι) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma neg_c0 {ι : Type} (x : Proj1 ι) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 {ι : Type} (x : Proj1 ι) : (-x).c1 = -x.c1 := rfl
@[simp] lemma sub_c0 {ι : Type} (x y : Proj1 ι) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c1 {ι : Type} (x y : Proj1 ι) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma smul_c0 {ι : Type} (r : Alg8) (x : Proj1 ι) : (r • x).c0 = r.e0 • x.c0 + r.a01 • x.c1 := rfl
@[simp] lemma smul_c1 {ι : Type} (r : Alg8) (x : Proj1 ι) : (r • x).c1 = r.e1 • x.c1 := rfl

instance (ι : Type) : AddCommGroup (Proj1 ι) where
  add_assoc a b c := Proj1.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Proj1.ext (zero_add _) (zero_add _)
  add_zero a := Proj1.ext (add_zero _) (add_zero _)
  add_comm a b := Proj1.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Proj1.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Proj1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (ι : Type) : Module Alg8 (Proj1 ι) where
  one_smul x := Proj1.ext (by simp) (by simp)
  mul_smul r s x := by
    apply Proj1.ext
    · ext i; simp only [smul_c0, smul_c1, Alg8.mul_e0, Alg8.mul_a01, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c1, Alg8.mul_e1, Finsupp.smul_apply, smul_eq_mul]; ring
  smul_zero r := Proj1.ext (by simp) (by simp)
  smul_add r x y := by
    apply Proj1.ext
    · ext i; simp only [smul_c0, add_c0, add_c1, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c1, add_c1, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  add_smul r s x := by
    apply Proj1.ext
    · ext i; simp only [smul_c0, add_c0, Alg8.add_e0, Alg8.add_a01, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c1, add_c1, Alg8.add_e1, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  zero_smul x := Proj1.ext (by simp) (by simp)

end Proj1

/-- Direct sum of copies of `P(2) = Alg8 * E2`. -/
structure Proj2 (ι : Type) where
  c1 : ι →₀ ℚ
  c2 : ι →₀ ℚ

namespace Proj2

lemma ext {ι : Type} {x y : Proj2 ι} (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by
  cases x; cases y; simp_all

instance (ι : Type) : Zero (Proj2 ι) := ⟨⟨0, 0⟩⟩
instance (ι : Type) : Add (Proj2 ι) := ⟨fun x y => ⟨x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance (ι : Type) : Neg (Proj2 ι) := ⟨fun x => ⟨-x.c1, -x.c2⟩⟩
instance (ι : Type) : Sub (Proj2 ι) := ⟨fun x y => ⟨x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance (ι : Type) : SMul Alg8 (Proj2 ι) := ⟨fun r x => ⟨r.e1 • x.c1 + r.a12 • x.c2, r.e2 • x.c2⟩⟩

@[simp] lemma zero_c1 {ι : Type} : (0 : Proj2 ι).c1 = 0 := rfl
@[simp] lemma zero_c2 {ι : Type} : (0 : Proj2 ι).c2 = 0 := rfl
@[simp] lemma add_c1 {ι : Type} (x y : Proj2 ι) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 {ι : Type} (x y : Proj2 ι) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c1 {ι : Type} (x : Proj2 ι) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 {ι : Type} (x : Proj2 ι) : (-x).c2 = -x.c2 := rfl
@[simp] lemma sub_c1 {ι : Type} (x y : Proj2 ι) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma sub_c2 {ι : Type} (x y : Proj2 ι) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma smul_c1 {ι : Type} (r : Alg8) (x : Proj2 ι) : (r • x).c1 = r.e1 • x.c1 + r.a12 • x.c2 := rfl
@[simp] lemma smul_c2 {ι : Type} (r : Alg8) (x : Proj2 ι) : (r • x).c2 = r.e2 • x.c2 := rfl

instance (ι : Type) : AddCommGroup (Proj2 ι) where
  add_assoc a b c := Proj2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Proj2.ext (zero_add _) (zero_add _)
  add_zero a := Proj2.ext (add_zero _) (add_zero _)
  add_comm a b := Proj2.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Proj2.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Proj2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (ι : Type) : Module Alg8 (Proj2 ι) where
  one_smul x := Proj2.ext (by simp) (by simp)
  mul_smul r s x := by
    apply Proj2.ext
    · ext i; simp only [smul_c1, smul_c2, Alg8.mul_e1, Alg8.mul_a12, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c2, Alg8.mul_e2, Finsupp.smul_apply, smul_eq_mul]; ring
  smul_zero r := Proj2.ext (by simp) (by simp)
  smul_add r x y := by
    apply Proj2.ext
    · ext i; simp only [smul_c1, add_c1, add_c2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c2, add_c2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  add_smul r s x := by
    apply Proj2.ext
    · ext i; simp only [smul_c1, add_c1, Alg8.add_e1, Alg8.add_a12, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c2, add_c2, Alg8.add_e2, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  zero_smul x := Proj2.ext (by simp) (by simp)

end Proj2

/-- Direct sum of copies of `P(3) = Alg8 * E3`. -/
structure Proj3 (ι : Type) where
  c0 : ι →₀ ℚ
  c2 : ι →₀ ℚ
  c3 : ι →₀ ℚ

namespace Proj3

lemma ext {ι : Type} {x y : Proj3 ι}
    (h0 : x.c0 = y.c0) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; simp_all

instance (ι : Type) : Zero (Proj3 ι) := ⟨⟨0, 0, 0⟩⟩
instance (ι : Type) : Add (Proj3 ι) := ⟨fun x y => ⟨x.c0 + y.c0, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance (ι : Type) : Neg (Proj3 ι) := ⟨fun x => ⟨-x.c0, -x.c2, -x.c3⟩⟩
instance (ι : Type) : Sub (Proj3 ι) := ⟨fun x y => ⟨x.c0 - y.c0, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance (ι : Type) : SMul Alg8 (Proj3 ι) :=
  ⟨fun r x => ⟨r.e0 • x.c0 + r.a03 • x.c3, r.e2 • x.c2 + r.a23 • x.c3, r.e3 • x.c3⟩⟩

@[simp] lemma zero_c0 {ι : Type} : (0 : Proj3 ι).c0 = 0 := rfl
@[simp] lemma zero_c2 {ι : Type} : (0 : Proj3 ι).c2 = 0 := rfl
@[simp] lemma zero_c3 {ι : Type} : (0 : Proj3 ι).c3 = 0 := rfl
@[simp] lemma add_c0 {ι : Type} (x y : Proj3 ι) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c2 {ι : Type} (x y : Proj3 ι) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma add_c3 {ι : Type} (x y : Proj3 ι) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] lemma neg_c0 {ι : Type} (x : Proj3 ι) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c2 {ι : Type} (x : Proj3 ι) : (-x).c2 = -x.c2 := rfl
@[simp] lemma neg_c3 {ι : Type} (x : Proj3 ι) : (-x).c3 = -x.c3 := rfl
@[simp] lemma sub_c0 {ι : Type} (x y : Proj3 ι) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma sub_c2 {ι : Type} (x y : Proj3 ι) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma sub_c3 {ι : Type} (x y : Proj3 ι) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] lemma smul_c0 {ι : Type} (r : Alg8) (x : Proj3 ι) : (r • x).c0 = r.e0 • x.c0 + r.a03 • x.c3 := rfl
@[simp] lemma smul_c2 {ι : Type} (r : Alg8) (x : Proj3 ι) : (r • x).c2 = r.e2 • x.c2 + r.a23 • x.c3 := rfl
@[simp] lemma smul_c3 {ι : Type} (r : Alg8) (x : Proj3 ι) : (r • x).c3 = r.e3 • x.c3 := rfl

instance (ι : Type) : AddCommGroup (Proj3 ι) where
  add_assoc a b c := Proj3.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Proj3.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero a := Proj3.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm a b := Proj3.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Proj3.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Proj3.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance (ι : Type) : Module Alg8 (Proj3 ι) where
  one_smul x := Proj3.ext (by simp) (by simp) (by simp)
  mul_smul r s x := by
    apply Proj3.ext
    · ext i; simp only [smul_c0, smul_c3, Alg8.mul_e0, Alg8.mul_a03, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c2, smul_c3, Alg8.mul_e2, Alg8.mul_a23, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c3, Alg8.mul_e3, Finsupp.smul_apply, smul_eq_mul]; ring
  smul_zero r := Proj3.ext (by simp) (by simp) (by simp)
  smul_add r x y := by
    apply Proj3.ext
    · ext i; simp only [smul_c0, add_c0, add_c3, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c2, add_c2, add_c3, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c3, add_c3, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  add_smul r s x := by
    apply Proj3.ext
    · ext i; simp only [smul_c0, add_c0, Alg8.add_e0, Alg8.add_a03, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c2, add_c2, Alg8.add_e2, Alg8.add_a23, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
    · ext i; simp only [smul_c3, add_c3, Alg8.add_e3, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]; ring
  zero_smul x := Proj3.ext (by simp) (by simp) (by simp)

end Proj3

lemma free_hasPD1 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (ι →₀ Alg8)) 1 := by
  haveI : Projective (ModuleCat.of Alg8 (ι →₀ Alg8)) :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne : Module.Basis ι Alg8 (ι →₀ Alg8))
  infer_instance

lemma hasPD_of_retract {M N : Type} [AddCommGroup M] [Module Alg8 M]
    [AddCommGroup N] [Module Alg8 N] (n : ℕ)
    (i : M →ₗ[Alg8] N) (p : N →ₗ[Alg8] M) (hpi : ∀ x, p (i x) = x)
    [HasProjectiveDimensionLT (ModuleCat.of Alg8 N) n] :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 M) n :=
  Retract.hasProjectiveDimensionLT
    { i := ModuleCat.ofHom i, r := ModuleCat.ofHom p, retract := ModuleCat.hom_ext (LinearMap.ext hpi) } n

lemma simpleIso0_hasPD1 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (SimpleIso 0 ι)) 1 := by
  haveI := free_hasPD1 ι
  let i : SimpleIso 0 ι →ₗ[Alg8] (ι →₀ Alg8) :=
    { toFun := fun f => f.val.mapRange (fun q => q • E0) (by apply Alg8.ext <;> simp [E0])
      map_add' := fun f g => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, E0] <;> ring
      map_smul' := fun r f => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, E0] <;> ring }
  let p : (ι →₀ Alg8) →ₗ[Alg8] SimpleIso 0 ι :=
    { toFun := fun g => ⟨g.mapRange (fun r => r.e0) rfl⟩
      map_add' := fun f g => SimpleIso.ext (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
      map_smul' := fun r f => SimpleIso.ext (by ext j; simp [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]) }
  exact hasPD_of_retract 1 i p (fun f => SimpleIso.ext
    (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, E0]))

lemma proj1_hasPD1 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj1 ι)) 1 := by
  haveI := free_hasPD1 ι
  let i : Proj1 ι →ₗ[Alg8] (ι →₀ Alg8) :=
    { toFun := fun x =>
        x.c0.mapRange (fun q => q • A01) (by apply Alg8.ext <;> simp [A01]) +
        x.c1.mapRange (fun q => q • E1) (by apply Alg8.ext <;> simp [E1])
      map_add' := fun x y => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, A01, E1] <;> ring
      map_smul' := fun r x => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, A01, E1] <;> ring }
  let p : (ι →₀ Alg8) →ₗ[Alg8] Proj1 ι :=
    { toFun := fun g => ⟨g.mapRange (fun r => r.a01) rfl, g.mapRange (fun r => r.e1) rfl⟩
      map_add' := fun f g => Proj1.ext
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
      map_smul' := fun r f => Proj1.ext
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]) }
  exact hasPD_of_retract 1 i p (fun x => Proj1.ext
    (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A01, E1])
    (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A01, E1]))

lemma proj2_hasPD1 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj2 ι)) 1 := by
  haveI := free_hasPD1 ι
  let i : Proj2 ι →ₗ[Alg8] (ι →₀ Alg8) :=
    { toFun := fun x =>
        x.c1.mapRange (fun q => q • A12) (by apply Alg8.ext <;> simp [A12]) +
        x.c2.mapRange (fun q => q • E2) (by apply Alg8.ext <;> simp [E2])
      map_add' := fun x y => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, A12, E2] <;> ring
      map_smul' := fun r x => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, A12, E2] <;> ring }
  let p : (ι →₀ Alg8) →ₗ[Alg8] Proj2 ι :=
    { toFun := fun g => ⟨g.mapRange (fun r => r.a12) rfl, g.mapRange (fun r => r.e2) rfl⟩
      map_add' := fun f g => Proj2.ext
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
      map_smul' := fun r f => Proj2.ext
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]) }
  exact hasPD_of_retract 1 i p (fun x => Proj2.ext
    (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A12, E2])
    (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A12, E2]))

lemma proj3_hasPD1 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj3 ι)) 1 := by
  haveI := free_hasPD1 ι
  let i : Proj3 ι →ₗ[Alg8] (ι →₀ Alg8) :=
    { toFun := fun x =>
        x.c0.mapRange (fun q => q • A03) (by apply Alg8.ext <;> simp [A03]) +
        x.c2.mapRange (fun q => q • A23) (by apply Alg8.ext <;> simp [A23]) +
        x.c3.mapRange (fun q => q • E3) (by apply Alg8.ext <;> simp [E3])
      map_add' := fun x y => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, A03, A23, E3] <;> ring
      map_smul' := fun r x => by
        ext j; apply Alg8.ext <;> simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, A03, A23, E3] <;> ring }
  let p : (ι →₀ Alg8) →ₗ[Alg8] Proj3 ι :=
    { toFun := fun g =>
        ⟨g.mapRange (fun r => r.a03) rfl,
         g.mapRange (fun r => r.a23) rfl,
         g.mapRange (fun r => r.e3) rfl⟩
      map_add' := fun f g => Proj3.ext
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply])
      map_smul' := fun r f => Proj3.ext
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul])
        (by ext j; simp [Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul]) }
  exact hasPD_of_retract 1 i p (fun x =>
    Proj3.ext
      (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A03, A23, E3])
      (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A03, A23, E3])
      (by ext j; simp [i, p, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Finsupp.add_apply, A03, A23, E3]))

lemma hasPD_X₃_of_exact {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module Alg8 M₁]
    [AddCommGroup M₂] [Module Alg8 M₂] [AddCommGroup M₃] [Module Alg8 M₃]
    (f : M₁ →ₗ[Alg8] M₂) (g : M₂ →ₗ[Alg8] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (n : ℕ) (h₁ : HasProjectiveDimensionLT (ModuleCat.of Alg8 M₁) n)
    (h₂ : HasProjectiveDimensionLT (ModuleCat.of Alg8 M₂) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 M₃) (n + 1) := by
  let S : ShortComplex (ModuleCat.{0} Alg8) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext fun x => (hex (f x)).mpr ⟨x, rfl⟩))
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
  exact hS.hasProjectiveDimensionLT_X₃ n h₁ h₂

lemma hasPD_X₂_of_exact {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module Alg8 M₁]
    [AddCommGroup M₂] [Module Alg8 M₂] [AddCommGroup M₃] [Module Alg8 M₃]
    (f : M₁ →ₗ[Alg8] M₂) (g : M₂ →ₗ[Alg8] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (n : ℕ) (h₁ : HasProjectiveDimensionLT (ModuleCat.of Alg8 M₁) n)
    (h₃ : HasProjectiveDimensionLT (ModuleCat.of Alg8 M₃) n) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 M₂) n := by
  let S : ShortComplex (ModuleCat.{0} Alg8) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext fun x => (hex (f x)).mpr ⟨x, rfl⟩))
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S hex hf hg
  exact hS.hasProjectiveDimensionLT_X₂ n h₁ h₃

lemma hasPD_prod {M N : Type} [AddCommGroup M] [Module Alg8 M]
    [AddCommGroup N] [Module Alg8 N] (n : ℕ)
    (hM : HasProjectiveDimensionLT (ModuleCat.of Alg8 M) n)
    (hN : HasProjectiveDimensionLT (ModuleCat.of Alg8 N) n) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (M × N)) n := by
  refine hasPD_X₂_of_exact (LinearMap.inl Alg8 M N) (LinearMap.snd Alg8 M N)
    (fun x y h => congrArg Prod.fst h) (fun y => ⟨(0, y), rfl⟩) ?_ n hM hN
  intro ⟨a, b⟩
  simp only [LinearMap.snd_apply, Set.mem_range, LinearMap.inl_apply]
  exact ⟨fun hb => ⟨a, by simp [hb]⟩, fun ⟨x, hx⟩ => by simpa using congrArg Prod.snd hx.symm⟩

lemma simpleIso1_hasPD2 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (SimpleIso 1 ι)) 2 := by
  let f : SimpleIso 0 ι →ₗ[Alg8] Proj1 ι :=
    { toFun := fun c => ⟨c.val, 0⟩
      map_add' := fun x y => Proj1.ext rfl (by simp)
      map_smul' := fun r x => Proj1.ext (by simp) (by simp) }
  let g : Proj1 ι →ₗ[Alg8] SimpleIso 1 ι :=
    { toFun := fun x => ⟨x.c1⟩
      map_add' := fun x y => SimpleIso.ext rfl
      map_smul' := fun r x => SimpleIso.ext rfl }
  have h1 := simpleIso0_hasPD1 ι
  have h2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj1 ι)) 2 := by
    haveI := proj1_hasPD1 ι
    exact hasProjectiveDimensionLT_of_ge _ 1 2 (by omega)
  refine hasPD_X₃_of_exact f g (fun x y h => SimpleIso.ext (congrArg Proj1.c0 h))
    (fun c => ⟨⟨0, c.val⟩, rfl⟩) ?_ 1 h1 h2
  intro x
  simp only [Set.mem_range, g, f, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun hx => ⟨⟨x.c0⟩, Proj1.ext rfl (congrArg SimpleIso.val hx).symm⟩,
    fun ⟨c, hc⟩ => SimpleIso.ext (by simpa using congrArg Proj1.c1 hc.symm)⟩

lemma simpleIso2_hasPD3 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (SimpleIso 2 ι)) 3 := by
  let f : SimpleIso 1 ι →ₗ[Alg8] Proj2 ι :=
    { toFun := fun c => ⟨c.val, 0⟩
      map_add' := fun x y => Proj2.ext rfl (by simp)
      map_smul' := fun r x => Proj2.ext (by simp) (by simp) }
  let g : Proj2 ι →ₗ[Alg8] SimpleIso 2 ι :=
    { toFun := fun x => ⟨x.c2⟩
      map_add' := fun x y => SimpleIso.ext rfl
      map_smul' := fun r x => SimpleIso.ext rfl }
  have h1 := simpleIso1_hasPD2 ι
  have h2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj2 ι)) 3 := by
    haveI := proj2_hasPD1 ι
    exact hasProjectiveDimensionLT_of_ge _ 1 3 (by omega)
  refine hasPD_X₃_of_exact f g (fun x y h => SimpleIso.ext (congrArg Proj2.c1 h))
    (fun c => ⟨⟨0, c.val⟩, rfl⟩) ?_ 2 h1 h2
  intro x
  simp only [Set.mem_range, g, f, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun hx => ⟨⟨x.c1⟩, Proj2.ext rfl (congrArg SimpleIso.val hx).symm⟩,
    fun ⟨c, hc⟩ => SimpleIso.ext (by simpa using congrArg Proj2.c2 hc.symm)⟩

lemma simpleIso3_hasPD4 (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (SimpleIso 3 ι)) 4 := by
  let f : (SimpleIso 0 ι × SimpleIso 2 ι) →ₗ[Alg8] Proj3 ι :=
    { toFun := fun p => ⟨p.1.val, p.2.val, 0⟩
      map_add' := fun x y => Proj3.ext rfl rfl (by simp)
      map_smul' := fun r x => Proj3.ext (by simp) (by simp) (by simp) }
  let g : Proj3 ι →ₗ[Alg8] SimpleIso 3 ι :=
    { toFun := fun x => ⟨x.c3⟩
      map_add' := fun x y => SimpleIso.ext rfl
      map_smul' := fun r x => SimpleIso.ext rfl }
  have h0 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (SimpleIso 0 ι)) 3 := by
    haveI := simpleIso0_hasPD1 ι
    exact hasProjectiveDimensionLT_of_ge _ 1 3 (by omega)
  have h1 := hasPD_prod 3 h0 (simpleIso2_hasPD3 ι)
  have h2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj3 ι)) 4 := by
    haveI := proj3_hasPD1 ι
    exact hasProjectiveDimensionLT_of_ge _ 1 4 (by omega)
  refine hasPD_X₃_of_exact f g
    (fun x y h => Prod.ext (SimpleIso.ext (congrArg Proj3.c0 h)) (SimpleIso.ext (congrArg Proj3.c2 h)))
    (fun c => ⟨⟨0, 0, c.val⟩, rfl⟩) ?_ 3 h1 h2
  intro x
  simp only [Set.mem_range, g, f, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨fun hx => ⟨(⟨x.c0⟩, ⟨x.c2⟩), Proj3.ext rfl rfl (congrArg SimpleIso.val hx).symm⟩,
    fun ⟨p, hp⟩ => SimpleIso.ext (by simpa using congrArg Proj3.c3 hp.symm)⟩

lemma simpleIso_hasPD4 (k : Fin 4) (ι : Type) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 (SimpleIso k ι)) 4 := by
  match k with
  | 0 => have := simpleIso0_hasPD1 ι; exact hasProjectiveDimensionLT_of_ge _ 1 4 (by omega)
  | 1 => have := simpleIso1_hasPD2 ι; exact hasProjectiveDimensionLT_of_ge _ 2 4 (by omega)
  | 2 => have := simpleIso2_hasPD3 ι; exact hasProjectiveDimensionLT_of_ge _ 3 4 (by omega)
  | 3 => exact simpleIso3_hasPD4 ι

lemma hasPD4_of_concentrated {M : Type} [AddCommGroup M] [Module Alg8 M] (k : Fin 4)
    (hk : ∀ (r : Alg8) (m : M), r • m = algebraMap ℚ Alg8 (r.vertexCoord k) • m) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 M) 4 := by
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ Alg8)
  let b := Module.Basis.ofVectorSpace ℚ M
  let ι : Type := Module.Basis.ofVectorSpaceIndex ℚ M
  let e : M ≃ₗ[Alg8] SimpleIso k ι :=
    { toFun := fun m => ⟨b.repr m⟩
      invFun := fun f => b.repr.symm f.val
      left_inv := fun m => b.repr.left_inv m
      right_inv := fun f => SimpleIso.ext (b.repr.right_inv f.val)
      map_add' := fun m₁ m₂ => SimpleIso.ext (b.repr.map_add m₁ m₂)
      map_smul' := fun r m => by
        apply SimpleIso.ext
        change b.repr (r • m) = r.vertexCoord k • b.repr m
        rw [hk r m]
        exact b.repr.map_smul (r.vertexCoord k) m }
  haveI := simpleIso_hasPD4 k ι
  exact hasProjectiveDimensionLT_of_iso e.symm.toModuleIso 4

lemma hasPD4_of_submodule {M : Type} [AddCommGroup M] [Module Alg8 M]
    (N : Submodule Alg8 M)
    (hN : HasProjectiveDimensionLT (ModuleCat.of Alg8 N) 4)
    (hQ : HasProjectiveDimensionLT (ModuleCat.of Alg8 (M ⧸ N)) 4) :
    HasProjectiveDimensionLT (ModuleCat.of Alg8 M) 4 := by
  refine hasPD_X₂_of_exact N.subtype N.mkQ N.subtype_injective N.mkQ_surjective ?_ 4 hN hQ
  intro x
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Set.mem_range,
    Submodule.coe_subtype]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨y, hy⟩, h⟩ => h ▸ hy⟩

lemma finiteGlobalDim : FiniteGlobalDim Alg8 := by
  refine ⟨3, fun X Y => ?_⟩
  let F1 : Submodule Alg8 X :=
    { carrier := {x | E1 • x = 0 ∧ E2 • x = 0 ∧ E3 • x = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simp [smul_add, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
      smul_mem' := fun r x hx => by
        refine ⟨?_, ?_, ?_⟩
        · have h1 : E1 * r = algebraMap ℚ Alg8 r.e1 * E1 + algebraMap ℚ Alg8 r.a12 * A12 := by
            apply Alg8.ext <;> simp [E1, A12]
          have h2 : A12 = A12 * E2 := by apply Alg8.ext <;> simp [A12, E2]
          rw [← mul_smul, h1, add_smul, mul_smul, mul_smul, h2, mul_smul, hx.1, hx.2.1]; simp
        · have h1 : E2 * r = algebraMap ℚ Alg8 r.e2 * E2 + algebraMap ℚ Alg8 r.a23 * A23 := by
            apply Alg8.ext <;> simp [E2, A23]
          have h2 : A23 = A23 * E3 := by apply Alg8.ext <;> simp [A23, E3]
          rw [← mul_smul, h1, add_smul, mul_smul, mul_smul, h2, mul_smul, hx.2.1, hx.2.2]; simp
        · have h1 : E3 * r = algebraMap ℚ Alg8 r.e3 * E3 := by apply Alg8.ext <;> simp [E3]
          rw [← mul_smul, h1, mul_smul, hx.2.2]; simp }
  let F2 : Submodule Alg8 X :=
    { carrier := {x | E2 • x = 0 ∧ E3 • x = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simp [smul_add, hx.1, hx.2, hy.1, hy.2]
      smul_mem' := fun r x hx => by
        refine ⟨?_, ?_⟩
        · have h1 : E2 * r = algebraMap ℚ Alg8 r.e2 * E2 + algebraMap ℚ Alg8 r.a23 * A23 := by
            apply Alg8.ext <;> simp [E2, A23]
          have h2 : A23 = A23 * E3 := by apply Alg8.ext <;> simp [A23, E3]
          rw [← mul_smul, h1, add_smul, mul_smul, mul_smul, h2, mul_smul, hx.1, hx.2]; simp
        · have h1 : E3 * r = algebraMap ℚ Alg8 r.e3 * E3 := by apply Alg8.ext <;> simp [E3]
          rw [← mul_smul, h1, mul_smul, hx.2]; simp }
  let F3 : Submodule Alg8 X :=
    { carrier := {x | E3 • x = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by
        change E3 • _ = 0
        rw [smul_add, hx, hy, add_zero]
      smul_mem' := fun r x hx => by
        change E3 • (r • x) = 0
        have h1 : E3 * r = algebraMap ℚ Alg8 r.e3 * E3 := by apply Alg8.ext <;> simp [E3]
        rw [← mul_smul, h1, mul_smul, hx]; simp }
  haveI hF1 : HasProjectiveDimensionLT (ModuleCat.of Alg8 F1) 4 := by
    refine hasPD4_of_concentrated 0 fun r ⟨x, hx1, hx2, hx3⟩ => Subtype.ext ?_
    change r • x = algebraMap ℚ Alg8 r.e0 • x
    have hr : r - algebraMap ℚ Alg8 r.e0 =
        (r - algebraMap ℚ Alg8 r.e0) * E1 +
        (r - algebraMap ℚ Alg8 r.e0) * E2 +
        (r - algebraMap ℚ Alg8 r.e0) * E3 := by apply Alg8.ext <;> simp [E1, E2, E3] <;> ring
    rw [← sub_eq_zero, ← sub_smul, hr, add_smul, add_smul, mul_smul, mul_smul, mul_smul,
      hx1, hx2, hx3]; simp
  let F1in2 : Submodule Alg8 F2 := F1.comap F2.subtype
  have hF1in2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 F1in2) 4 := by
    let e : F1 ≃ₗ[Alg8] F1in2 :=
      { toFun := fun x => ⟨⟨x.1, x.2.2.1, x.2.2.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact hasProjectiveDimensionLT_of_iso e.toModuleIso 4
  have hQ1 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (F2 ⧸ F1in2)) 4 := by
    refine hasPD4_of_concentrated 1 fun r q => ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (r • x) = Submodule.Quotient.mk (algebraMap ℚ Alg8 r.e1 • x)
      rw [Submodule.Quotient.eq]
      change (r • x.1 - algebraMap ℚ Alg8 r.e1 • x.1) ∈ F1
      have h1 : E1 * (r - algebraMap ℚ Alg8 r.e1) = algebraMap ℚ Alg8 r.a12 * A12 := by
        apply Alg8.ext <;> simp [E1, A12] <;> ring
      have h2 : E2 * (r - algebraMap ℚ Alg8 r.e1) =
          algebraMap ℚ Alg8 (r.e2 - r.e1) * E2 + algebraMap ℚ Alg8 r.a23 * A23 := by
        apply Alg8.ext <;> simp [E2, A23] <;> ring
      have h3 : E3 * (r - algebraMap ℚ Alg8 r.e1) = algebraMap ℚ Alg8 (r.e3 - r.e1) * E3 := by
        apply Alg8.ext <;> simp [E3] <;> ring
      have hA12 : A12 = A12 * E2 := by apply Alg8.ext <;> simp [A12, E2]
      have hA23 : A23 = A23 * E3 := by apply Alg8.ext <;> simp [A23, E3]
      refine ⟨?_, ?_, ?_⟩
      · rw [← sub_smul, ← mul_smul, h1, mul_smul, hA12, mul_smul, x.2.1]; simp
      · rw [← sub_smul, ← mul_smul, h2, add_smul, mul_smul, mul_smul, hA23, mul_smul,
          x.2.1, x.2.2]; simp
      · rw [← sub_smul, ← mul_smul, h3, mul_smul, x.2.2]; simp
  haveI hF2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 F2) 4 :=
    hasPD4_of_submodule F1in2 hF1in2 hQ1
  let F2in3 : Submodule Alg8 F3 := F2.comap F3.subtype
  have hF2in3 : HasProjectiveDimensionLT (ModuleCat.of Alg8 F2in3) 4 := by
    let e : F2 ≃ₗ[Alg8] F2in3 :=
      { toFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact hasProjectiveDimensionLT_of_iso e.toModuleIso 4
  have hQ2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (F3 ⧸ F2in3)) 4 := by
    refine hasPD4_of_concentrated 2 fun r q => ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (r • x) = Submodule.Quotient.mk (algebraMap ℚ Alg8 r.e2 • x)
      rw [Submodule.Quotient.eq]
      change (r • x.1 - algebraMap ℚ Alg8 r.e2 • x.1) ∈ F2
      have h2 : E2 * (r - algebraMap ℚ Alg8 r.e2) = algebraMap ℚ Alg8 r.a23 * A23 := by
        apply Alg8.ext <;> simp [E2, A23] <;> ring
      have h3 : E3 * (r - algebraMap ℚ Alg8 r.e2) = algebraMap ℚ Alg8 (r.e3 - r.e2) * E3 := by
        apply Alg8.ext <;> simp [E3] <;> ring
      have hA23 : A23 = A23 * E3 := by apply Alg8.ext <;> simp [A23, E3]
      refine ⟨?_, ?_⟩
      · rw [← sub_smul, ← mul_smul, h2, mul_smul, hA23, mul_smul, x.2]; simp
      · rw [← sub_smul, ← mul_smul, h3, mul_smul, x.2]; simp
  have hF3 : HasProjectiveDimensionLT (ModuleCat.of Alg8 F3) 4 :=
    hasPD4_of_submodule F2in3 hF2in3 hQ2
  have hQ3 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (X ⧸ F3)) 4 := by
    refine hasPD4_of_concentrated 3 fun r q => ?_
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (r • x) = Submodule.Quotient.mk (algebraMap ℚ Alg8 r.e3 • x)
      rw [Submodule.Quotient.eq]
      change E3 • (r • x - algebraMap ℚ Alg8 r.e3 • x) = 0
      have h3 : E3 * (r - algebraMap ℚ Alg8 r.e3) = 0 := by apply Alg8.ext <;> simp [E3] <;> ring
      rw [← sub_smul, ← mul_smul, h3, zero_smul]
  haveI hX : HasProjectiveDimensionLT X 4 := hasPD4_of_submodule F3 hF3 hQ3
  exact HasProjectiveDimensionLT.subsingleton X 4 4 (le_refl 4) Y

/-! ### Part 3: Injective modules via `DualAlg = (Alg8 →ₗ[ℚ] ℚ)` and retracts -/

structure DualAlg where
  fn : Alg8 →ₗ[ℚ] ℚ

namespace DualAlg

lemma ext {f g : DualAlg} (h : ∀ s : Alg8, f.fn s = g.fn s) : f = g := by
  cases f; cases g; congr 1; exact LinearMap.ext h

instance : Zero DualAlg := ⟨⟨0⟩⟩
instance : Add DualAlg := ⟨fun f g => ⟨f.fn + g.fn⟩⟩
instance : Neg DualAlg := ⟨fun f => ⟨-f.fn⟩⟩
instance : Sub DualAlg := ⟨fun f g => ⟨f.fn - g.fn⟩⟩
instance : SMul Alg8 DualAlg :=
  ⟨fun r f =>
    ⟨{ toFun := fun s => f.fn (s * r)
       map_add' := fun s t => by rw [add_mul, map_add]
       map_smul' := fun q s => by
         have h : (q • s) * r = q • (s * r) := by apply Alg8.ext <;> simp <;> ring
         rw [h, map_smul]; rfl }⟩⟩

@[simp] lemma zero_fn (s : Alg8) : (0 : DualAlg).fn s = 0 := rfl
@[simp] lemma add_fn (f g : DualAlg) (s : Alg8) : (f + g).fn s = f.fn s + g.fn s := rfl
@[simp] lemma neg_fn (f : DualAlg) (s : Alg8) : (-f).fn s = -f.fn s := rfl
@[simp] lemma sub_fn (f g : DualAlg) (s : Alg8) : (f - g).fn s = f.fn s - g.fn s := rfl
@[simp] lemma smul_fn (r : Alg8) (f : DualAlg) (s : Alg8) : (r • f).fn s = f.fn (s * r) := rfl

instance : AddCommGroup DualAlg where
  add_assoc a b c := DualAlg.ext fun s => add_assoc _ _ _
  zero_add a := DualAlg.ext fun s => zero_add _
  add_zero a := DualAlg.ext fun s => add_zero _
  add_comm a b := DualAlg.ext fun s => add_comm _ _
  neg_add_cancel a := DualAlg.ext fun s => neg_add_cancel _
  sub_eq_add_neg a b := DualAlg.ext fun s => sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg8 DualAlg where
  one_smul f := DualAlg.ext fun s => by simp [mul_one]
  mul_smul r t f := DualAlg.ext fun s => by simp [mul_assoc]
  smul_zero r := DualAlg.ext fun s => rfl
  smul_add r f g := DualAlg.ext fun s => rfl
  add_smul r t f := DualAlg.ext fun s => by simp [mul_add]
  zero_smul f := DualAlg.ext fun s => by simp

end DualAlg

lemma dualAlg_injective : Module.Injective Alg8 DualAlg := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  letI : Module ℚ X := Module.compHom X (algebraMap ℚ Alg8)
  letI : Module ℚ Y := Module.compHom Y (algebraMap ℚ Alg8)
  let fQ : X →ₗ[ℚ] Y :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun q x => f.map_smul (algebraMap ℚ Alg8 q) x }
  have hfQ : LinearMap.ker fQ = ⊥ := LinearMap.ker_eq_bot.mpr hf
  obtain ⟨r, hr⟩ := fQ.exists_leftInverse_of_injective hfQ
  have hrf : ∀ x, r (f x) = x := fun x => LinearMap.congr_fun hr x
  refine ⟨{
    toFun := fun y =>
      ⟨{ toFun := fun a => (g (r (a • y))).fn 1
         map_add' := fun a b => by
           rw [add_smul, map_add, map_add, DualAlg.add_fn]
         map_smul' := fun q a => by
           have h1 : (q • a) • y = algebraMap ℚ Alg8 q • (a • y) := by
             have hqa : q • a = algebraMap ℚ Alg8 q * a := by apply Alg8.ext <;> simp
             rw [hqa, mul_smul]
           rw [h1]
           have hrq : r (algebraMap ℚ Alg8 q • (a • y)) = algebraMap ℚ Alg8 q • r (a • y) :=
             r.map_smul q (a • y)
           rw [hrq, g.map_smul, DualAlg.smul_fn]
           have h2 : (1 : Alg8) * algebraMap ℚ Alg8 q = q • (1 : Alg8) := by apply Alg8.ext <;> simp
           rw [h2, (g (r (a • y))).fn.map_smul, smul_eq_mul]; rfl }⟩
    map_add' := fun y₁ y₂ => DualAlg.ext fun a => by
      change (g (r (a • (y₁ + y₂)))).fn 1 = (g (r (a • y₁))).fn 1 + (g (r (a • y₂))).fn 1
      rw [smul_add, map_add, map_add, DualAlg.add_fn]
    map_smul' := fun b y => DualAlg.ext fun a => by
      change (g (r (a • (b • y)))).fn 1 = (g (r ((a * b) • y))).fn 1
      rw [mul_smul] }, fun x => DualAlg.ext fun a => by
    change (g (r (a • f x))).fn 1 = (g x).fn a
    rw [← f.map_smul, hrf, g.map_smul, DualAlg.smul_fn, one_mul]⟩

lemma injective_of_retract {M N : Type} [AddCommGroup M] [Module Alg8 M]
    [AddCommGroup N] [Module Alg8 N] (hN : Module.Injective Alg8 N)
    (i : M →ₗ[Alg8] N) (p : N →ₗ[Alg8] M) (hpi : ∀ x, p (i x) = x) :
    Module.Injective Alg8 M := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := hN.out f hf (i.comp g)
  refine ⟨p.comp h, fun x => ?_⟩
  simp [hh x, hpi]

lemma injective_prod {M N : Type} [AddCommGroup M] [Module Alg8 M]
    [AddCommGroup N] [Module Alg8 N]
    (hM : Module.Injective Alg8 M) (hN : Module.Injective Alg8 N) :
    Module.Injective Alg8 (M × N) := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h₁, hh₁⟩ := hM.out f hf ((LinearMap.fst Alg8 M N).comp g)
  obtain ⟨h₂, hh₂⟩ := hN.out f hf ((LinearMap.snd Alg8 M N).comp g)
  refine ⟨h₁.prod h₂, fun x => Prod.ext (hh₁ x) (hh₂ x)⟩

lemma injective_punit : Module.Injective Alg8 PUnit :=
  ⟨fun _ _ _ _ _ _ _ _ _ => ⟨0, fun _ => Subsingleton.elim _ _⟩⟩

/-- Indecomposable injective `I(0) = D(e₀ A)` (dim 3). -/
structure Inj0 where
  v0 : ℚ
  v1 : ℚ
  v3 : ℚ

namespace Inj0

lemma ext {x y : Inj0} (h0 : x.v0 = y.v0) (h1 : x.v1 = y.v1) (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; simp_all

instance : Zero Inj0 := ⟨⟨0, 0, 0⟩⟩
instance : Add Inj0 := ⟨fun x y => ⟨x.v0 + y.v0, x.v1 + y.v1, x.v3 + y.v3⟩⟩
instance : Neg Inj0 := ⟨fun x => ⟨-x.v0, -x.v1, -x.v3⟩⟩
instance : Sub Inj0 := ⟨fun x y => ⟨x.v0 - y.v0, x.v1 - y.v1, x.v3 - y.v3⟩⟩
instance : SMul Alg8 Inj0 :=
  ⟨fun r x => ⟨r.e0 * x.v0 + r.a01 * x.v1 + r.a03 * x.v3, r.e1 * x.v1, r.e3 * x.v3⟩⟩

@[simp] lemma zero_v0 : (0 : Inj0).v0 = 0 := rfl
@[simp] lemma zero_v1 : (0 : Inj0).v1 = 0 := rfl
@[simp] lemma zero_v3 : (0 : Inj0).v3 = 0 := rfl
@[simp] lemma add_v0 (x y : Inj0) : (x + y).v0 = x.v0 + y.v0 := rfl
@[simp] lemma add_v1 (x y : Inj0) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] lemma add_v3 (x y : Inj0) : (x + y).v3 = x.v3 + y.v3 := rfl
@[simp] lemma neg_v0 (x : Inj0) : (-x).v0 = -x.v0 := rfl
@[simp] lemma neg_v1 (x : Inj0) : (-x).v1 = -x.v1 := rfl
@[simp] lemma neg_v3 (x : Inj0) : (-x).v3 = -x.v3 := rfl
@[simp] lemma sub_v0 (x y : Inj0) : (x - y).v0 = x.v0 - y.v0 := rfl
@[simp] lemma sub_v1 (x y : Inj0) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] lemma sub_v3 (x y : Inj0) : (x - y).v3 = x.v3 - y.v3 := rfl
@[simp] lemma smul_v0 (r : Alg8) (x : Inj0) :
    (r • x).v0 = r.e0 * x.v0 + r.a01 * x.v1 + r.a03 * x.v3 := rfl
@[simp] lemma smul_v1 (r : Alg8) (x : Inj0) : (r • x).v1 = r.e1 * x.v1 := rfl
@[simp] lemma smul_v3 (r : Alg8) (x : Inj0) : (r • x).v3 = r.e3 * x.v3 := rfl

instance : AddCommGroup Inj0 where
  add_assoc a b c := by apply Inj0.ext <;> simp <;> ring
  zero_add a := by apply Inj0.ext <;> simp
  add_zero a := by apply Inj0.ext <;> simp
  add_comm a b := by apply Inj0.ext <;> simp <;> ring
  neg_add_cancel a := by apply Inj0.ext <;> simp
  sub_eq_add_neg a b := by apply Inj0.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg8 Inj0 where
  one_smul x := by apply Inj0.ext <;> simp
  mul_smul r s x := by apply Inj0.ext <;> simp <;> ring
  smul_zero r := by apply Inj0.ext <;> simp
  smul_add r x y := by apply Inj0.ext <;> simp <;> ring
  add_smul r s x := by apply Inj0.ext <;> simp <;> ring
  zero_smul x := by apply Inj0.ext <;> simp

end Inj0

lemma inj0_injective : Module.Injective Alg8 Inj0 := by
  let i : Inj0 →ₗ[Alg8] DualAlg :=
    { toFun := fun x =>
        ⟨{ toFun := fun s => s.e0 * x.v0 + s.a01 * x.v1 + s.a03 * x.v3
           map_add' := fun s t => by simp; ring
           map_smul' := fun q s => by simp; ring }⟩
      map_add' := fun x y => DualAlg.ext fun s => by
        change s.e0 * (x.v0 + y.v0) + s.a01 * (x.v1 + y.v1) + s.a03 * (x.v3 + y.v3) =
          (s.e0 * x.v0 + s.a01 * x.v1 + s.a03 * x.v3) + (s.e0 * y.v0 + s.a01 * y.v1 + s.a03 * y.v3)
        ring
      map_smul' := fun r x => DualAlg.ext fun s => by
        change s.e0 * (r.e0 * x.v0 + r.a01 * x.v1 + r.a03 * x.v3) + s.a01 * (r.e1 * x.v1) +
            s.a03 * (r.e3 * x.v3) =
          (s * r).e0 * x.v0 + (s * r).a01 * x.v1 + (s * r).a03 * x.v3
        simp; ring }
  let p : DualAlg →ₗ[Alg8] Inj0 :=
    { toFun := fun f => ⟨f.fn E0, f.fn A01, f.fn A03⟩
      map_add' := fun f g => Inj0.ext rfl rfl rfl
      map_smul' := fun r f => by
        have h0 : E0 * r = r.e0 • E0 + r.a01 • A01 + r.a03 • A03 := by
          apply Alg8.ext <;> simp [E0, A01, A03]
        have h1 : A01 * r = r.e1 • A01 := by apply Alg8.ext <;> simp [A01]
        have h3 : A03 * r = r.e3 • A03 := by apply Alg8.ext <;> simp [A03]
        apply Inj0.ext
        · change f.fn (E0 * r) = r.e0 * f.fn E0 + r.a01 * f.fn A01 + r.a03 * f.fn A03
          rw [h0, map_add, map_add, map_smul, map_smul, map_smul]; simp
        · change f.fn (A01 * r) = r.e1 * f.fn A01
          rw [h1, map_smul]; simp
        · change f.fn (A03 * r) = r.e3 * f.fn A03
          rw [h3, map_smul]; simp }
  exact injective_of_retract dualAlg_injective i p (fun x => Inj0.ext
    (by change E0.e0 * x.v0 + E0.a01 * x.v1 + E0.a03 * x.v3 = x.v0; simp [E0])
    (by change A01.e0 * x.v0 + A01.a01 * x.v1 + A01.a03 * x.v3 = x.v1; simp [A01])
    (by change A03.e0 * x.v0 + A03.a01 * x.v1 + A03.a03 * x.v3 = x.v3; simp [A03]))

/-- Indecomposable injective `I(1) = D(e₁ A)` (dim 2). -/
structure Inj1 where
  v1 : ℚ
  v2 : ℚ

namespace Inj1

lemma ext {x y : Inj1} (h1 : x.v1 = y.v1) (h2 : x.v2 = y.v2) : x = y := by
  cases x; cases y; simp_all

instance : Zero Inj1 := ⟨⟨0, 0⟩⟩
instance : Add Inj1 := ⟨fun x y => ⟨x.v1 + y.v1, x.v2 + y.v2⟩⟩
instance : Neg Inj1 := ⟨fun x => ⟨-x.v1, -x.v2⟩⟩
instance : Sub Inj1 := ⟨fun x y => ⟨x.v1 - y.v1, x.v2 - y.v2⟩⟩
instance : SMul Alg8 Inj1 := ⟨fun r x => ⟨r.e1 * x.v1 + r.a12 * x.v2, r.e2 * x.v2⟩⟩

@[simp] lemma zero_v1 : (0 : Inj1).v1 = 0 := rfl
@[simp] lemma zero_v2 : (0 : Inj1).v2 = 0 := rfl
@[simp] lemma add_v1 (x y : Inj1) : (x + y).v1 = x.v1 + y.v1 := rfl
@[simp] lemma add_v2 (x y : Inj1) : (x + y).v2 = x.v2 + y.v2 := rfl
@[simp] lemma neg_v1 (x : Inj1) : (-x).v1 = -x.v1 := rfl
@[simp] lemma neg_v2 (x : Inj1) : (-x).v2 = -x.v2 := rfl
@[simp] lemma sub_v1 (x y : Inj1) : (x - y).v1 = x.v1 - y.v1 := rfl
@[simp] lemma sub_v2 (x y : Inj1) : (x - y).v2 = x.v2 - y.v2 := rfl
@[simp] lemma smul_v1 (r : Alg8) (x : Inj1) : (r • x).v1 = r.e1 * x.v1 + r.a12 * x.v2 := rfl
@[simp] lemma smul_v2 (r : Alg8) (x : Inj1) : (r • x).v2 = r.e2 * x.v2 := rfl

instance : AddCommGroup Inj1 where
  add_assoc a b c := by apply Inj1.ext <;> simp <;> ring
  zero_add a := by apply Inj1.ext <;> simp
  add_zero a := by apply Inj1.ext <;> simp
  add_comm a b := by apply Inj1.ext <;> simp <;> ring
  neg_add_cancel a := by apply Inj1.ext <;> simp
  sub_eq_add_neg a b := by apply Inj1.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg8 Inj1 where
  one_smul x := by apply Inj1.ext <;> simp
  mul_smul r s x := by apply Inj1.ext <;> simp <;> ring
  smul_zero r := by apply Inj1.ext <;> simp
  smul_add r x y := by apply Inj1.ext <;> simp <;> ring
  add_smul r s x := by apply Inj1.ext <;> simp <;> ring
  zero_smul x := by apply Inj1.ext <;> simp

end Inj1

lemma inj1_injective : Module.Injective Alg8 Inj1 := by
  let i : Inj1 →ₗ[Alg8] DualAlg :=
    { toFun := fun x =>
        ⟨{ toFun := fun s => s.e1 * x.v1 + s.a12 * x.v2
           map_add' := fun s t => by simp; ring
           map_smul' := fun q s => by simp; ring }⟩
      map_add' := fun x y => DualAlg.ext fun s => by
        change s.e1 * (x.v1 + y.v1) + s.a12 * (x.v2 + y.v2) =
          (s.e1 * x.v1 + s.a12 * x.v2) + (s.e1 * y.v1 + s.a12 * y.v2)
        ring
      map_smul' := fun r x => DualAlg.ext fun s => by
        change s.e1 * (r.e1 * x.v1 + r.a12 * x.v2) + s.a12 * (r.e2 * x.v2) =
          (s * r).e1 * x.v1 + (s * r).a12 * x.v2
        simp; ring }
  let p : DualAlg →ₗ[Alg8] Inj1 :=
    { toFun := fun f => ⟨f.fn E1, f.fn A12⟩
      map_add' := fun f g => Inj1.ext rfl rfl
      map_smul' := fun r f => by
        have h1 : E1 * r = r.e1 • E1 + r.a12 • A12 := by apply Alg8.ext <;> simp [E1, A12]
        have h2 : A12 * r = r.e2 • A12 := by apply Alg8.ext <;> simp [A12]
        apply Inj1.ext
        · change f.fn (E1 * r) = r.e1 * f.fn E1 + r.a12 * f.fn A12
          rw [h1, map_add, map_smul, map_smul]; simp
        · change f.fn (A12 * r) = r.e2 * f.fn A12
          rw [h2, map_smul]; simp }
  exact injective_of_retract dualAlg_injective i p (fun x => Inj1.ext
    (by change E1.e1 * x.v1 + E1.a12 * x.v2 = x.v1; simp [E1])
    (by change A12.e1 * x.v1 + A12.a12 * x.v2 = x.v2; simp [A12]))

/-- Indecomposable injective `I(2) = D(e₂ A)` (dim 2). -/
structure Inj2 where
  v2 : ℚ
  v3 : ℚ

namespace Inj2

lemma ext {x y : Inj2} (h2 : x.v2 = y.v2) (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; simp_all

instance : Zero Inj2 := ⟨⟨0, 0⟩⟩
instance : Add Inj2 := ⟨fun x y => ⟨x.v2 + y.v2, x.v3 + y.v3⟩⟩
instance : Neg Inj2 := ⟨fun x => ⟨-x.v2, -x.v3⟩⟩
instance : Sub Inj2 := ⟨fun x y => ⟨x.v2 - y.v2, x.v3 - y.v3⟩⟩
instance : SMul Alg8 Inj2 := ⟨fun r x => ⟨r.e2 * x.v2 + r.a23 * x.v3, r.e3 * x.v3⟩⟩

@[simp] lemma zero_v2 : (0 : Inj2).v2 = 0 := rfl
@[simp] lemma zero_v3 : (0 : Inj2).v3 = 0 := rfl
@[simp] lemma add_v2 (x y : Inj2) : (x + y).v2 = x.v2 + y.v2 := rfl
@[simp] lemma add_v3 (x y : Inj2) : (x + y).v3 = x.v3 + y.v3 := rfl
@[simp] lemma neg_v2 (x : Inj2) : (-x).v2 = -x.v2 := rfl
@[simp] lemma neg_v3 (x : Inj2) : (-x).v3 = -x.v3 := rfl
@[simp] lemma sub_v2 (x y : Inj2) : (x - y).v2 = x.v2 - y.v2 := rfl
@[simp] lemma sub_v3 (x y : Inj2) : (x - y).v3 = x.v3 - y.v3 := rfl
@[simp] lemma smul_v2 (r : Alg8) (x : Inj2) : (r • x).v2 = r.e2 * x.v2 + r.a23 * x.v3 := rfl
@[simp] lemma smul_v3 (r : Alg8) (x : Inj2) : (r • x).v3 = r.e3 * x.v3 := rfl

instance : AddCommGroup Inj2 where
  add_assoc a b c := by apply Inj2.ext <;> simp <;> ring
  zero_add a := by apply Inj2.ext <;> simp
  add_zero a := by apply Inj2.ext <;> simp
  add_comm a b := by apply Inj2.ext <;> simp <;> ring
  neg_add_cancel a := by apply Inj2.ext <;> simp
  sub_eq_add_neg a b := by apply Inj2.ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg8 Inj2 where
  one_smul x := by apply Inj2.ext <;> simp
  mul_smul r s x := by apply Inj2.ext <;> simp <;> ring
  smul_zero r := by apply Inj2.ext <;> simp
  smul_add r x y := by apply Inj2.ext <;> simp <;> ring
  add_smul r s x := by apply Inj2.ext <;> simp <;> ring
  zero_smul x := by apply Inj2.ext <;> simp

end Inj2

lemma inj2_injective : Module.Injective Alg8 Inj2 := by
  let i : Inj2 →ₗ[Alg8] DualAlg :=
    { toFun := fun x =>
        ⟨{ toFun := fun s => s.e2 * x.v2 + s.a23 * x.v3
           map_add' := fun s t => by simp; ring
           map_smul' := fun q s => by simp; ring }⟩
      map_add' := fun x y => DualAlg.ext fun s => by
        change s.e2 * (x.v2 + y.v2) + s.a23 * (x.v3 + y.v3) =
          (s.e2 * x.v2 + s.a23 * x.v3) + (s.e2 * y.v2 + s.a23 * y.v3)
        ring
      map_smul' := fun r x => DualAlg.ext fun s => by
        change s.e2 * (r.e2 * x.v2 + r.a23 * x.v3) + s.a23 * (r.e3 * x.v3) =
          (s * r).e2 * x.v2 + (s * r).a23 * x.v3
        simp; ring }
  let p : DualAlg →ₗ[Alg8] Inj2 :=
    { toFun := fun f => ⟨f.fn E2, f.fn A23⟩
      map_add' := fun f g => Inj2.ext rfl rfl
      map_smul' := fun r f => by
        have h2 : E2 * r = r.e2 • E2 + r.a23 • A23 := by apply Alg8.ext <;> simp [E2, A23]
        have h3 : A23 * r = r.e3 • A23 := by apply Alg8.ext <;> simp [A23]
        apply Inj2.ext
        · change f.fn (E2 * r) = r.e2 * f.fn E2 + r.a23 * f.fn A23
          rw [h2, map_add, map_smul, map_smul]; simp
        · change f.fn (A23 * r) = r.e3 * f.fn A23
          rw [h3, map_smul]; simp }
  exact injective_of_retract dualAlg_injective i p (fun x => Inj2.ext
    (by change E2.e2 * x.v2 + E2.a23 * x.v3 = x.v2; simp [E2])
    (by change A23.e2 * x.v2 + A23.a23 * x.v3 = x.v3; simp [A23]))

/-- Indecomposable injective `I(3) = D(e₃ A) = S₃` (dim 1). -/
structure Inj3 where
  v3 : ℚ

namespace Inj3

lemma ext {x y : Inj3} (h3 : x.v3 = y.v3) : x = y := by
  cases x; cases y; simp_all

instance : Zero Inj3 := ⟨⟨0⟩⟩
instance : Add Inj3 := ⟨fun x y => ⟨x.v3 + y.v3⟩⟩
instance : Neg Inj3 := ⟨fun x => ⟨-x.v3⟩⟩
instance : Sub Inj3 := ⟨fun x y => ⟨x.v3 - y.v3⟩⟩
instance : SMul Alg8 Inj3 := ⟨fun r x => ⟨r.e3 * x.v3⟩⟩

@[simp] lemma zero_v3 : (0 : Inj3).v3 = 0 := rfl
@[simp] lemma add_v3 (x y : Inj3) : (x + y).v3 = x.v3 + y.v3 := rfl
@[simp] lemma neg_v3 (x : Inj3) : (-x).v3 = -x.v3 := rfl
@[simp] lemma sub_v3 (x y : Inj3) : (x - y).v3 = x.v3 - y.v3 := rfl
@[simp] lemma smul_v3 (r : Alg8) (x : Inj3) : (r • x).v3 = r.e3 * x.v3 := rfl

instance : AddCommGroup Inj3 where
  add_assoc a b c := Inj3.ext (add_assoc _ _ _)
  zero_add a := Inj3.ext (zero_add _)
  add_zero a := Inj3.ext (add_zero _)
  add_comm a b := Inj3.ext (add_comm _ _)
  neg_add_cancel a := Inj3.ext (neg_add_cancel _)
  sub_eq_add_neg a b := Inj3.ext (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module Alg8 Inj3 where
  one_smul x := Inj3.ext (by simp)
  mul_smul r s x := Inj3.ext (by simp; ring)
  smul_zero r := Inj3.ext (by simp)
  smul_add r x y := Inj3.ext (by simp; ring)
  add_smul r s x := Inj3.ext (by simp; ring)
  zero_smul x := Inj3.ext (by simp)

end Inj3

lemma inj3_injective : Module.Injective Alg8 Inj3 := by
  let i : Inj3 →ₗ[Alg8] DualAlg :=
    { toFun := fun x =>
        ⟨{ toFun := fun s => s.e3 * x.v3
           map_add' := fun s t => by simp; ring
           map_smul' := fun q s => by simp; ring }⟩
      map_add' := fun x y => DualAlg.ext fun s => by
        change s.e3 * (x.v3 + y.v3) = s.e3 * x.v3 + s.e3 * y.v3; ring
      map_smul' := fun r x => DualAlg.ext fun s => by
        change s.e3 * (r.e3 * x.v3) = (s * r).e3 * x.v3; simp; ring }
  let p : DualAlg →ₗ[Alg8] Inj3 :=
    { toFun := fun f => ⟨f.fn E3⟩
      map_add' := fun f g => Inj3.ext rfl
      map_smul' := fun r f => by
        have h3 : E3 * r = r.e3 • E3 := by apply Alg8.ext <;> simp [E3]
        apply Inj3.ext
        change f.fn (E3 * r) = r.e3 * f.fn E3
        rw [h3, map_smul]; simp }
  exact injective_of_retract dualAlg_injective i p (fun x => Inj3.ext
    (by change E3.e3 * x.v3 = x.v3; simp [E3]))

/-! ### Part 4: Minimal injective coresolution `0 → Alg8 → I 0 → I 1 → I 2 → I 3 → 0` -/

abbrev Term0 := (Inj0 × Inj0 × Inj0) × (Inj1 × Inj2)
abbrev Term1 := (Inj1 × Inj1) × (Inj3 × Inj3 × Inj3)
abbrev Term2 := Inj2 × Inj2
abbrev Term3 := Inj3 × Inj3

def Iseq : ℕ → ModuleCat.{0} Alg8
  | 0 => ModuleCat.of Alg8 Term0
  | 1 => ModuleCat.of Alg8 Term1
  | 2 => ModuleCat.of Alg8 Term2
  | 3 => ModuleCat.of Alg8 Term3
  | _ + 4 => ModuleCat.of Alg8 PUnit

def iotaMap : Alg8 →ₗ[Alg8] Term0 where
  toFun r := ((⟨r.e0, 0, 0⟩, ⟨r.a01, r.e1, 0⟩, ⟨r.a03, 0, r.e3⟩), (⟨r.a12, r.e2⟩, ⟨r.a23, r.e3⟩))
  map_add' x y :=
    Prod.ext (Prod.ext (Inj0.ext rfl (by simp) (by simp))
      (Prod.ext (Inj0.ext rfl rfl (by simp)) (Inj0.ext rfl (by simp) rfl)))
      (Prod.ext (Inj1.ext rfl rfl) (Inj2.ext rfl rfl))
  map_smul' r x :=
    Prod.ext (Prod.ext (Inj0.ext (by simp) (by simp) (by simp))
      (Prod.ext (Inj0.ext (by simp) (by simp) (by simp)) (Inj0.ext (by simp) (by simp) (by simp))))
      (Prod.ext (Inj1.ext (by simp) (by simp)) (Inj2.ext (by simp) (by simp)))

def d0Map : Term0 →ₗ[Alg8] Term1 where
  toFun x :=
    ((⟨x.1.1.v1, 0⟩, ⟨x.1.2.2.v1, 0⟩),
     (⟨x.1.1.v3⟩, ⟨x.1.2.1.v3⟩, ⟨x.1.2.2.v3 - x.2.2.v3⟩))
  map_add' x y :=
    Prod.ext (Prod.ext (Inj1.ext rfl (by simp)) (Inj1.ext rfl (by simp)))
      (Prod.ext (Inj3.ext rfl) (Prod.ext (Inj3.ext rfl) (Inj3.ext (by simp; ring))))
  map_smul' r x :=
    Prod.ext (Prod.ext (Inj1.ext (by simp) (by simp)) (Inj1.ext (by simp) (by simp)))
      (Prod.ext (Inj3.ext (by simp)) (Prod.ext (Inj3.ext (by simp)) (Inj3.ext (by simp; ring))))

def d1Map : Term1 →ₗ[Alg8] Term2 where
  toFun x := (⟨x.1.1.v2, 0⟩, ⟨x.1.2.v2, 0⟩)
  map_add' x y := Prod.ext (Inj2.ext rfl (by simp)) (Inj2.ext rfl (by simp))
  map_smul' r x := Prod.ext (Inj2.ext (by simp) (by simp)) (Inj2.ext (by simp) (by simp))

def d2Map : Term2 →ₗ[Alg8] Term3 where
  toFun x := (⟨x.1.v3⟩, ⟨x.2.v3⟩)
  map_add' x y := Prod.ext (Inj3.ext rfl) (Inj3.ext rfl)
  map_smul' r x := Prod.ext (Inj3.ext (by simp)) (Inj3.ext (by simp))

def dSeq : ∀ j : ℕ, Iseq j →ₗ[Alg8] Iseq (j + 1)
  | 0 => d0Map
  | 1 => d1Map
  | 2 => d2Map
  | 3 => (0 : Term3 →ₗ[Alg8] PUnit)
  | _ + 4 => (0 : PUnit →ₗ[Alg8] PUnit)

@[simp] lemma iotaMap_apply (r : Alg8) :
    iotaMap r = ((⟨r.e0, 0, 0⟩, ⟨r.a01, r.e1, 0⟩, ⟨r.a03, 0, r.e3⟩), (⟨r.a12, r.e2⟩, ⟨r.a23, r.e3⟩)) := rfl
@[simp] lemma d0Map_apply (x : Term0) :
    d0Map x = ((⟨x.1.1.v1, 0⟩, ⟨x.1.2.2.v1, 0⟩), (⟨x.1.1.v3⟩, ⟨x.1.2.1.v3⟩, ⟨x.1.2.2.v3 - x.2.2.v3⟩)) := rfl
@[simp] lemma d1Map_apply (x : Term1) :
    d1Map x = (⟨x.1.1.v2, 0⟩, ⟨x.1.2.v2, 0⟩) := rfl
@[simp] lemma d2Map_apply (x : Term2) :
    d2Map x = (⟨x.1.v3⟩, ⟨x.2.v3⟩) := rfl
@[simp] lemma dSeq_0 : dSeq 0 = d0Map := rfl
@[simp] lemma dSeq_1 : dSeq 1 = d1Map := rfl
@[simp] lemma dSeq_2 : dSeq 2 = d2Map := rfl

lemma essential_of_hit {M : Type} [AddCommGroup M] [Module Alg8 M]
    (S : Submodule Alg8 M)
    (h : ∀ x : M, x ≠ 0 → ∃ r : Alg8, r • x ≠ 0 ∧ r • x ∈ S) :
    IsEssential S := by
  intro N hN
  rw [Submodule.ne_bot_iff] at hN ⊢
  obtain ⟨x, hxN, hx0⟩ := hN
  obtain ⟨r, hrx0, hrxS⟩ := h x hx0
  exact ⟨r • x, ⟨N.smul_mem r hxN, hrxS⟩, hrx0⟩

lemma isMinInjCoresolution : IsMinInjCoresolution Alg8 Iseq iotaMap dSeq := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Function.Injective iotaMap
    intro x y h
    exact Alg8.ext
      (congrArg (fun z => z.1.1.v0) h)
      (congrArg (fun z => z.1.2.1.v1) h)
      (congrArg (fun z => z.2.1.v2) h)
      (congrArg (fun z => z.1.2.2.v3) h)
      (congrArg (fun z => z.1.2.1.v0) h)
      (congrArg (fun z => z.1.2.2.v0) h)
      (congrArg (fun z => z.2.1.v1) h)
      (congrArg (fun z => z.2.2.v2) h)
  · -- Function.Exact iotaMap (dSeq 0)
    intro ⟨⟨a, b, c⟩, ⟨u, w⟩⟩
    constructor
    · intro h
      have ha1 : a.v1 = 0 := congrArg (fun z => z.1.1.v1) h
      have hc1 : c.v1 = 0 := congrArg (fun z => z.1.2.v1) h
      have ha3 : a.v3 = 0 := congrArg (fun z => z.2.1.v3) h
      have hb3 : b.v3 = 0 := congrArg (fun z => z.2.2.1.v3) h
      have hcw : c.v3 - w.v3 = 0 := congrArg (fun z => z.2.2.2.v3) h
      have hcw' : c.v3 = w.v3 := sub_eq_zero.mp hcw
      refine ⟨⟨a.v0, b.v1, u.v2, w.v3, b.v0, c.v0, u.v1, w.v2⟩, ?_⟩
      exact Prod.ext
        (Prod.ext (Inj0.ext rfl ha1.symm ha3.symm)
          (Prod.ext (Inj0.ext rfl rfl hb3.symm) (Inj0.ext rfl hc1.symm hcw'.symm)))
        (Prod.ext (Inj1.ext rfl rfl) (Inj2.ext rfl rfl))
    · rintro ⟨r, hr⟩
      rw [← hr]
      exact Prod.ext
        (Prod.ext (Inj1.ext rfl rfl) (Inj1.ext rfl rfl))
        (Prod.ext (Inj3.ext rfl) (Prod.ext (Inj3.ext rfl) (Inj3.ext (sub_self r.e3))))
  · -- ∀ j, Function.Exact (dSeq j) (dSeq (j + 1))
    intro j
    match j with
    | 0 =>
      intro ⟨⟨p1, p2⟩, ⟨q1, q2, q3⟩⟩
      constructor
      · intro h
        have hp1 : p1.v2 = 0 := congrArg (fun z => z.1.v2) h
        have hp2 : p2.v2 = 0 := congrArg (fun z => z.2.v2) h
        refine ⟨((⟨0, p1.v1, q1.v3⟩, ⟨0, 0, q2.v3⟩, ⟨0, p2.v1, q3.v3⟩), (⟨0, 0⟩, ⟨0, 0⟩)), ?_⟩
        exact Prod.ext
          (Prod.ext (Inj1.ext rfl hp1.symm) (Inj1.ext rfl hp2.symm))
          (Prod.ext (Inj3.ext rfl) (Prod.ext (Inj3.ext rfl) (Inj3.ext (sub_zero q3.v3))))
      · rintro ⟨x, hx⟩
        rw [← hx]
        exact Prod.ext (Inj2.ext rfl rfl) (Inj2.ext rfl rfl)
    | 1 =>
      intro ⟨w1, w2⟩
      constructor
      · intro h
        have h1 : w1.v3 = 0 := congrArg (fun z => z.1.v3) h
        have h2 : w2.v3 = 0 := congrArg (fun z => z.2.v3) h
        refine ⟨((⟨0, w1.v2⟩, ⟨0, w2.v2⟩), (⟨0⟩, ⟨0⟩, ⟨0⟩)), ?_⟩
        exact Prod.ext (Inj2.ext rfl h1.symm) (Inj2.ext rfl h2.symm)
      · rintro ⟨x, hx⟩
        rw [← hx]
        exact Prod.ext (Inj3.ext rfl) (Inj3.ext rfl)
    | 2 =>
      intro ⟨t1, t2⟩
      constructor
      · intro _
        refine ⟨(⟨0, t1.v3⟩, ⟨0, t2.v3⟩), Prod.ext (Inj3.ext rfl) (Inj3.ext rfl)⟩
      · intro _; rfl
    | 3 =>
      intro x
      exact ⟨fun _ => ⟨0, @Subsingleton.elim PUnit _ _ _⟩, fun _ => @Subsingleton.elim PUnit _ _ _⟩
    | _ + 4 =>
      intro x
      exact ⟨fun _ => ⟨0, @Subsingleton.elim PUnit _ _ _⟩, fun _ => @Subsingleton.elim PUnit _ _ _⟩
  · -- ∀ j, Module.Injective Alg8 (Iseq j)
    intro j
    match j with
    | 0 =>
      exact injective_prod
        (injective_prod inj0_injective (injective_prod inj0_injective inj0_injective))
        (injective_prod inj1_injective inj2_injective)
    | 1 =>
      exact injective_prod
        (injective_prod inj1_injective inj1_injective)
        (injective_prod inj3_injective (injective_prod inj3_injective inj3_injective))
    | 2 => exact injective_prod inj2_injective inj2_injective
    | 3 => exact injective_prod inj3_injective inj3_injective
    | _ + 4 => exact injective_punit
  · -- IsEssential (LinearMap.range iotaMap)
    refine essential_of_hit (M := Term0) (LinearMap.range iotaMap) fun ⟨⟨a, b, c⟩, ⟨u, w⟩⟩ hne => ?_
    by_cases h1 : a.v1 ≠ 0 ∨ c.v1 ≠ 0
    · refine ⟨A01, ?_, ?_⟩
      · intro hz
        have ha : a.v1 = 0 := by simpa [A01] using congrArg (fun z : Term0 => z.1.1.v0) hz
        have hc : c.v1 = 0 := by simpa [A01] using congrArg (fun z : Term0 => z.1.2.2.v0) hz
        rcases h1 with h | h <;> exact h (by assumption)
      · refine ⟨⟨a.v1, 0, 0, 0, b.v1, c.v1, 0, 0⟩, ?_⟩
        exact Prod.ext
          (Prod.ext (Inj0.ext (by simp [A01]) (by simp [A01]) (by simp [A01]))
            (Prod.ext (Inj0.ext (by simp [A01]) (by simp [A01]) (by simp [A01]))
              (Inj0.ext (by simp [A01]) (by simp [A01]) (by simp [A01]))))
          (Prod.ext (Inj1.ext (by simp [A01]) (by simp [A01]))
            (Inj2.ext (by simp [A01]) (by simp [A01])))
    · push Not at h1
      by_cases h2 : a.v3 ≠ 0 ∨ b.v3 ≠ 0 ∨ c.v3 ≠ w.v3
      · by_cases h2a : a.v3 ≠ 0 ∨ b.v3 ≠ 0 ∨ c.v3 ≠ 0
        · refine ⟨A03, ?_, ?_⟩
          · intro hz
            have ha : a.v3 = 0 := by simpa [A03] using congrArg (fun z : Term0 => z.1.1.v0) hz
            have hb : b.v3 = 0 := by simpa [A03] using congrArg (fun z : Term0 => z.1.2.1.v0) hz
            have hc : c.v3 = 0 := by simpa [A03] using congrArg (fun z : Term0 => z.1.2.2.v0) hz
            rcases h2a with h | h | h <;> exact h (by assumption)
          · refine ⟨⟨a.v3, 0, 0, 0, b.v3, c.v3, 0, 0⟩, ?_⟩
            exact Prod.ext
              (Prod.ext (Inj0.ext (by simp [A03]) (by simp [A03]) (by simp [A03]))
                (Prod.ext (Inj0.ext (by simp [A03]) (by simp [A03]) (by simp [A03]))
                  (Inj0.ext (by simp [A03]) (by simp [A03]) (by simp [A03]))))
              (Prod.ext (Inj1.ext (by simp [A03]) (by simp [A03]))
                (Inj2.ext (by simp [A03]) (by simp [A03])))
        · push Not at h2a
          have hw3 : w.v3 ≠ 0 := by
            rcases h2 with h | h | h
            · exact absurd h2a.1 h
            · exact absurd h2a.2.1 h
            · intro hw0; exact h (by rw [h2a.2.2, hw0])
          refine ⟨A23, ?_, ?_⟩
          · intro hz
            have hw : w.v3 = 0 := by simpa [A23] using congrArg (fun z : Term0 => z.2.2.v2) hz
            exact hw3 hw
          · refine ⟨⟨0, 0, 0, 0, 0, 0, 0, w.v3⟩, ?_⟩
            exact Prod.ext
              (Prod.ext (Inj0.ext (by simp [A23]) (by simp [A23]) (by simp [A23]))
                (Prod.ext (Inj0.ext (by simp [A23]) (by simp [A23]) (by simp [A23]))
                  (Inj0.ext (by simp [A23]) (by simp [A23]) (by simp [A23]))))
              (Prod.ext (Inj1.ext (by simp [A23]) (by simp [A23]))
                (Inj2.ext (by simp [A23]) (by simp [A23])))
      · push Not at h2
        refine ⟨1, by simpa using hne, ?_⟩
        rw [one_smul]
        refine ⟨⟨a.v0, b.v1, u.v2, w.v3, b.v0, c.v0, u.v1, w.v2⟩, ?_⟩
        exact Prod.ext
          (Prod.ext (Inj0.ext rfl h1.1.symm h2.1.symm)
            (Prod.ext (Inj0.ext rfl rfl h2.2.1.symm) (Inj0.ext rfl h1.2.symm h2.2.2.symm)))
          (Prod.ext (Inj1.ext rfl rfl) (Inj2.ext rfl rfl))
  · -- ∀ j, IsEssential (LinearMap.range (dSeq j))
    intro j
    match j with
    | 0 =>
      refine essential_of_hit (M := Term1) (LinearMap.range d0Map) fun ⟨⟨p1, p2⟩, ⟨q1, q2, q3⟩⟩ hne => ?_
      by_cases h : p1.v2 ≠ 0 ∨ p2.v2 ≠ 0
      · refine ⟨A12, ?_, ?_⟩
        · intro hz
          have h1 : p1.v2 = 0 := by simpa [A12] using congrArg (fun z : Term1 => z.1.1.v1) hz
          have h2 : p2.v2 = 0 := by simpa [A12] using congrArg (fun z : Term1 => z.1.2.v1) hz
          rcases h with hp | hp <;> exact hp (by assumption)
        · refine ⟨((⟨0, p1.v2, 0⟩, ⟨0, 0, 0⟩, ⟨0, p2.v2, 0⟩), (⟨0, 0⟩, ⟨0, 0⟩)), ?_⟩
          exact Prod.ext
            (Prod.ext (Inj1.ext (by simp [A12]) (by simp [A12]))
              (Inj1.ext (by simp [A12]) (by simp [A12])))
            (Prod.ext (Inj3.ext (by simp [A12]))
              (Prod.ext (Inj3.ext (by simp [A12])) (Inj3.ext (by simp [A12]))))
      · push Not at h
        refine ⟨1, by simpa using hne, ?_⟩
        rw [one_smul]
        refine ⟨((⟨0, p1.v1, q1.v3⟩, ⟨0, 0, q2.v3⟩, ⟨0, p2.v1, q3.v3⟩), (⟨0, 0⟩, ⟨0, 0⟩)), ?_⟩
        exact Prod.ext
          (Prod.ext (Inj1.ext rfl h.1.symm) (Inj1.ext rfl h.2.symm))
          (Prod.ext (Inj3.ext rfl) (Prod.ext (Inj3.ext rfl) (Inj3.ext (sub_zero q3.v3))))
    | 1 =>
      refine essential_of_hit (M := Term2) (LinearMap.range d1Map) fun ⟨w1, w2⟩ hne => ?_
      by_cases h : w1.v3 ≠ 0 ∨ w2.v3 ≠ 0
      · refine ⟨A23, ?_, ?_⟩
        · intro hz
          have h1 : w1.v3 = 0 := by simpa [A23] using congrArg (fun z : Term2 => z.1.v2) hz
          have h2 : w2.v3 = 0 := by simpa [A23] using congrArg (fun z : Term2 => z.2.v2) hz
          rcases h with hw | hw <;> exact hw (by assumption)
        · refine ⟨((⟨0, w1.v3⟩, ⟨0, w2.v3⟩), (⟨0⟩, ⟨0⟩, ⟨0⟩)), ?_⟩
          exact Prod.ext
            (Inj2.ext (by simp [A23]) (by simp [A23]))
            (Inj2.ext (by simp [A23]) (by simp [A23]))
      · push Not at h
        refine ⟨1, by simpa using hne, ?_⟩
        rw [one_smul]
        refine ⟨((⟨0, w1.v2⟩, ⟨0, w2.v2⟩), (⟨0⟩, ⟨0⟩, ⟨0⟩)), ?_⟩
        exact Prod.ext (Inj2.ext rfl h.1.symm) (Inj2.ext rfl h.2.symm)
    | 2 =>
      refine essential_of_hit (M := Term3) (LinearMap.range d2Map) fun ⟨t1, t2⟩ hne => ?_
      refine ⟨1, by simpa using hne, ?_⟩
      rw [one_smul]
      exact ⟨(⟨0, t1.v3⟩, ⟨0, t2.v3⟩), Prod.ext (Inj3.ext rfl) (Inj3.ext rfl)⟩
    | 3 =>
      intro N hN
      exfalso
      rw [Submodule.ne_bot_iff] at hN
      obtain ⟨x, _, hx⟩ := hN
      exact hx (@Subsingleton.elim PUnit _ _ _)
    | _ + 4 =>
      intro N hN
      exfalso
      rw [Submodule.ne_bot_iff] at hN
      obtain ⟨x, _, hx⟩ := hN
      exact hx (@Subsingleton.elim PUnit _ _ _)

/-! ### Part 5: `PdEqOne Alg8 (Iseq 2)` -/

lemma inj2_hasPD2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 Inj2) 2 := by
  let f : SimpleIso 0 Unit →ₗ[Alg8] Proj3 Unit :=
    { toFun := fun c => ⟨c.val, 0, 0⟩
      map_add' := fun x y => Proj3.ext rfl (by simp) (by simp)
      map_smul' := fun r x => Proj3.ext (by simp) (by simp) (by simp) }
  let g : Proj3 Unit →ₗ[Alg8] Inj2 :=
    { toFun := fun x => ⟨x.c2 (), x.c3 ()⟩
      map_add' := fun x y => Inj2.ext (by simp) (by simp)
      map_smul' := fun r x => Inj2.ext (by simp) (by simp) }
  have h1 := simpleIso0_hasPD1 Unit
  have h2 : HasProjectiveDimensionLT (ModuleCat.of Alg8 (Proj3 Unit)) 2 := by
    haveI := proj3_hasPD1 Unit
    exact hasProjectiveDimensionLT_of_ge _ 1 2 (by omega)
  refine hasPD_X₃_of_exact f g
    (fun x y h => SimpleIso.ext (congrArg Proj3.c0 h))
    (fun w => ⟨⟨0, Finsupp.single () w.v2, Finsupp.single () w.v3⟩,
      Inj2.ext (by change (Finsupp.single () w.v2) () = w.v2; simp)
               (by change (Finsupp.single () w.v3) () = w.v3; simp)⟩)
    ?_ 1 h1 h2
  intro x
  simp only [Set.mem_range, g, f, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · intro hx
    have h2 : x.c2 () = 0 := congrArg Inj2.v2 hx
    have h3 : x.c3 () = 0 := congrArg Inj2.v3 hx
    refine ⟨⟨x.c0⟩, Proj3.ext rfl
      (Finsupp.ext fun u => by cases u; exact h2.symm)
      (Finsupp.ext fun u => by cases u; exact h3.symm)⟩
  · rintro ⟨c, rfl⟩
    exact Inj2.ext (by simp) (by simp)

lemma pdEqOne_I2 : PdEqOne Alg8 (Iseq 2) := by
  constructor
  · -- PdLE Alg8 (Iseq 2) 1
    haveI : HasProjectiveDimensionLT (Iseq 2) 2 := hasPD_prod 2 inj2_hasPD2 inj2_hasPD2
    intro Y
    exact HasProjectiveDimensionLT.subsingleton (Iseq 2) 2 2 (le_refl 2) Y
  · -- ¬ PdLE Alg8 (Iseq 2) 0
    intro h0
    haveI : Projective (Iseq 2) := projective_iff_subsingleton_ext_one.mpr (fun Y => h0 Y)
    let π : (Proj3 Unit × Proj3 Unit) →ₗ[Alg8] Term2 :=
      { toFun := fun p => (⟨p.1.c2 (), p.1.c3 ()⟩, ⟨p.2.c2 (), p.2.c3 ()⟩)
        map_add' := fun x y => Prod.ext (Inj2.ext (by simp) (by simp)) (Inj2.ext (by simp) (by simp))
        map_smul' := fun r x => Prod.ext
          (Inj2.ext (by simp) (by simp))
          (Inj2.ext (by simp) (by simp)) }
    have hπ : Function.Surjective π := fun ⟨w1, w2⟩ =>
      ⟨(⟨0, Finsupp.single () w1.v2, Finsupp.single () w1.v3⟩,
        ⟨0, Finsupp.single () w2.v2, Finsupp.single () w2.v3⟩),
       Prod.ext
         (Inj2.ext (by change (Finsupp.single () w1.v2) () = w1.v2; simp)
                   (by change (Finsupp.single () w1.v3) () = w1.v3; simp))
         (Inj2.ext (by change (Finsupp.single () w2.v2) () = w2.v2; simp)
                   (by change (Finsupp.single () w2.v3) () = w2.v3; simp))⟩
    let πHom : ModuleCat.of Alg8 (Proj3 Unit × Proj3 Unit) ⟶ Iseq 2 := ModuleCat.ofHom π
    haveI : Epi πHom := (ModuleCat.epi_iff_surjective πHom).mpr hπ
    let sHom : Iseq 2 ⟶ ModuleCat.of Alg8 (Proj3 Unit × Proj3 Unit) :=
      Projective.factorThru (𝟙 (Iseq 2)) πHom
    have hsHom : sHom ≫ πHom = 𝟙 (Iseq 2) := Projective.factorThru_comp (𝟙 (Iseq 2)) πHom
    let s : Term2 →ₗ[Alg8] (Proj3 Unit × Proj3 Unit) := sHom.hom
    let z : Term2 := (⟨0, 1⟩, ⟨0, 0⟩)
    have hsz : π (s z) = z := congrArg (fun f : Iseq 2 ⟶ Iseq 2 => f.hom z) hsHom
    have he3 : (s z).1.c3 () = 1 := congrArg (fun t => t.1.v3) hsz
    have hAz : A03 • z = 0 :=
      Prod.ext (Inj2.ext (by simp [z, A03]) (by simp [z, A03]))
               (Inj2.ext (by simp [z, A03]) (by simp [z, A03]))
    have hA : (A03 • s z).1.c0 () = 0 := by
      have hsz0 : A03 • s z = 0 := by rw [← s.map_smul, hAz, s.map_zero]
      rw [hsz0]
      rfl
    have hA' : (A03 • s z).1.c0 () = 1 := by
      change (A03.e0 • (s z).1.c0 + A03.a03 • (s z).1.c3) () = 1
      simp [A03, he3]
    have h10 : (1 : ℚ) = 0 := hA'.symm.trans hA
    norm_num at h10

end
end MO313007H3

theorem OMA.solution : OMA.R_mo_313007_R1.H3 :=
  ⟨ℚ, MO313007H3.Alg8, inferInstance, inferInstance, inferInstance,
   MO313007H3.Alg8.finiteDimensional, MO313007H3.finiteGlobalDim,
   MO313007H3.Iseq, MO313007H3.iotaMap, MO313007H3.dSeq,
   MO313007H3.isMinInjCoresolution, 2, by omega, MO313007H3.pdEqOne_I2⟩
