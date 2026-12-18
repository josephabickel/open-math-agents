import OMAReductions.R_mo_255318_R1

-- Step mo-255318.R1.H4: hypothesis H4 of reduction mo-255318.R1
-- Credit: @josephabickel

namespace MO255318H4

open Computability Turing Turing.TM2 StateTransition

/-- Shortlex successor on `List (Fin (n + 1))` (with most significant digit at head). -/
def nextWordAux {n : ℕ} : List (Fin (n + 1)) → List (Fin (n + 1)) → List (Fin (n + 1))
  | [], acc => (0 : Fin (n + 1)) :: acc
  | d :: rest, acc =>
    if h : d.val + 1 < n + 1 then
      rest.reverse ++ (⟨d.val + 1, h⟩ :: acc)
    else
      nextWordAux rest ((0 : Fin (n + 1)) :: acc)

def nextWord {n : ℕ} (u : List (Fin (n + 1))) : List (Fin (n + 1)) :=
  nextWordAux u.reverse []

/-- Bijective base-`(n + 1)` rank of a word in LSB-first order. -/
def wordRank {n : ℕ} : List (Fin (n + 1)) → ℕ
  | [] => 0
  | d :: rest => (wordRank rest) * (n + 1) + (d.val + 1)

/-- Shortlex rank in MSD-first order. -/
def shortlexRank {n : ℕ} (u : List (Fin (n + 1))) : ℕ :=
  wordRank u.reverse

lemma wordRank_append {n : ℕ} (l r : List (Fin (n + 1))) :
    wordRank (l ++ r) = wordRank l + wordRank r * (n + 1) ^ l.length := by
  induction l with
  | nil => simp [wordRank]
  | cons x xs ih =>
    simp only [List.cons_append, wordRank, List.length_cons, ih, pow_succ]
    ring

lemma wordRank_nextWordAux {n : ℕ} :
    ∀ (rev acc : List (Fin (n + 1))),
      wordRank ((nextWordAux rev acc).reverse) =
        wordRank rev * (n + 1) ^ acc.length + wordRank acc.reverse + (n + 1) ^ acc.length := by
  intro rev
  induction rev with
  | nil =>
    intro acc
    simp only [nextWordAux, List.reverse_cons, wordRank_append, wordRank, zero_mul, zero_add,
      List.length_reverse, Fin.val_zero]
    ring
  | cons d rest ih =>
    intro acc
    simp only [nextWordAux]
    split_ifs with h
    · rw [List.reverse_append, List.reverse_reverse, List.reverse_cons, wordRank_append,
        wordRank_append]
      simp only [wordRank, List.length_append, List.length_reverse, List.length_singleton, pow_succ, pow_one]
      ring
    · rw [ih]
      have hd : d.val = n := by omega
      simp only [List.reverse_cons, List.length_cons, wordRank_append, wordRank, hd,
        List.length_reverse, pow_succ, Fin.val_zero]
      ring

lemma shortlexRank_nextWord {n : ℕ} (u : List (Fin (n + 1))) :
    shortlexRank (nextWord u) = shortlexRank u + 1 := by
  unfold shortlexRank nextWord
  simpa [wordRank] using wordRank_nextWordAux u.reverse []

lemma shortlexRank_iter {n : ℕ} (k : ℕ) :
    shortlexRank ((nextWord (n := n))^[k] []) = k := by
  induction k with
  | zero => simp [shortlexRank, wordRank]
  | succ k ih =>
    rw [Function.iterate_succ_apply', shortlexRank_nextWord, ih]

lemma wordRank_injective {n : ℕ} : Function.Injective (wordRank (n := n)) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons d rest => simp [wordRank] at h
  | cons d₁ r₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [wordRank] at h
    | cons d₂ r₂ =>
      simp only [wordRank] at h
      have hd1 : d₁.val < n + 1 := d₁.isLt
      have hd2 : d₂.val < n + 1 := d₂.isLt
      have hval : d₁.val = d₂.val := by
        have hmod : (wordRank r₁ * (n + 1) + d₁.val) % (n + 1) =
            (wordRank r₂ * (n + 1) + d₂.val) % (n + 1) := by
          have : wordRank r₁ * (n + 1) + d₁.val = wordRank r₂ * (n + 1) + d₂.val := by omega
          rw [this]
        rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hmod
        exact hmod
      have hr : wordRank r₁ = wordRank r₂ := by
        have h1 : wordRank r₁ * (n + 1) = wordRank r₂ * (n + 1) := by omega
        exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h1
      rw [Fin.ext hval, ih hr]

lemma shortlexRank_injective {n : ℕ} : Function.Injective (shortlexRank (n := n)) :=
  fun _ _ h => List.reverse_injective (wordRank_injective h)

lemma nextWord_iter_shortlexRank {n : ℕ} (u : List (Fin (n + 1))) :
    (nextWord (n := n))^[shortlexRank u] [] = u :=
  shortlexRank_injective (shortlexRank_iter (shortlexRank u))

/-- Driver stack indices for the shortlex search machine. -/
inductive DriverK : Type
  | kIn
  | kInv
  | kCand
  | kTmp
  deriving DecidableEq

instance : Fintype DriverK where
  elems := {.kIn, .kInv, .kCand, .kTmp}
  complete x := by cases x <;> simp

/-- Driver program labels. -/
inductive DriverΛ : Type
  | init
  | loadInv1
  | loadInv2
  | loadCand1
  | loadCand2
  | afterSub
  | inc1
  | incCarry
  | incDone
  | cleanup
  | copyOut1
  | copyOut2
  deriving DecidableEq

instance : Fintype DriverΛ where
  elems := {.init, .loadInv1, .loadInv2, .loadCand1, .loadCand2, .afterSub,
            .inc1, .incCarry, .incDone, .cleanup, .copyOut1, .copyOut2}
  complete x := by cases x <;> simp

noncomputable section Machine

variable {A : Type} [Fintype A] {n : ℕ} (e : A ≃ Fin (n + 1)) (invA : A → A)
variable {test : List A → Bool} (M : TM2Computable id encodeBool test)

def combinedΓ : M.tm.K ⊕ DriverK → Type
  | Sum.inl k => M.tm.Γ k
  | Sum.inr _ => A

/-- Lift a statement of `M.tm` into the combined machine; `halt` jumps to `DriverΛ.afterSub`. -/
def liftStmt : M.tm.Stmt → TM2.Stmt (combinedΓ (A := A) M) (M.tm.Λ ⊕ DriverΛ) (M.tm.σ × Option A × Bool)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (liftStmt q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .pop k f q  => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (liftStmt q)
  | .load f q   => .load (fun s => (f s.1, s.2)) (liftStmt q)
  | .branch f q1 q2 => .branch (fun s => f s.1) (liftStmt q1) (liftStmt q2)
  | .goto f     => .goto (fun s => Sum.inl (f s.1))
  | .halt       => .goto (fun _ => Sum.inr DriverΛ.afterSub)

/-- Driver program implementing shortlex search calling `M.tm` as a subroutine. -/
def driverProg : DriverΛ → TM2.Stmt (combinedΓ (A := A) M) (M.tm.Λ ⊕ DriverΛ) (M.tm.σ × Option A × Bool)
  | .init =>
    .pop (Sum.inr .kIn) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kInv) (fun s => invA (s.2.1.getD (e.symm 0)))
          (.goto (fun _ => Sum.inr .init)))
        (.goto (fun _ => Sum.inr .loadInv1)))
  | .loadInv1 =>
    .pop (Sum.inr .kInv) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kTmp) (fun s => s.2.1.getD (e.symm 0))
          (.goto (fun _ => Sum.inr .loadInv1)))
        (.goto (fun _ => Sum.inr .loadInv2)))
  | .loadInv2 =>
    .pop (Sum.inr .kTmp) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kInv) (fun s => s.2.1.getD (e.symm 0))
          (.push (Sum.inl M.tm.k₀) (fun s => M.inputAlphabet.invFun (s.2.1.getD (e.symm 0)))
            (.goto (fun _ => Sum.inr .loadInv2))))
        (.goto (fun _ => Sum.inr .loadCand1)))
  | .loadCand1 =>
    .pop (Sum.inr .kCand) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kTmp) (fun s => s.2.1.getD (e.symm 0))
          (.goto (fun _ => Sum.inr .loadCand1)))
        (.goto (fun _ => Sum.inr .loadCand2)))
  | .loadCand2 =>
    .pop (Sum.inr .kTmp) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kCand) (fun s => s.2.1.getD (e.symm 0))
          (.push (Sum.inl M.tm.k₀) (fun s => M.inputAlphabet.invFun (s.2.1.getD (e.symm 0)))
            (.goto (fun _ => Sum.inr .loadCand2))))
        (.load (fun _ => (M.tm.initialState, none, false))
          (.goto (fun _ => Sum.inl M.tm.main))))
  | .afterSub =>
    .pop (Sum.inl M.tm.k₁) (fun s o => (s.1, none, (o.map M.outputAlphabet).getD false))
      (.branch (fun s => s.2.2)
        (.goto (fun _ => Sum.inr .cleanup))
        (.goto (fun _ => Sum.inr .inc1)))
  | .inc1 =>
    .pop (Sum.inr .kCand) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kTmp) (fun s => s.2.1.getD (e.symm 0))
          (.goto (fun _ => Sum.inr .inc1)))
        (.goto (fun _ => Sum.inr .incCarry)))
  | .incCarry =>
    .pop (Sum.inr .kTmp) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.branch (fun s => decide ((e (s.2.1.getD (e.symm 0))).val + 1 < n + 1))
          (.push (Sum.inr .kCand) (fun s =>
              let d := e (s.2.1.getD (e.symm 0))
              if h : d.val + 1 < n + 1 then e.symm ⟨d.val + 1, h⟩ else e.symm 0)
            (.goto (fun _ => Sum.inr .incDone)))
          (.push (Sum.inr .kCand) (fun _ => e.symm 0)
            (.goto (fun _ => Sum.inr .incCarry))))
        (.push (Sum.inr .kCand) (fun _ => e.symm 0)
          (.goto (fun _ => Sum.inr .loadInv1))))
  | .incDone =>
    .pop (Sum.inr .kTmp) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kCand) (fun s => s.2.1.getD (e.symm 0))
          (.goto (fun _ => Sum.inr .incDone)))
        (.goto (fun _ => Sum.inr .loadInv1)))
  | .cleanup =>
    .pop (Sum.inr .kInv) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.goto (fun _ => Sum.inr .cleanup))
        (.goto (fun _ => Sum.inr .copyOut1)))
  | .copyOut1 =>
    .pop (Sum.inr .kCand) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kTmp) (fun s => s.2.1.getD (e.symm 0))
          (.goto (fun _ => Sum.inr .copyOut1)))
        (.goto (fun _ => Sum.inr .copyOut2)))
  | .copyOut2 =>
    .pop (Sum.inr .kTmp) (fun s o => (s.1, o, false))
      (.branch (fun s => s.2.1.isSome)
        (.push (Sum.inr .kIn) (fun s => s.2.1.getD (e.symm 0))
          (.goto (fun _ => Sum.inr .copyOut2)))
        (.load (fun _ => (M.tm.initialState, none, false))
          .halt))

def searchTM : FinTM2 :=
  letI : DecidableEq M.tm.K := M.tm.kDecidableEq
  letI : Fintype M.tm.K := M.tm.kFin
  letI : Fintype M.tm.Λ := M.tm.ΛFin
  letI : Fintype M.tm.σ := M.tm.σFin
  { K := M.tm.K ⊕ DriverK
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inr .kIn
    k₁ := Sum.inr .kIn
    Γ := combinedΓ M
    Λ := M.tm.Λ ⊕ DriverΛ
    main := Sum.inr .init
    ΛFin := inferInstance
    σ := M.tm.σ × Option A × Bool
    initialState := (M.tm.initialState, none, false)
    σFin := inferInstance
    Γk₀Fin := (inferInstance : Fintype A)
    m := Sum.elim (fun l => liftStmt M (M.tm.m l)) (driverProg e invA M) }

def mkStk (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp : List A) :
    ∀ k : (searchTM e invA M).K, List ((searchTM e invA M).Γ k)
  | Sum.inl k => sub k
  | Sum.inr .kIn => sIn
  | Sum.inr .kInv => sInv
  | Sum.inr .kCand => sCand
  | Sum.inr .kTmp => sTmp

def emptySub : ∀ k : M.tm.K, List (M.tm.Γ k) := fun _ => []

def inputSub (w : List (M.tm.Γ M.tm.k₀)) : ∀ k : M.tm.K, List (M.tm.Γ k) :=
  (initList M.tm w).stk

lemma inputSub_nil : inputSub M [] = emptySub M := by
  funext k
  dsimp [inputSub, initList, emptySub]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma update_inputSub (w : List (M.tm.Γ M.tm.k₀)) (x : M.tm.Γ M.tm.k₀) :
    Function.update (inputSub M w) M.tm.k₀ (x :: w) = inputSub M (x :: w) := by
  funext k
  dsimp [Function.update, inputSub, initList]
  split_ifs with h
  · subst h; rfl
  · rfl

lemma update_mkStk_inl (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp : List A)
    (k : M.tm.K) (l : List (M.tm.Γ k)) :
    Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inl k) l =
      mkStk e invA M (Function.update sub k l) sIn sInv sCand sTmp := by
  funext x
  rcases x with k' | d
  · by_cases h : k' = k
    · subst h
      have h1 : Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inl k') l (Sum.inl k') = l :=
        dif_pos rfl
      have h2 : Function.update sub k' l k' = l := dif_pos rfl
      exact h1.trans h2.symm
    · have h1 : Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inl k) l (Sum.inl k') = sub k' :=
        dif_neg (fun heq => h (Sum.inl.inj heq))
      have h2 : Function.update sub k l k' = sub k' := dif_neg h
      exact h1.trans h2.symm
  · cases d <;> exact dif_neg Sum.inr_ne_inl

lemma update_mkStk_kIn (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp sIn' : List A) :
    Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inr .kIn) sIn' =
      mkStk e invA M sub sIn' sInv sCand sTmp := by
  funext x; rcases x with k | d
  · exact dif_neg Sum.inl_ne_inr
  · cases d with
    | kIn => exact dif_pos rfl
    | kInv => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kCand => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kTmp => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))

lemma update_mkStk_kInv (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp sInv' : List A) :
    Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inr .kInv) sInv' =
      mkStk e invA M sub sIn sInv' sCand sTmp := by
  funext x; rcases x with k | d
  · exact dif_neg Sum.inl_ne_inr
  · cases d with
    | kIn => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kInv => exact dif_pos rfl
    | kCand => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kTmp => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))

lemma update_mkStk_kCand (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp sCand' : List A) :
    Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inr .kCand) sCand' =
      mkStk e invA M sub sIn sInv sCand' sTmp := by
  funext x; rcases x with k | d
  · exact dif_neg Sum.inl_ne_inr
  · cases d with
    | kIn => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kInv => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kCand => exact dif_pos rfl
    | kTmp => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))

lemma update_mkStk_kTmp (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp sTmp' : List A) :
    Function.update (mkStk e invA M sub sIn sInv sCand sTmp) (Sum.inr .kTmp) sTmp' =
      mkStk e invA M sub sIn sInv sCand sTmp' := by
  funext x; rcases x with k | d
  · exact dif_neg Sum.inl_ne_inr
  · cases d with
    | kIn => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kInv => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kCand => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kTmp => exact dif_pos rfl

lemma pop_push_eq {stk0 stk1 stk2 : ∀ k : (searchTM e invA M).K, List ((searchTM e invA M).Γ k)}
    {k1 k2 : (searchTM e invA M).K} {l1 : List ((searchTM e invA M).Γ k1)}
    {x : (searchTM e invA M).Γ k2}
    (h1 : Function.update stk0 k1 l1 = stk1)
    (h2 : Function.update stk1 k2 (x :: stk1 k2) = stk2) :
    Function.update (Function.update stk0 k1 l1) k2 (x :: Function.update stk0 k1 l1 k2) = stk2 := by
  subst h1; exact h2

lemma pop_push_push_eq {stk0 stk1 stk2 stk3 : ∀ k : (searchTM e invA M).K, List ((searchTM e invA M).Γ k)}
    {k1 k2 k3 : (searchTM e invA M).K} {l1 : List ((searchTM e invA M).Γ k1)}
    {x2 : (searchTM e invA M).Γ k2} {x3 : (searchTM e invA M).Γ k3}
    (h1 : Function.update stk0 k1 l1 = stk1)
    (h2 : Function.update stk1 k2 (x2 :: stk1 k2) = stk2)
    (h3 : Function.update stk2 k3 (x3 :: stk2 k3) = stk3) :
    Function.update
      (Function.update (Function.update stk0 k1 l1) k2 (x2 :: Function.update stk0 k1 l1 k2))
      k3
      (x3 :: Function.update (Function.update stk0 k1 l1) k2 (x2 :: Function.update stk0 k1 l1 k2) k3) = stk3 := by
  subst h1; subst h2; exact h3

lemma initList_searchTM (v : List A) :
    initList (searchTM e invA M) v =
      ⟨some (Sum.inr .init), (M.tm.initialState, none, false),
        mkStk e invA M (emptySub M) v [] [] []⟩ := by
  refine congrArg (fun stk => (⟨some (Sum.inr .init), (M.tm.initialState, none, false), stk⟩ : (searchTM e invA M).Cfg)) ?_
  funext k
  rcases k with k' | d
  · exact dif_neg Sum.inl_ne_inr
  · cases d with
    | kIn => exact dif_pos rfl
    | kInv => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kCand => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kTmp => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))

lemma haltList_searchTM (u : List A) :
    haltList (searchTM e invA M) u =
      ⟨none, (M.tm.initialState, none, false),
        mkStk e invA M (emptySub M) u [] [] []⟩ := by
  refine congrArg (fun stk => (⟨none, (M.tm.initialState, none, false), stk⟩ : (searchTM e invA M).Cfg)) ?_
  funext k
  rcases k with k' | d
  · exact dif_neg Sum.inl_ne_inr
  · cases d with
    | kIn => exact dif_pos rfl
    | kInv => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kCand => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))
    | kTmp => exact dif_neg (fun h => DriverK.noConfusion (Sum.inr.inj h))

def evalTrans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    (h₁ : EvalsTo f a (some b)) (h₂ : EvalsTo f b c) : EvalsTo f a c :=
  EvalsTo.trans f a b c h₁ h₂

def evalsTo_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    (h1 : f a = some b) (h2 : EvalsTo f b c) : EvalsTo f a c :=
  evalTrans ⟨1, h1⟩ h2

/-- Lifting a single `M.tm.Stmt` execution into `searchTM`. -/
lemma liftStmt_stepAux (q : M.tm.Stmt) (v : M.tm.σ) (ext : Option A × Bool)
    (sub : ∀ k : M.tm.K, List (M.tm.Γ k)) (sIn sInv sCand sTmp : List A) :
    TM2.stepAux (liftStmt M q) (v, ext) (mkStk e invA M sub sIn sInv sCand sTmp) =
      let res := TM2.stepAux q v sub
      ⟨some (res.l.elim (Sum.inr .afterSub) Sum.inl), (res.var, ext),
        mkStk e invA M res.stk sIn sInv sCand sTmp⟩ := by
  induction q generalizing v sub with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact (congrArg (fun stk : ∀ k' : (searchTM e invA M).K, List ((searchTM e invA M).Γ k') =>
        TM2.stepAux (liftStmt M q) (v, ext) stk)
      (update_mkStk_inl e invA M sub sIn sInv sCand sTmp k (f v :: sub k))).trans
      (ih v (Function.update sub k (f v :: sub k)))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact ih (f v (sub k).head?) sub
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mkStk]
    exact (congrArg (fun stk : ∀ k' : (searchTM e invA M).K, List ((searchTM e invA M).Γ k') =>
        TM2.stepAux (liftStmt M q) (f v (sub k).head?, ext) stk)
      (update_mkStk_inl e invA M sub sIn sInv sCand sTmp k (sub k).tail)).trans
      (ih (f v (sub k).head?) (Function.update sub k (sub k).tail))
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) sub
  | branch f q1 q2 ih1 ih2 =>
    simp only [liftStmt, TM2.stepAux]
    cases f v <;> simp [ih1, ih2]
  | goto f =>
    simp [liftStmt, TM2.stepAux]
  | halt =>
    simp [liftStmt, TM2.stepAux]

lemma step_eq_some_of_l_some (c : M.tm.Cfg) (l : M.tm.Λ) (hl : c.l = some l) :
    M.tm.step c = some (TM2.stepAux (M.tm.m l) c.var c.stk) := by
  cases c with
  | mk cl cv cstk => dsimp only at hl; subst hl; rfl

lemma step_eq_none_of_l_none (c : M.tm.Cfg) (hl : c.l = none) :
    M.tm.step c = none := by
  cases c with
  | mk cl cv cstk => dsimp only at hl; subst hl; rfl

/-- Simulating a terminating run of `M.tm` inside `searchTM` ends at `DriverΛ.afterSub`. -/
def sim_sub_aux (t : ℕ) (cfg haltCfg : M.tm.Cfg) (hhalt : haltCfg.l = none)
    (ext : Option A × Bool) (sIn sInv sCand sTmp : List A) :
    ∀ l : M.tm.Λ, cfg.l = some l →
      (flip bind M.tm.step)^[t] (some cfg) = some haltCfg →
      EvalsTo (searchTM e invA M).step
        ⟨some (Sum.inl l), (cfg.var, ext), mkStk e invA M cfg.stk sIn sInv sCand sTmp⟩
        (some ⟨some (Sum.inr .afterSub), (haltCfg.var, ext),
          mkStk e invA M haltCfg.stk sIn sInv sCand sTmp⟩) := by
  induction t generalizing cfg with
  | zero =>
    intro l hl h0
    have hcfg : cfg = haltCfg := Option.some.inj h0
    rw [hcfg, hhalt] at hl
    cases hl
  | succ t ih =>
    intro l hl ht
    rw [Function.iterate_succ_apply] at ht
    let cfg' : M.tm.Cfg := TM2.stepAux (M.tm.m l) cfg.var cfg.stk
    have hstep : M.tm.step cfg = some cfg' := step_eq_some_of_l_some M cfg l hl
    have hbind : flip bind M.tm.step (some cfg) = some cfg' := hstep
    rw [hbind] at ht
    have hcomb_step : (searchTM e invA M).step
        ⟨some (Sum.inl l), (cfg.var, ext), mkStk e invA M cfg.stk sIn sInv sCand sTmp⟩ =
        some ⟨some (cfg'.l.elim (Sum.inr .afterSub) Sum.inl), (cfg'.var, ext),
          mkStk e invA M cfg'.stk sIn sInv sCand sTmp⟩ :=
      congrArg some (liftStmt_stepAux e invA M (M.tm.m l) cfg.var ext cfg.stk sIn sInv sCand sTmp)
    cases hcl' : cfg'.l with
    | none =>
      have hnone : M.tm.step cfg' = none := step_eq_none_of_l_none M cfg' hcl'
      have ht0 : t = 0 := by
        cases t with
        | zero => rfl
        | succ t' =>
          rw [Function.iterate_succ_apply] at ht
          have hb : flip bind M.tm.step (some cfg') = none := hnone
          rw [hb] at ht
          have hiter_none : ∀ k : ℕ, (flip bind M.tm.step)^[k] none = none := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk => rw [Function.iterate_succ_apply', ihk]; rfl
          rw [hiter_none] at ht
          cases ht
      subst ht0
      have hcfg' : cfg' = haltCfg := Option.some.inj ht
      have hstep_final : (searchTM e invA M).step
          ⟨some (Sum.inl l), (cfg.var, ext), mkStk e invA M cfg.stk sIn sInv sCand sTmp⟩ =
          some ⟨some (Sum.inr .afterSub), (haltCfg.var, ext),
            mkStk e invA M haltCfg.stk sIn sInv sCand sTmp⟩ :=
        hcomb_step.trans
          ((congrArg (fun c : M.tm.Cfg =>
            (some ⟨some (c.l.elim (Sum.inr .afterSub) Sum.inl), (c.var, ext),
              mkStk e invA M c.stk sIn sInv sCand sTmp⟩ : Option (searchTM e invA M).Cfg)) hcfg').trans
           (congrArg (fun ol : Option M.tm.Λ =>
            (some ⟨some (ol.elim (Sum.inr .afterSub) Sum.inl), (haltCfg.var, ext),
              mkStk e invA M haltCfg.stk sIn sInv sCand sTmp⟩ : Option (searchTM e invA M).Cfg)) hhalt))
      exact ⟨1, hstep_final⟩
    | some l' =>
      have hrest := ih cfg' l' hcl' ht
      have hstep_next : (searchTM e invA M).step
          ⟨some (Sum.inl l), (cfg.var, ext), mkStk e invA M cfg.stk sIn sInv sCand sTmp⟩ =
          some ⟨some (Sum.inl l'), (cfg'.var, ext),
            mkStk e invA M cfg'.stk sIn sInv sCand sTmp⟩ :=
        hcomb_step.trans
          (congrArg (fun ol : Option M.tm.Λ =>
            (some ⟨some (ol.elim (Sum.inr .afterSub) Sum.inl), (cfg'.var, ext),
              mkStk e invA M cfg'.stk sIn sInv sCand sTmp⟩ : Option (searchTM e invA M).Cfg)) hcl')
      exact evalsTo_step hstep_next hrest

def sim_sub (w : List A) (sIn sInv sCand sTmp : List A) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inl M.tm.main), (M.tm.initialState, none, false),
        mkStk e invA M (inputSub M (w.map M.inputAlphabet.invFun)) sIn sInv sCand sTmp⟩
      (some ⟨some (Sum.inr .afterSub), (M.tm.initialState, none, false),
        mkStk e invA M (haltList M.tm ((encodeBool (test w)).map M.outputAlphabet.invFun)).stk
          sIn sInv sCand sTmp⟩) := by
  have hout := M.outputsFun w
  exact sim_sub_aux e invA M hout.steps
    (initList M.tm (w.map M.inputAlphabet.invFun))
    (haltList M.tm ((encodeBool (test w)).map M.outputAlphabet.invFun))
    rfl (none, false) sIn sInv sCand sTmp M.tm.main rfl hout.evals_in_steps

-- Now the 11 tiny driver loop defs (pure term-mode congrArg, zero slow simp)!
def eval_init (xs acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .init), s, mkStk e invA M (emptySub M) xs acc [] []⟩
      (some ⟨some (Sum.inr .loadInv1), (s.1, none, false),
        mkStk e invA M (emptySub M) [] (xs.reverse.map invA ++ acc) [] []⟩) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (emptySub M) [] acc [] []) (Sum.inr .kIn) [] =
        mkStk e invA M (emptySub M) [] acc [] [] :=
      update_mkStk_kIn e invA M (emptySub M) [] acc [] [] []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .loadInv1), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .init), s, mkStk e invA M (emptySub M) (a :: xs) acc [] []⟩ =
        some ⟨some (Sum.inr .init), (s.1, some a, false),
          mkStk e invA M (emptySub M) xs (invA a :: acc) [] []⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (emptySub M) (a :: xs) acc [] []) (Sum.inr .kIn) xs)
          (Sum.inr .kInv)
          (invA a :: Function.update (mkStk e invA M (emptySub M) (a :: xs) acc [] []) (Sum.inr .kIn) xs (Sum.inr .kInv)) =
          mkStk e invA M (emptySub M) xs (invA a :: acc) [] [] :=
        pop_push_eq e invA M
          (update_mkStk_kIn e invA M (emptySub M) (a :: xs) acc [] [] xs)
          (update_mkStk_kInv e invA M (emptySub M) xs acc [] [] (invA a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .init), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (invA a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrest

def eval_loadInv1 (xs u acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .loadInv1), s, mkStk e invA M (emptySub M) [] xs u acc⟩
      (some ⟨some (Sum.inr .loadInv2), (s.1, none, false),
        mkStk e invA M (emptySub M) [] [] u (xs.reverse ++ acc)⟩) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (emptySub M) [] [] u acc) (Sum.inr .kInv) [] =
        mkStk e invA M (emptySub M) [] [] u acc :=
      update_mkStk_kInv e invA M (emptySub M) [] [] u acc []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .loadInv2), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .loadInv1), s, mkStk e invA M (emptySub M) [] (a :: xs) u acc⟩ =
        some ⟨some (Sum.inr .loadInv1), (s.1, some a, false),
          mkStk e invA M (emptySub M) [] xs u (a :: acc)⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (emptySub M) [] (a :: xs) u acc) (Sum.inr .kInv) xs)
          (Sum.inr .kTmp)
          (a :: Function.update (mkStk e invA M (emptySub M) [] (a :: xs) u acc) (Sum.inr .kInv) xs (Sum.inr .kTmp)) =
          mkStk e invA M (emptySub M) [] xs u (a :: acc) :=
        pop_push_eq e invA M
          (update_mkStk_kInv e invA M (emptySub M) [] (a :: xs) u acc xs)
          (update_mkStk_kTmp e invA M (emptySub M) [] xs u acc (a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .loadInv1), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

def eval_loadInv2 (xs acc u : List A) (w0 : List (M.tm.Γ M.tm.k₀)) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .loadInv2), s, mkStk e invA M (inputSub M w0) [] acc u xs⟩
      (some ⟨some (Sum.inr .loadCand1), (s.1, none, false),
        mkStk e invA M (inputSub M (xs.reverse.map M.inputAlphabet.invFun ++ w0))
          [] (xs.reverse ++ acc) u []⟩) := by
  induction xs generalizing acc w0 s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (inputSub M w0) [] acc u []) (Sum.inr .kTmp) [] =
        mkStk e invA M (inputSub M w0) [] acc u [] :=
      update_mkStk_kTmp e invA M (inputSub M w0) [] acc u [] []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .loadCand1), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .loadInv2), s, mkStk e invA M (inputSub M w0) [] acc u (a :: xs)⟩ =
        some ⟨some (Sum.inr .loadInv2), (s.1, some a, false),
          mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] (a :: acc) u xs⟩ := by
      have hk0 : inputSub M w0 M.tm.k₀ = w0 := by simp [inputSub, initList]
      have h3 : Function.update (mkStk e invA M (inputSub M w0) [] (a :: acc) u xs) (Sum.inl M.tm.k₀)
          (M.inputAlphabet.invFun a :: mkStk e invA M (inputSub M w0) [] (a :: acc) u xs (Sum.inl M.tm.k₀)) =
          mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] (a :: acc) u xs := by
        have h3a : Function.update (mkStk e invA M (inputSub M w0) [] (a :: acc) u xs) (Sum.inl M.tm.k₀)
            (M.inputAlphabet.invFun a :: w0) =
            mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] (a :: acc) u xs :=
          (update_mkStk_inl e invA M (inputSub M w0) [] (a :: acc) u xs M.tm.k₀ (M.inputAlphabet.invFun a :: w0)).trans
            (congrArg (fun sub => mkStk e invA M sub [] (a :: acc) u xs) (update_inputSub M w0 (M.inputAlphabet.invFun a)))
        exact (congrArg (fun l => Function.update (mkStk e invA M (inputSub M w0) [] (a :: acc) u xs) (Sum.inl M.tm.k₀)
          (M.inputAlphabet.invFun a :: l)) hk0).trans h3a
      have hstk :
          Function.update
            (Function.update
              (Function.update (mkStk e invA M (inputSub M w0) [] acc u (a :: xs)) (Sum.inr .kTmp) xs)
              (Sum.inr .kInv)
              (a :: Function.update (mkStk e invA M (inputSub M w0) [] acc u (a :: xs)) (Sum.inr .kTmp) xs (Sum.inr .kInv)))
            (Sum.inl M.tm.k₀)
            (M.inputAlphabet.invFun a ::
              Function.update
                (Function.update (mkStk e invA M (inputSub M w0) [] acc u (a :: xs)) (Sum.inr .kTmp) xs)
                (Sum.inr .kInv)
                (a :: Function.update (mkStk e invA M (inputSub M w0) [] acc u (a :: xs)) (Sum.inr .kTmp) xs (Sum.inr .kInv))
                (Sum.inl M.tm.k₀)) =
          mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] (a :: acc) u xs :=
        pop_push_push_eq e invA M
          (update_mkStk_kTmp e invA M (inputSub M w0) [] acc u (a :: xs) xs)
          (update_mkStk_kInv e invA M (inputSub M w0) [] acc u xs (a :: acc))
          h3
      exact congrArg (fun stk => (some ⟨some (Sum.inr .loadInv2), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (M.inputAlphabet.invFun a :: w0) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrest

def eval_loadCand1 (vInv xs acc : List A) (w0 : List (M.tm.Γ M.tm.k₀)) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .loadCand1), s, mkStk e invA M (inputSub M w0) [] vInv xs acc⟩
      (some ⟨some (Sum.inr .loadCand2), (s.1, none, false),
        mkStk e invA M (inputSub M w0) [] vInv [] (xs.reverse ++ acc)⟩) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (inputSub M w0) [] vInv [] acc) (Sum.inr .kCand) [] =
        mkStk e invA M (inputSub M w0) [] vInv [] acc :=
      update_mkStk_kCand e invA M (inputSub M w0) [] vInv [] acc []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .loadCand2), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .loadCand1), s, mkStk e invA M (inputSub M w0) [] vInv (a :: xs) acc⟩ =
        some ⟨some (Sum.inr .loadCand1), (s.1, some a, false),
          mkStk e invA M (inputSub M w0) [] vInv xs (a :: acc)⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (inputSub M w0) [] vInv (a :: xs) acc) (Sum.inr .kCand) xs)
          (Sum.inr .kTmp)
          (a :: Function.update (mkStk e invA M (inputSub M w0) [] vInv (a :: xs) acc) (Sum.inr .kCand) xs (Sum.inr .kTmp)) =
          mkStk e invA M (inputSub M w0) [] vInv xs (a :: acc) :=
        pop_push_eq e invA M
          (update_mkStk_kCand e invA M (inputSub M w0) [] vInv (a :: xs) acc xs)
          (update_mkStk_kTmp e invA M (inputSub M w0) [] vInv xs acc (a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .loadCand1), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

def eval_loadCand2 (vInv xs acc : List A) (w0 : List (M.tm.Γ M.tm.k₀)) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .loadCand2), s, mkStk e invA M (inputSub M w0) [] vInv acc xs⟩
      (some ⟨some (Sum.inl M.tm.main), (M.tm.initialState, none, false),
        mkStk e invA M (inputSub M (xs.reverse.map M.inputAlphabet.invFun ++ w0))
          [] vInv (xs.reverse ++ acc) []⟩) := by
  induction xs generalizing acc w0 s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (inputSub M w0) [] vInv acc []) (Sum.inr .kTmp) [] =
        mkStk e invA M (inputSub M w0) [] vInv acc [] :=
      update_mkStk_kTmp e invA M (inputSub M w0) [] vInv acc [] []
    exact congrArg (fun stk => (some ⟨some (Sum.inl M.tm.main), (M.tm.initialState, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .loadCand2), s, mkStk e invA M (inputSub M w0) [] vInv acc (a :: xs)⟩ =
        some ⟨some (Sum.inr .loadCand2), (s.1, some a, false),
          mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] vInv (a :: acc) xs⟩ := by
      have hk0 : inputSub M w0 M.tm.k₀ = w0 := by simp [inputSub, initList]
      have h3 : Function.update (mkStk e invA M (inputSub M w0) [] vInv (a :: acc) xs) (Sum.inl M.tm.k₀)
          (M.inputAlphabet.invFun a :: mkStk e invA M (inputSub M w0) [] vInv (a :: acc) xs (Sum.inl M.tm.k₀)) =
          mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] vInv (a :: acc) xs := by
        have h3a : Function.update (mkStk e invA M (inputSub M w0) [] vInv (a :: acc) xs) (Sum.inl M.tm.k₀)
            (M.inputAlphabet.invFun a :: w0) =
            mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] vInv (a :: acc) xs :=
          (update_mkStk_inl e invA M (inputSub M w0) [] vInv (a :: acc) xs M.tm.k₀ (M.inputAlphabet.invFun a :: w0)).trans
            (congrArg (fun sub => mkStk e invA M sub [] vInv (a :: acc) xs) (update_inputSub M w0 (M.inputAlphabet.invFun a)))
        exact (congrArg (fun l => Function.update (mkStk e invA M (inputSub M w0) [] vInv (a :: acc) xs) (Sum.inl M.tm.k₀)
          (M.inputAlphabet.invFun a :: l)) hk0).trans h3a
      have hstk :
          Function.update
            (Function.update
              (Function.update (mkStk e invA M (inputSub M w0) [] vInv acc (a :: xs)) (Sum.inr .kTmp) xs)
              (Sum.inr .kCand)
              (a :: Function.update (mkStk e invA M (inputSub M w0) [] vInv acc (a :: xs)) (Sum.inr .kTmp) xs (Sum.inr .kCand)))
            (Sum.inl M.tm.k₀)
            (M.inputAlphabet.invFun a ::
              Function.update
                (Function.update (mkStk e invA M (inputSub M w0) [] vInv acc (a :: xs)) (Sum.inr .kTmp) xs)
                (Sum.inr .kCand)
                (a :: Function.update (mkStk e invA M (inputSub M w0) [] vInv acc (a :: xs)) (Sum.inr .kTmp) xs (Sum.inr .kCand))
                (Sum.inl M.tm.k₀)) =
          mkStk e invA M (inputSub M (M.inputAlphabet.invFun a :: w0)) [] vInv (a :: acc) xs :=
        pop_push_push_eq e invA M
          (update_mkStk_kTmp e invA M (inputSub M w0) [] vInv acc (a :: xs) xs)
          (update_mkStk_kCand e invA M (inputSub M w0) [] vInv acc xs (a :: acc))
          h3
      exact congrArg (fun stk => (some ⟨some (Sum.inr .loadCand2), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (M.inputAlphabet.invFun a :: w0) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrest

def eval_inc1 (vInv xs acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .inc1), s, mkStk e invA M (emptySub M) [] vInv xs acc⟩
      (some ⟨some (Sum.inr .incCarry), (s.1, none, false),
        mkStk e invA M (emptySub M) [] vInv [] (xs.reverse ++ acc)⟩) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (emptySub M) [] vInv [] acc) (Sum.inr .kCand) [] =
        mkStk e invA M (emptySub M) [] vInv [] acc :=
      update_mkStk_kCand e invA M (emptySub M) [] vInv [] acc []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .incCarry), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .inc1), s, mkStk e invA M (emptySub M) [] vInv (a :: xs) acc⟩ =
        some ⟨some (Sum.inr .inc1), (s.1, some a, false),
          mkStk e invA M (emptySub M) [] vInv xs (a :: acc)⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (emptySub M) [] vInv (a :: xs) acc) (Sum.inr .kCand) xs)
          (Sum.inr .kTmp)
          (a :: Function.update (mkStk e invA M (emptySub M) [] vInv (a :: xs) acc) (Sum.inr .kCand) xs (Sum.inr .kTmp)) =
          mkStk e invA M (emptySub M) [] vInv xs (a :: acc) :=
        pop_push_eq e invA M
          (update_mkStk_kCand e invA M (emptySub M) [] vInv (a :: xs) acc xs)
          (update_mkStk_kTmp e invA M (emptySub M) [] vInv xs acc (a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .inc1), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

def eval_incDone (vInv xs acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .incDone), s, mkStk e invA M (emptySub M) [] vInv acc xs⟩
      (some ⟨some (Sum.inr .loadInv1), (s.1, none, false),
        mkStk e invA M (emptySub M) [] vInv (xs.reverse ++ acc) []⟩) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (emptySub M) [] vInv acc []) (Sum.inr .kTmp) [] =
        mkStk e invA M (emptySub M) [] vInv acc [] :=
      update_mkStk_kTmp e invA M (emptySub M) [] vInv acc [] []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .loadInv1), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .incDone), s, mkStk e invA M (emptySub M) [] vInv acc (a :: xs)⟩ =
        some ⟨some (Sum.inr .incDone), (s.1, some a, false),
          mkStk e invA M (emptySub M) [] vInv (a :: acc) xs⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (emptySub M) [] vInv acc (a :: xs)) (Sum.inr .kTmp) xs)
          (Sum.inr .kCand)
          (a :: Function.update (mkStk e invA M (emptySub M) [] vInv acc (a :: xs)) (Sum.inr .kTmp) xs (Sum.inr .kCand)) =
          mkStk e invA M (emptySub M) [] vInv (a :: acc) xs :=
        pop_push_eq e invA M
          (update_mkStk_kTmp e invA M (emptySub M) [] vInv acc (a :: xs) xs)
          (update_mkStk_kCand e invA M (emptySub M) [] vInv acc xs (a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .incDone), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

def eval_incCarry (vInv rev acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .incCarry), s, mkStk e invA M (emptySub M) [] vInv acc rev⟩
      (some ⟨some (Sum.inr .loadInv1), (s.1, none, false),
        mkStk e invA M (emptySub M) [] vInv
          ((nextWordAux (rev.map e) (acc.map e)).map e.symm) []⟩) := by
  induction rev generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hacc : (nextWordAux ([].map e) (acc.map e)).map e.symm = e.symm 0 :: acc := by
      simp [nextWordAux]
    rw [hacc]
    have hstk : Function.update
        (Function.update (mkStk e invA M (emptySub M) [] vInv acc []) (Sum.inr .kTmp) [])
        (Sum.inr .kCand)
        (e.symm 0 :: Function.update (mkStk e invA M (emptySub M) [] vInv acc []) (Sum.inr .kTmp) [] (Sum.inr .kCand)) =
        mkStk e invA M (emptySub M) [] vInv (e.symm 0 :: acc) [] :=
      pop_push_eq e invA M
        (update_mkStk_kTmp e invA M (emptySub M) [] vInv acc [] [])
        (update_mkStk_kCand e invA M (emptySub M) [] vInv acc [] (e.symm 0 :: acc))
    exact congrArg (fun stk => (some ⟨some (Sum.inr .loadInv1), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a rest ih =>
    by_cases hlt : (e a).val + 1 < n + 1
    · have hstep : (searchTM e invA M).step
          ⟨some (Sum.inr .incCarry), s, mkStk e invA M (emptySub M) [] vInv acc (a :: rest)⟩ =
          some ⟨some (Sum.inr .incDone), (s.1, some a, false),
            mkStk e invA M (emptySub M) [] vInv (e.symm ⟨(e a).val + 1, hlt⟩ :: acc) rest⟩ := by
        let b : Bool := decide ((e a).val + 1 < n + 1)
        have hb : b = true := decide_eq_true hlt
        let nextSym : A := if h : (e a).val + 1 < n + 1 then e.symm ⟨(e a).val + 1, h⟩ else e.symm 0
        have hsym : nextSym = e.symm ⟨(e a).val + 1, hlt⟩ := dif_pos hlt
        let F (cond : Bool) (sym : A) (stk' : ∀ k : (searchTM e invA M).K, List ((searchTM e invA M).Γ k)) :
            Option (searchTM e invA M).Cfg :=
          some (bif cond then
            ⟨some (Sum.inr .incDone), (s.1, some a, false),
              Function.update stk' (Sum.inr .kCand) (sym :: stk' (Sum.inr .kCand))⟩
          else
            ⟨some (Sum.inr .incCarry), (s.1, some a, false),
              Function.update stk' (Sum.inr .kCand) (e.symm 0 :: stk' (Sum.inr .kCand))⟩)
        have hstk0 : Function.update (mkStk e invA M (emptySub M) [] vInv acc (a :: rest)) (Sum.inr .kTmp) rest =
            mkStk e invA M (emptySub M) [] vInv acc rest :=
          update_mkStk_kTmp e invA M (emptySub M) [] vInv acc (a :: rest) rest
        have h1 : F b nextSym
            (Function.update (mkStk e invA M (emptySub M) [] vInv acc (a :: rest)) (Sum.inr .kTmp) rest) =
            F true (e.symm ⟨(e a).val + 1, hlt⟩) (mkStk e invA M (emptySub M) [] vInv acc rest) :=
          ((congrArg (fun c => F c nextSym _) hb).trans (congrArg (fun y => F true y _) hsym)).trans
            (congrArg (F true (e.symm ⟨(e a).val + 1, hlt⟩)) hstk0)
        have h2 : F true (e.symm ⟨(e a).val + 1, hlt⟩) (mkStk e invA M (emptySub M) [] vInv acc rest) =
            some ⟨some (Sum.inr .incDone), (s.1, some a, false),
              mkStk e invA M (emptySub M) [] vInv (e.symm ⟨(e a).val + 1, hlt⟩ :: acc) rest⟩ := by
          exact congrArg (fun stk => (some ⟨some (Sum.inr .incDone), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg))
            (update_mkStk_kCand e invA M (emptySub M) [] vInv acc rest (e.symm ⟨(e a).val + 1, hlt⟩ :: acc))
        exact h1.trans h2
      have hrest := eval_incDone e invA M vInv rest (e.symm ⟨(e a).val + 1, hlt⟩ :: acc) (s.1, some a, false)
      refine evalsTo_step hstep ?_
      simpa [nextWordAux, hlt, List.map_reverse] using hrest
    · have hstep : (searchTM e invA M).step
          ⟨some (Sum.inr .incCarry), s, mkStk e invA M (emptySub M) [] vInv acc (a :: rest)⟩ =
          some ⟨some (Sum.inr .incCarry), (s.1, some a, false),
            mkStk e invA M (emptySub M) [] vInv (e.symm 0 :: acc) rest⟩ := by
        let b : Bool := decide ((e a).val + 1 < n + 1)
        have hb : b = false := decide_eq_false hlt
        let nextSym : A := if h : (e a).val + 1 < n + 1 then e.symm ⟨(e a).val + 1, h⟩ else e.symm 0
        let F (cond : Bool) (stk' : ∀ k : (searchTM e invA M).K, List ((searchTM e invA M).Γ k)) :
            Option (searchTM e invA M).Cfg :=
          some (bif cond then
            ⟨some (Sum.inr .incDone), (s.1, some a, false),
              Function.update stk' (Sum.inr .kCand) (nextSym :: stk' (Sum.inr .kCand))⟩
          else
            ⟨some (Sum.inr .incCarry), (s.1, some a, false),
              Function.update stk' (Sum.inr .kCand) (e.symm 0 :: stk' (Sum.inr .kCand))⟩)
        have hstk0 : Function.update (mkStk e invA M (emptySub M) [] vInv acc (a :: rest)) (Sum.inr .kTmp) rest =
            mkStk e invA M (emptySub M) [] vInv acc rest :=
          update_mkStk_kTmp e invA M (emptySub M) [] vInv acc (a :: rest) rest
        have h1 : F b
            (Function.update (mkStk e invA M (emptySub M) [] vInv acc (a :: rest)) (Sum.inr .kTmp) rest) =
            F false (mkStk e invA M (emptySub M) [] vInv acc rest) :=
          congrArg₂ F hb hstk0
        have h2 : F false (mkStk e invA M (emptySub M) [] vInv acc rest) =
            some ⟨some (Sum.inr .incCarry), (s.1, some a, false),
              mkStk e invA M (emptySub M) [] vInv (e.symm 0 :: acc) rest⟩ := by
          exact congrArg (fun stk => (some ⟨some (Sum.inr .incCarry), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg))
            (update_mkStk_kCand e invA M (emptySub M) [] vInv acc rest (e.symm 0 :: acc))
        exact h1.trans h2
      have hrest := ih (e.symm 0 :: acc) (s.1, some a, false)
      refine evalsTo_step hstep ?_
      simpa [nextWordAux, hlt] using hrest

def eval_cleanup (xs u : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .cleanup), s, mkStk e invA M (emptySub M) [] xs u []⟩
      (some ⟨some (Sum.inr .copyOut1), (s.1, none, false),
        mkStk e invA M (emptySub M) [] [] u []⟩) := by
  induction xs generalizing s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (emptySub M) [] [] u []) (Sum.inr .kInv) [] =
        mkStk e invA M (emptySub M) [] [] u [] :=
      update_mkStk_kInv e invA M (emptySub M) [] [] u [] []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .copyOut1), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .cleanup), s, mkStk e invA M (emptySub M) [] (a :: xs) u []⟩ =
        some ⟨some (Sum.inr .cleanup), (s.1, some a, false),
          mkStk e invA M (emptySub M) [] xs u []⟩ := by
      have hstk : Function.update (mkStk e invA M (emptySub M) [] (a :: xs) u []) (Sum.inr .kInv) xs =
          mkStk e invA M (emptySub M) [] xs u [] :=
        update_mkStk_kInv e invA M (emptySub M) [] (a :: xs) u [] xs
      exact congrArg (fun stk => (some ⟨some (Sum.inr .cleanup), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    exact evalsTo_step hstep (ih (s.1, some a, false))

def eval_copyOut1 (xs acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .copyOut1), s, mkStk e invA M (emptySub M) [] [] xs acc⟩
      (some ⟨some (Sum.inr .copyOut2), (s.1, none, false),
        mkStk e invA M (emptySub M) [] [] [] (xs.reverse ++ acc)⟩) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    have hstk : Function.update (mkStk e invA M (emptySub M) [] [] [] acc) (Sum.inr .kCand) [] =
        mkStk e invA M (emptySub M) [] [] [] acc :=
      update_mkStk_kCand e invA M (emptySub M) [] [] [] acc []
    exact congrArg (fun stk => (some ⟨some (Sum.inr .copyOut2), (s.1, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .copyOut1), s, mkStk e invA M (emptySub M) [] [] (a :: xs) acc⟩ =
        some ⟨some (Sum.inr .copyOut1), (s.1, some a, false),
          mkStk e invA M (emptySub M) [] [] xs (a :: acc)⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (emptySub M) [] [] (a :: xs) acc) (Sum.inr .kCand) xs)
          (Sum.inr .kTmp)
          (a :: Function.update (mkStk e invA M (emptySub M) [] [] (a :: xs) acc) (Sum.inr .kCand) xs (Sum.inr .kTmp)) =
          mkStk e invA M (emptySub M) [] [] xs (a :: acc) :=
        pop_push_eq e invA M
          (update_mkStk_kCand e invA M (emptySub M) [] [] (a :: xs) acc xs)
          (update_mkStk_kTmp e invA M (emptySub M) [] [] xs acc (a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .copyOut1), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

def eval_copyOut2 (xs acc : List A) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .copyOut2), s, mkStk e invA M (emptySub M) acc [] [] xs⟩
      (some (haltList (searchTM e invA M) (xs.reverse ++ acc))) := by
  induction xs generalizing acc s with
  | nil =>
    refine ⟨1, ?_⟩
    rw [List.reverse_nil, List.nil_append, haltList_searchTM]
    have hstk : Function.update (mkStk e invA M (emptySub M) acc [] [] []) (Sum.inr .kTmp) [] =
        mkStk e invA M (emptySub M) acc [] [] [] :=
      update_mkStk_kTmp e invA M (emptySub M) acc [] [] [] []
    exact congrArg (fun stk => (some ⟨none, (M.tm.initialState, none, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
  | cons a xs ih =>
    have hstep : (searchTM e invA M).step
        ⟨some (Sum.inr .copyOut2), s, mkStk e invA M (emptySub M) acc [] [] (a :: xs)⟩ =
        some ⟨some (Sum.inr .copyOut2), (s.1, some a, false),
          mkStk e invA M (emptySub M) (a :: acc) [] [] xs⟩ := by
      have hstk : Function.update
          (Function.update (mkStk e invA M (emptySub M) acc [] [] (a :: xs)) (Sum.inr .kTmp) xs)
          (Sum.inr .kIn)
          (a :: Function.update (mkStk e invA M (emptySub M) acc [] [] (a :: xs)) (Sum.inr .kTmp) xs (Sum.inr .kIn)) =
          mkStk e invA M (emptySub M) (a :: acc) [] [] xs :=
        pop_push_eq e invA M
          (update_mkStk_kTmp e invA M (emptySub M) acc [] [] (a :: xs) xs)
          (update_mkStk_kIn e invA M (emptySub M) acc [] [] xs (a :: acc))
      exact congrArg (fun stk => (some ⟨some (Sum.inr .copyOut2), (s.1, some a, false), stk⟩ : Option (searchTM e invA M).Cfg)) hstk
    have hrest := ih (a :: acc) (s.1, some a, false)
    refine evalsTo_step hstep ?_
    simpa [List.reverse_cons, List.append_assoc] using hrest

/-- One iteration of the search loop starting at `loadInv1` with candidate `u`. -/
lemma step_afterSub (S : ∀ k, List (M.tm.Γ k)) (b : Bool) (vInv u : List A)
    (hk1 : S M.tm.k₁ = [M.outputAlphabet.invFun b])
    (hupd : Function.update S M.tm.k₁ [] = emptySub M) :
    (searchTM e invA M).step
      ⟨some (Sum.inr .afterSub), (M.tm.initialState, none, false),
        mkStk e invA M S [] vInv u []⟩ =
      some ⟨some (Sum.inr (if b then .cleanup else .inc1)), (M.tm.initialState, none, b),
        mkStk e invA M (emptySub M) [] vInv u []⟩ := by
  have hstk : mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁) =
      ([M.outputAlphabet.invFun b] : List (combinedΓ M (Sum.inl M.tm.k₁))) := hk1
  have h1 : TM2.stepAux (driverProg e invA M .afterSub) (M.tm.initialState, none, false)
      (mkStk e invA M S [] vInv u []) =
      (let v := (Option.map (M.outputAlphabet : combinedΓ M (Sum.inl M.tm.k₁) → Bool)
          (mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁)).head?).getD false
       let stk' := Function.update (mkStk e invA M S [] vInv u []) (Sum.inl M.tm.k₁)
          (mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁)).tail
       bif v then ⟨some (Sum.inr .cleanup), (M.tm.initialState, none, v), stk'⟩
       else ⟨some (Sum.inr .inc1), (M.tm.initialState, none, v), stk'⟩) := rfl
  have hv : (Option.map (M.outputAlphabet : combinedΓ M (Sum.inl M.tm.k₁) → Bool)
      (([M.outputAlphabet.invFun b] : List (combinedΓ M (Sum.inl M.tm.k₁))).head?)).getD false = b :=
    M.outputAlphabet.right_inv b
  have hstk_upd : Function.update (mkStk e invA M S [] vInv u []) (Sum.inl M.tm.k₁)
      ([] : List ((searchTM e invA M).Γ (Sum.inl M.tm.k₁))) =
      mkStk e invA M (emptySub M) [] vInv u [] :=
    (update_mkStk_inl e invA M S [] vInv u [] M.tm.k₁ []).trans
      (congrArg (fun sub => mkStk e invA M sub [] vInv u []) hupd)
  have hv' : (Option.map (M.outputAlphabet : combinedΓ M (Sum.inl M.tm.k₁) → Bool)
      (mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁)).head?).getD false = b :=
    (congrArg (fun l => (Option.map (M.outputAlphabet : combinedΓ M (Sum.inl M.tm.k₁) → Bool) l.head?).getD false) hstk).trans hv
  have hstk' : Function.update (mkStk e invA M S [] vInv u []) (Sum.inl M.tm.k₁)
      (mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁)).tail =
      mkStk e invA M (emptySub M) [] vInv u [] :=
    (congrArg (fun l : List ((searchTM e invA M).Γ (Sum.inl M.tm.k₁)) =>
      Function.update (mkStk e invA M S [] vInv u []) (Sum.inl M.tm.k₁) l.tail) hstk).trans hstk_upd
  let F (v : Bool) (stk' : ∀ k : (searchTM e invA M).K, List ((searchTM e invA M).Γ k)) : (searchTM e invA M).Cfg :=
    bif v then ⟨some (Sum.inr .cleanup), (M.tm.initialState, none, v), stk'⟩
    else ⟨some (Sum.inr .inc1), (M.tm.initialState, none, v), stk'⟩
  have h2 : F
      ((Option.map (M.outputAlphabet : combinedΓ M (Sum.inl M.tm.k₁) → Bool)
          (mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁)).head?).getD false)
      (Function.update (mkStk e invA M S [] vInv u []) (Sum.inl M.tm.k₁)
          (mkStk e invA M S [] vInv u [] (Sum.inl M.tm.k₁)).tail) =
      F b (mkStk e invA M (emptySub M) [] vInv u []) :=
    congrArg₂ F hv' hstk'
  have h3 : F b (mkStk e invA M (emptySub M) [] vInv u []) =
      ⟨some (Sum.inr (if b then .cleanup else .inc1)), (M.tm.initialState, none, b),
        mkStk e invA M (emptySub M) [] vInv u []⟩ := by
    cases b <;> rfl
  exact congrArg some (h1.trans (h2.trans h3))

def eval_round_true (vInv u : List A) (ht : test (u ++ vInv) = true) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .loadInv1), s, mkStk e invA M (emptySub M) [] vInv u []⟩
      (some (haltList (searchTM e invA M) u)) := by
  have h1 := eval_loadInv1 e invA M vInv u [] s
  rw [List.append_nil] at h1
  have h2 := eval_loadInv2 e invA M vInv.reverse [] u [] (s.1, none, false)
  rw [inputSub_nil, List.reverse_reverse, List.append_nil, List.append_nil] at h2
  have h3 := eval_loadCand1 e invA M vInv u [] (vInv.map M.inputAlphabet.invFun) (s.1, none, false)
  rw [List.append_nil] at h3
  have h4 := eval_loadCand2 e invA M vInv u.reverse [] (vInv.map M.inputAlphabet.invFun) (s.1, none, false)
  rw [List.reverse_reverse, List.append_nil, ← List.map_append] at h4
  have h5 := sim_sub e invA M (u ++ vInv) [] vInv u []
  have hpop : (searchTM e invA M).step
      ⟨some (Sum.inr .afterSub), (M.tm.initialState, none, false),
        mkStk e invA M (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk
          [] vInv u []⟩ =
      some ⟨some (Sum.inr .cleanup), (M.tm.initialState, none, true),
        mkStk e invA M (emptySub M) [] vInv u []⟩ := by
    have hk1 : (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk M.tm.k₁ =
        [M.outputAlphabet.invFun true] := by
      simp [haltList, ht, encodeBool]
    have hupd : Function.update
        (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk M.tm.k₁ [] =
        emptySub M := by
      funext k
      dsimp [Function.update, haltList, emptySub]
      split_ifs with h
      · subst h; rfl
      · rfl
    exact step_afterSub e invA M
      (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk
      true vInv u hk1 hupd
  have h6 := eval_cleanup e invA M vInv u (M.tm.initialState, none, true)
  have h7 := eval_copyOut1 e invA M u [] (M.tm.initialState, none, false)
  rw [List.append_nil] at h7
  have h8 := eval_copyOut2 e invA M u.reverse [] (M.tm.initialState, none, false)
  rw [List.reverse_reverse, List.append_nil] at h8
  exact evalTrans h1 (evalTrans h2 (evalTrans h3 (evalTrans h4
    (evalTrans h5 (evalsTo_step hpop (evalTrans h6 (evalTrans h7 h8)))))))

def nextA (u : List A) : List A :=
  (nextWord (u.map e)).map e.symm

def eval_round_false (vInv u : List A) (hf : test (u ++ vInv) = false) (s : M.tm.σ × Option A × Bool) :
    EvalsTo (searchTM e invA M).step
      ⟨some (Sum.inr .loadInv1), s, mkStk e invA M (emptySub M) [] vInv u []⟩
      (some ⟨some (Sum.inr .loadInv1), (M.tm.initialState, none, false),
        mkStk e invA M (emptySub M) [] vInv (nextA e u) []⟩) := by
  have h1 := eval_loadInv1 e invA M vInv u [] s
  rw [List.append_nil] at h1
  have h2 := eval_loadInv2 e invA M vInv.reverse [] u [] (s.1, none, false)
  rw [inputSub_nil, List.reverse_reverse, List.append_nil, List.append_nil] at h2
  have h3 := eval_loadCand1 e invA M vInv u [] (vInv.map M.inputAlphabet.invFun) (s.1, none, false)
  rw [List.append_nil] at h3
  have h4 := eval_loadCand2 e invA M vInv u.reverse [] (vInv.map M.inputAlphabet.invFun) (s.1, none, false)
  rw [List.reverse_reverse, List.append_nil, ← List.map_append] at h4
  have h5 := sim_sub e invA M (u ++ vInv) [] vInv u []
  have hpop : (searchTM e invA M).step
      ⟨some (Sum.inr .afterSub), (M.tm.initialState, none, false),
        mkStk e invA M (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk
          [] vInv u []⟩ =
      some ⟨some (Sum.inr .inc1), (M.tm.initialState, none, false),
        mkStk e invA M (emptySub M) [] vInv u []⟩ := by
    have hk1 : (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk M.tm.k₁ =
        [M.outputAlphabet.invFun false] := by
      simp [haltList, hf, encodeBool]
    have hupd : Function.update
        (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk M.tm.k₁ [] =
        emptySub M := by
      funext k
      dsimp [Function.update, haltList, emptySub]
      split_ifs with h
      · subst h; rfl
      · rfl
    exact step_afterSub e invA M
      (haltList M.tm ((encodeBool (test (u ++ vInv))).map M.outputAlphabet.invFun)).stk
      false vInv u hk1 hupd
  have h6 := eval_inc1 e invA M vInv u [] (M.tm.initialState, none, false)
  rw [List.append_nil] at h6
  have h7 := eval_incCarry e invA M vInv u.reverse [] (M.tm.initialState, none, false)
  have hnext : (nextWordAux (u.reverse.map e) ([].map e)).map e.symm = nextA e u := by
    simp [nextA, nextWord, List.map_reverse]
  rw [hnext] at h7
  exact evalTrans h1 (evalTrans h2 (evalTrans h3 (evalTrans h4
    (evalTrans h5 (evalsTo_step hpop (evalTrans h6 h7))))))

def eval_search_loop (vInv : List A) :
    ∀ (d j : ℕ) (s : M.tm.σ × Option A × Bool),
      test ((nextA e)^[j + d] [] ++ vInv) = true →
      (∀ i < d, test ((nextA e)^[j + i] [] ++ vInv) = false) →
      EvalsTo (searchTM e invA M).step
        ⟨some (Sum.inr .loadInv1), s, mkStk e invA M (emptySub M) [] vInv ((nextA e)^[j] []) []⟩
        (some (haltList (searchTM e invA M) ((nextA e)^[j + d] []))) := by
  intro d
  induction d with
  | zero =>
    intro j s ht _
    simpa using eval_round_true e invA M vInv ((nextA e)^[j] []) ht s
  | succ d ih =>
    intro j s ht hf
    have h0 : test ((nextA e)^[j] [] ++ vInv) = false := by
      simpa using hf 0 (Nat.succ_pos d)
    have hstep := eval_round_false e invA M vInv ((nextA e)^[j] []) h0 s
    have hiter : nextA e ((nextA e)^[j] []) = (nextA e)^[j + 1] [] :=
      (Function.iterate_succ_apply' (nextA e) j []).symm
    rw [hiter] at hstep
    have ht' : test ((nextA e)^[(j + 1) + d] [] ++ vInv) = true := by
      rw [show (j + 1) + d = j + (d + 1) by omega]; exact ht
    have hf' : ∀ i < d, test ((nextA e)^[(j + 1) + i] [] ++ vInv) = false := by
      intro i hi
      rw [show (j + 1) + i = j + (i + 1) by omega]
      exact hf (i + 1) (by omega)
    have hrest := ih (j + 1) (M.tm.initialState, none, false) ht' hf'
    rw [show (j + 1) + d = j + (d + 1) by omega] at hrest
    exact evalTrans hstep hrest

end Machine

lemma prod_reverse_map_flip {A G : Type*} [Group G] (letter : A → G) (flip : A → A)
    (hflip : ∀ a, letter (flip a) = (letter a)⁻¹) (v : List A) :
    ((v.reverse.map flip).map letter).prod = ((v.map letter).prod)⁻¹ := by
  induction v with
  | nil => simp
  | cons a vs ih =>
    rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]
    simp [hflip a]

def searchTM_outputs {A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (e : A ≃ Fin (n + 1)) (invA : A → A) {test : List A → Bool}
    (M : Turing.TM2Computable id Computability.encodeBool test)
    (v out : List A)
    (h : StateTransition.EvalsTo (searchTM e invA M).step
      (Turing.initList (searchTM e invA M) v)
      (some (Turing.haltList (searchTM e invA M) out))) :
    Turing.TM2Outputs (searchTM e invA M)
      ((id v).map (Equiv.refl A : (searchTM e invA M).Γ (searchTM e invA M).k₀ ≃ A).invFun)
      (some ((id out).map (Equiv.refl A : (searchTM e invA M).Γ (searchTM e invA M).k₁ ≃ A).invFun)) := by
  have h1 : ∀ l : List A,
      l.map (Equiv.refl A : (searchTM e invA M).Γ (searchTM e invA M).k₀ ≃ A).invFun = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih
  have h2 : ∀ l : List A,
      l.map (Equiv.refl A : (searchTM e invA M).Γ (searchTM e invA M).k₁ ≃ A).invFun = l := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih
  have h' : Turing.TM2Outputs (searchTM e invA M) v (some out) := h
  exact (h1 v).symm ▸ (h2 out).symm ▸ h'

end MO255318H4

theorem OMA.solution : OMA.R_mo_255318_R1.H4 := by
  classical
  intro A G _ _ letter flip hflip test ⟨M⟩ htest
  by_cases hne : Nonempty A
  · have hpos : 0 < Fintype.card A := Fintype.card_pos
    let n : ℕ := Fintype.card A - 1
    have hn : Fintype.card A = n + 1 := (Nat.sub_add_cancel hpos).symm
    let e : A ≃ Fin (n + 1) := (Fintype.equivFin A).trans (finCongr hn)
    have hnext_iter : ∀ k : ℕ, ((MO255318H4.nextA e)^[k] []).map e = (MO255318H4.nextWord (n := n))^[k] [] := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', MO255318H4.nextA, ih]
        simp
    have hreach : ∀ w : List A, ∃ k : ℕ, (MO255318H4.nextA e)^[k] [] = w := by
      intro w
      refine ⟨MO255318H4.shortlexRank (w.map e), ?_⟩
      have h1 := hnext_iter (MO255318H4.shortlexRank (w.map e))
      rw [MO255318H4.nextWord_iter_shortlexRank (w.map e)] at h1
      exact List.map_injective_iff.mpr e.injective h1
    have htest_iff : ∀ u v : List A,
        test (u ++ v.reverse.map flip) = true ↔ (u.map letter).prod = (v.map letter).prod := by
      intro u v
      rw [htest, List.map_append, List.prod_append,
        MO255318H4.prod_reverse_map_flip letter flip hflip v, mul_inv_eq_one]
    have hex : ∀ v : List A, ∃ k : ℕ, test ((MO255318H4.nextA e)^[k] [] ++ v.reverse.map flip) = true := by
      intro v
      obtain ⟨k, hk⟩ := hreach v
      refine ⟨k, ?_⟩
      rw [hk, htest_iff]
    let normalize : List A → List A := fun v => (MO255318H4.nextA e)^[Nat.find (hex v)] []
    have hnorm_prod : ∀ w : List A, ((normalize w).map letter).prod = (w.map letter).prod := by
      intro w
      exact (htest_iff (normalize w) w).mp (Nat.find_spec (hex w))
    have hnorm_eq : ∀ u v : List A,
        normalize u = normalize v ↔ (u.map letter).prod = (v.map letter).prod := by
      intro u v
      constructor
      · intro h
        rw [← hnorm_prod u, ← hnorm_prod v, h]
      · intro hp
        have hpred : ∀ k : ℕ,
            (test ((MO255318H4.nextA e)^[k] [] ++ u.reverse.map flip) = true) ↔
            (test ((MO255318H4.nextA e)^[k] [] ++ v.reverse.map flip) = true) := by
          intro k
          rw [htest_iff, htest_iff, hp]
        have hfind : Nat.find (hex u) = Nat.find (hex v) := by
          apply le_antisymm
          · exact Nat.find_le ((hpred _).mpr (Nat.find_spec (hex v)))
          · exact Nat.find_le ((hpred _).mp (Nat.find_spec (hex u)))
        dsimp [normalize]
        rw [hfind]
    have hcomp : Nonempty (Turing.TM2Computable id id normalize) := by
      refine ⟨{
        tm := MO255318H4.searchTM e flip M
        inputAlphabet := (Equiv.refl A : (MO255318H4.searchTM e flip M).Γ (MO255318H4.searchTM e flip M).k₀ ≃ A)
        outputAlphabet := (Equiv.refl A : (MO255318H4.searchTM e flip M).Γ (MO255318H4.searchTM e flip M).k₁ ≃ A)
        outputsFun := fun v => MO255318H4.searchTM_outputs e flip M v (normalize v) (by
          rw [MO255318H4.initList_searchTM]
          have hinit := MO255318H4.eval_init e flip M v [] (M.tm.initialState, none, false)
          rw [List.append_nil] at hinit
          have ht : test ((MO255318H4.nextA e)^[0 + Nat.find (hex v)] [] ++ v.reverse.map flip) = true := by
            simpa using Nat.find_spec (hex v)
          have hf : ∀ i < Nat.find (hex v),
              test ((MO255318H4.nextA e)^[0 + i] [] ++ v.reverse.map flip) = false := by
            intro i hi
            have hne := Nat.find_min (hex v) hi
            cases hb : test ((MO255318H4.nextA e)^[i] [] ++ v.reverse.map flip) with
            | false => simpa using hb
            | true => exact absurd hb hne
          have hloop := MO255318H4.eval_search_loop e flip M (v.reverse.map flip)
            (Nat.find (hex v)) 0 (M.tm.initialState, none, false) ht hf
          exact MO255318H4.evalTrans hinit (by simpa [normalize] using hloop))
      }⟩
    exact ⟨normalize, hcomp, hnorm_prod, hnorm_eq⟩
  · have : IsEmpty A := not_nonempty_iff.mp hne
    refine ⟨id, ⟨Turing.idComputable id⟩, fun _ => rfl, fun u v => ?_⟩
    cases u with
    | nil =>
      cases v with
      | nil => simp
      | cons a _ => exact IsEmpty.elim inferInstance a
    | cons a _ => exact IsEmpty.elim inferInstance a
