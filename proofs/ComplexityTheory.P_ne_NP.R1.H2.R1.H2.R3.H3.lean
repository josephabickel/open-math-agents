import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3

-- Credit: @josephabickel

namespace OMA.P_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H3

open ComplexityTheory BitstringEncoding Turing StateTransition

/-! ## Section 1: Generic `EvalsToInTime`, `bitEncode`, and polynomial helpers -/

private lemma iterate_bind_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simpa [flip] using ih

private noncomputable def evalStep1 {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simp [Function.iterate_one, flip, h]⟩, le_rfl⟩

private noncomputable def evalWeaken {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) :
    p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

private lemma bitEncode_append (u v : List Bool) :
    bitEncode (u ++ v) = bitEncode u ++ bitEncode v := by
  change (((u ++ v).map bitEncode).map delimit).flatten =
    ((u.map bitEncode).map delimit).flatten ++ ((v.map bitEncode).map delimit).flatten
  simp [List.map_append, List.flatten_append]

private lemma length_bitEncode_listBool (x : List Bool) :
    (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    have h : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
    rw [h]; simp [ih]; omega

private lemma length_bitEncode_prod_listBool (x y : List Bool) :
    (bitEncode (x, y)).length = 6 * x.length + 3 * y.length + 1 := by
  change (delimit (bitEncode x) ++ bitEncode y).length = _
  rw [List.length_append, length_delimit, length_bitEncode_listBool, length_bitEncode_listBool]
  omega

private lemma ofFn_succ_append (f : ℕ → Bool) (i : ℕ) :
    List.ofFn (fun j : Fin (i + 1) => f j.val) =
      List.ofFn (fun j : Fin i => f j.val) ++ [f i] := by
  apply List.ext_getElem
  · simp
  · intro k hk1 _
    simp only [List.getElem_ofFn]
    by_cases h : k < i
    · rw [List.getElem_append_left (by simp [h])]; simp
    · have hk : k = i := by simp at hk1; omega
      subst hk
      rw [List.getElem_append_right (by simp)]
      simp

/-! ## Section 2: Host TM2 types and generic subroutine embedding -/

private inductive AuxK : Type
  | io
  | baseRev
  | rem
  | uni
  | ansRev
  | tmp
  deriving DecidableEq

private instance : Fintype AuxK :=
  Fintype.ofEquiv (Fin 6)
    { toFun := fun i =>
        match i.1 with
        | 0 => .io
        | 1 => .baseRev
        | 2 => .rem
        | 3 => .uni
        | 4 => .ansRev
        | _ => .tmp
      invFun := fun
        | .io => ⟨0, by omega⟩
        | .baseRev => ⟨1, by omega⟩
        | .rem => ⟨2, by omega⟩
        | .uni => ⟨3, by omega⟩
        | .ansRev => ⟨4, by omega⟩
        | .tmp => ⟨5, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private inductive AuxΛ : Type
  | parseX
  | parseY
  | revX
  | appendX
  | loopCheck
  | loadUni
  | restoreUni
  | loadBase
  | restoreBase
  | recordAns
  | cleanBase
  | cleanUni
  | emitAns
  deriving DecidableEq

private instance : Fintype AuxΛ :=
  Fintype.ofEquiv (Fin 13)
    { toFun := fun i =>
        match i.1 with
        | 0 => .parseX
        | 1 => .parseY
        | 2 => .revX
        | 3 => .appendX
        | 4 => .loopCheck
        | 5 => .loadUni
        | 6 => .restoreUni
        | 7 => .loadBase
        | 8 => .restoreBase
        | 9 => .recordAns
        | 10 => .cleanBase
        | 11 => .cleanUni
        | _ => .emitAns
      invFun := fun
        | .parseX => ⟨0, by omega⟩
        | .parseY => ⟨1, by omega⟩
        | .revX => ⟨2, by omega⟩
        | .appendX => ⟨3, by omega⟩
        | .loopCheck => ⟨4, by omega⟩
        | .loadUni => ⟨5, by omega⟩
        | .restoreUni => ⟨6, by omega⟩
        | .loadBase => ⟨7, by omega⟩
        | .restoreBase => ⟨8, by omega⟩
        | .recordAns => ⟨9, by omega⟩
        | .cleanBase => ⟨10, by omega⟩
        | .cleanUni => ⟨11, by omega⟩
        | .emitAns => ⟨12, by omega⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun l => by cases l <;> rfl }

private abbrev Auxσ := Option Bool

private abbrev hostΓ (tm : FinTM2) : AuxK ⊕ tm.K → Type
  | Sum.inl _ => Bool
  | Sum.inr k => tm.Γ k

private def mergeStk (tm : FinTM2) (auxStk : AuxK → List Bool)
    (S : ∀ k : tm.K, List (tm.Γ k)) : ∀ k : AuxK ⊕ tm.K, List (hostΓ tm k)
  | Sum.inl j => auxStk j
  | Sum.inr k => S k

private lemma update_mergeStk_inr (tm : FinTM2) [DecidableEq tm.K]
    (auxStk : AuxK → List Bool) (S : ∀ k : tm.K, List (tm.Γ k))
    (k : tm.K) (x : List (tm.Γ k)) :
    Function.update (mergeStk tm auxStk S) (Sum.inr k) x =
      mergeStk tm auxStk (Function.update S k x) := by
  funext j
  cases j with
  | inl a => simp [Function.update, mergeStk]
  | inr k' =>
    by_cases h : k' = k
    · subst h; simp [Function.update, mergeStk]
    · simp [Function.update, mergeStk, h]

private lemma update_mergeStk_inl (tm : FinTM2) [DecidableEq tm.K]
    (auxStk : AuxK → List Bool) (S : ∀ k : tm.K, List (tm.Γ k))
    (j : AuxK) (x : List Bool) :
    Function.update (mergeStk tm auxStk S) (Sum.inl j) x =
      mergeStk tm (Function.update auxStk j x) S := by
  funext i
  cases i with
  | inl j' =>
    by_cases h : j' = j
    · subst h; simp [Function.update, mergeStk]
    · simp [Function.update, mergeStk, h]
  | inr k => simp [Function.update, mergeStk]

private def liftStmt (tm : FinTM2) (nextL : AuxΛ) :
    TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt (hostΓ tm) (AuxΛ ⊕ tm.Λ) (Auxσ × tm.σ)
  | .push k f q => .push (Sum.inr k) (fun s => f s.2) (liftStmt tm nextL q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftStmt tm nextL q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftStmt tm nextL q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmt tm nextL q)
  | .branch p q₁ q₂ => .branch (fun s => p s.2) (liftStmt tm nextL q₁) (liftStmt tm nextL q₂)
  | .goto f => .goto (fun s => Sum.inr (f s.2))
  | .halt => .goto (fun _ => Sum.inl nextL)

private def liftCfg (tm : FinTM2) (nextL : AuxΛ) (a : Auxσ) (auxStk : AuxK → List Bool)
    (c : tm.Cfg) : TM2.Cfg (hostΓ tm) (AuxΛ ⊕ tm.Λ) (Auxσ × tm.σ) where
  l := some (match c.l with | some l => Sum.inr l | none => Sum.inl nextL)
  var := (a, c.var)
  stk := mergeStk tm auxStk c.stk

private lemma stepAux_liftStmt (tm : FinTM2) [DecidableEq tm.K] (nextL : AuxΛ) (a : Auxσ)
    (auxStk : AuxK → List Bool) (q : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (v : tm.σ) (S : ∀ k : tm.K, List (tm.Γ k)) :
    TM2.stepAux (liftStmt tm nextL q) (a, v) (mergeStk tm auxStk S) =
      liftCfg tm nextL a auxStk (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftStmt, TM2.stepAux, mergeStk, update_mergeStk_inr]
    exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
    simp only [liftStmt, TM2.stepAux, mergeStk]
    exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftStmt, TM2.stepAux, mergeStk, update_mergeStk_inr]
    exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    simp only [liftStmt, TM2.stepAux]
    exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [liftStmt, TM2.stepAux]
    cases p v with
    | false => exact ih₂ v S
    | true => exact ih₁ v S
  | goto f => rfl
  | halt => rfl

/-! ## Section 3: Explicit host machine `gatherTM` for `D` -/

private def auxProgram (M : TM2ComputableAux Bool Bool) :
    AuxΛ → TM2.Stmt (hostΓ M.tm) (AuxΛ ⊕ M.tm.Λ) (Auxσ × M.tm.σ)
  | .parseX =>
      -- Pop first bit of `delimit (bitEncode x)`:
      -- `some true` means 6 bits `true, true, true, b, true, false` for bit `b` of `x`.
      -- `some false` means end of `delimit (bitEncode x)`.
      .pop (Sum.inl AuxK.io) (fun s o => (o, s.2))
        (.branch (fun s => s.1 == some true)
          (.pop (Sum.inl AuxK.io) (fun s _ => (none, s.2))
            (.pop (Sum.inl AuxK.io) (fun s _ => (none, s.2))
              (.pop (Sum.inl AuxK.io) (fun s o => (o, s.2))
                (.pop (Sum.inl AuxK.io) (fun s _ => (s.1, s.2))
                  (.pop (Sum.inl AuxK.io) (fun s _ => (s.1, s.2))
                    (.push (Sum.inl AuxK.uni) (fun _ => true)
                      (.push (Sum.inl AuxK.uni) (fun _ => true)
                        (.push (Sum.inl AuxK.uni) (fun _ => false)
                          (.push (Sum.inl AuxK.uni) (fun _ => true)
                            (.push (Sum.inl AuxK.uni) (fun s => s.1.getD false)
                              (.push (Sum.inl AuxK.uni) (fun _ => false)
                                (.load (fun s => (none, s.2))
                                  (.goto (fun _ => Sum.inl AuxΛ.parseX))))))))))))))
          (.push (Sum.inl AuxK.uni) (fun _ => true)
            (.push (Sum.inl AuxK.uni) (fun _ => false)
              (.push (Sum.inl AuxK.uni) (fun _ => false)
                (.load (fun s => (none, s.2))
                  (.goto (fun _ => Sum.inl AuxΛ.parseY)))))))
  | .parseY =>
      -- Pop 3 bits `true, b, false` for each bit `b` of `y`; stop when `io` is empty.
      .pop (Sum.inl AuxK.io) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.pop (Sum.inl AuxK.io) (fun s o => (o, s.2))
            (.pop (Sum.inl AuxK.io) (fun s _ => (s.1, s.2))
              (.push (Sum.inl AuxK.baseRev) (fun _ => true)
                (.push (Sum.inl AuxK.baseRev) (fun _ => true)
                  (.push (Sum.inl AuxK.baseRev) (fun _ => false)
                    (.push (Sum.inl AuxK.baseRev) (fun _ => true)
                      (.push (Sum.inl AuxK.baseRev) (fun s => s.1.getD false)
                        (.push (Sum.inl AuxK.baseRev) (fun _ => false)
                          (.push (Sum.inl AuxK.rem) (fun _ => false)
                            (.load (fun s => (none, s.2))
                              (.goto (fun _ => Sum.inl AuxΛ.parseY))))))))))))
          (.push (Sum.inl AuxK.baseRev) (fun _ => true)
            (.push (Sum.inl AuxK.baseRev) (fun _ => false)
              (.push (Sum.inl AuxK.baseRev) (fun _ => false)
                (.load (fun s => (none, s.2))
                  (.goto (fun _ => Sum.inl AuxΛ.revX)))))))
  | .revX =>
      .pop (Sum.inl AuxK.uni) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.tmp) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2))
              (.goto (fun _ => Sum.inl AuxΛ.revX))))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.appendX))))
  | .appendX =>
      .pop (Sum.inl AuxK.tmp) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.baseRev) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2))
              (.goto (fun _ => Sum.inl AuxΛ.appendX))))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.loopCheck))))
  | .loopCheck =>
      .pop (Sum.inl AuxK.rem) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.loadUni)))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.cleanBase))))
  | .loadUni =>
      .pop (Sum.inl AuxK.uni) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.tmp) (fun s => s.1.getD false)
            (.push (Sum.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun (s.1.getD false))
              (.load (fun s => (none, s.2))
                (.goto (fun _ => Sum.inl AuxΛ.loadUni)))))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.restoreUni))))
  | .restoreUni =>
      .pop (Sum.inl AuxK.tmp) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.uni) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2))
              (.goto (fun _ => Sum.inl AuxΛ.restoreUni))))
          (.push (Sum.inl AuxK.uni) (fun _ => true)
            (.push (Sum.inl AuxK.uni) (fun _ => true)
              (.push (Sum.inl AuxK.uni) (fun _ => false)
                (.load (fun s => (none, s.2))
                  (.goto (fun _ => Sum.inl AuxΛ.loadBase)))))))
  | .loadBase =>
      .pop (Sum.inl AuxK.baseRev) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.tmp) (fun s => s.1.getD false)
            (.push (Sum.inr M.tm.k₀) (fun s => M.inputAlphabet.invFun (s.1.getD false))
              (.load (fun s => (none, s.2))
                (.goto (fun _ => Sum.inl AuxΛ.loadBase)))))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.restoreBase))))
  | .restoreBase =>
      .pop (Sum.inl AuxK.tmp) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.baseRev) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2))
              (.goto (fun _ => Sum.inl AuxΛ.restoreBase))))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inr M.tm.main))))
  | .recordAns =>
      .pop (Sum.inr M.tm.k₁) (fun s o => (o.map M.outputAlphabet.toFun, s.2))
        (.push (Sum.inl AuxK.ansRev) (fun _ => true)
          (.push (Sum.inl AuxK.ansRev) (fun s => s.1.getD false)
            (.push (Sum.inl AuxK.ansRev) (fun _ => false)
              (.load (fun s => (none, s.2))
                (.goto (fun _ => Sum.inl AuxΛ.loopCheck))))))
  | .cleanBase =>
      .pop (Sum.inl AuxK.baseRev) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.cleanBase)))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.cleanUni))))
  | .cleanUni =>
      .pop (Sum.inl AuxK.uni) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.cleanUni)))
          (.load (fun s => (none, s.2))
            (.goto (fun _ => Sum.inl AuxΛ.emitAns))))
  | .emitAns =>
      .pop (Sum.inl AuxK.ansRev) (fun s o => (o, s.2))
        (.branch (fun s => s.1.isSome)
          (.push (Sum.inl AuxK.io) (fun s => s.1.getD false)
            (.load (fun s => (none, s.2))
              (.goto (fun _ => Sum.inl AuxΛ.emitAns))))
          (.load (fun _ => (none, M.tm.initialState))
            .halt))

private def gatherTM (M : TM2ComputableAux Bool Bool) : FinTM2 :=
  letI := M.tm.kDecidableEq
  letI := M.tm.kFin
  letI := M.tm.ΛFin
  letI := M.tm.σFin
  { K := AuxK ⊕ M.tm.K
    k₀ := Sum.inl AuxK.io
    k₁ := Sum.inl AuxK.io
    Γ := hostΓ M.tm
    Λ := AuxΛ ⊕ M.tm.Λ
    main := Sum.inl AuxΛ.parseX
    σ := Auxσ × M.tm.σ
    initialState := (none, M.tm.initialState)
    Γk₀Fin := show Fintype Bool from inferInstance
    m := Sum.elim (auxProgram M) (fun l => liftStmt M.tm AuxΛ.recordAns (M.tm.m l)) }

/-! ## Section 4: Stack helpers and phase correctness proofs -/

private def mkAuxStk (io baseRev rem uni ansRev tmp : List Bool) : AuxK → List Bool
  | .io => io
  | .baseRev => baseRev
  | .rem => rem
  | .uni => uni
  | .ansRev => ansRev
  | .tmp => tmp

private def emptyInner (tm : FinTM2) : ∀ k : tm.K, List (tm.Γ k) := fun _ => []

private def singleInner (tm : FinTM2) (k₀ : tm.K) (s : List (tm.Γ k₀)) :
    ∀ k : tm.K, List (tm.Γ k) := fun k =>
  @dite (List (tm.Γ k)) (k = k₀) (tm.kDecidableEq k k₀) (fun h => by rw [h]; exact s) (fun _ => [])

private lemma singleInner_self (tm : FinTM2) (k₀ : tm.K) (s : List (tm.Γ k₀)) :
    singleInner tm k₀ s k₀ = s := by
  unfold singleInner
  split_ifs with h
  · rfl
  · exact absurd rfl h

private lemma update_singleInner (tm : FinTM2) [DecidableEq tm.K] (k₀ : tm.K)
    (s s' : List (tm.Γ k₀)) :
    Function.update (singleInner tm k₀ s) k₀ s' = singleInner tm k₀ s' := by
  funext k
  by_cases h : k = k₀
  · subst h; simp [Function.update, singleInner_self]
  · simp [Function.update, singleInner, h]

private lemma singleInner_nil (tm : FinTM2) (k₀ : tm.K) :
    singleInner tm k₀ [] = emptyInner tm := by
  funext k
  unfold singleInner emptyInner
  split_ifs with h
  · subst h; rfl
  · rfl

private def mkCfg (M : TM2ComputableAux Bool Bool) (l : Option (AuxΛ ⊕ M.tm.Λ))
    (io baseRev rem uni ansRev tmp : List Bool) (S : ∀ k : M.tm.K, List (M.tm.Γ k)) :
    (gatherTM M).Cfg :=
  ⟨l, (none, M.tm.initialState), mergeStk M.tm (mkAuxStk io baseRev rem uni ansRev tmp) S⟩

private lemma upd_io (io baseRev rem uni ansRev tmp v : List Bool) :
    Function.update (mkAuxStk io baseRev rem uni ansRev tmp) AuxK.io v =
      mkAuxStk v baseRev rem uni ansRev tmp := by funext k; cases k <;> rfl

private lemma upd_baseRev (io baseRev rem uni ansRev tmp v : List Bool) :
    Function.update (mkAuxStk io baseRev rem uni ansRev tmp) AuxK.baseRev v =
      mkAuxStk io v rem uni ansRev tmp := by funext k; cases k <;> rfl

private lemma upd_rem (io baseRev rem uni ansRev tmp v : List Bool) :
    Function.update (mkAuxStk io baseRev rem uni ansRev tmp) AuxK.rem v =
      mkAuxStk io baseRev v uni ansRev tmp := by funext k; cases k <;> rfl

private lemma upd_uni (io baseRev rem uni ansRev tmp v : List Bool) :
    Function.update (mkAuxStk io baseRev rem uni ansRev tmp) AuxK.uni v =
      mkAuxStk io baseRev rem v ansRev tmp := by funext k; cases k <;> rfl

private lemma upd_ansRev (io baseRev rem uni ansRev tmp v : List Bool) :
    Function.update (mkAuxStk io baseRev rem uni ansRev tmp) AuxK.ansRev v =
      mkAuxStk io baseRev rem uni v tmp := by funext k; cases k <;> rfl

private lemma upd_tmp (io baseRev rem uni ansRev tmp v : List Bool) :
    Function.update (mkAuxStk io baseRev rem uni ansRev tmp) AuxK.tmp v =
      mkAuxStk io baseRev rem uni ansRev v := by funext k; cases k <;> rfl

private noncomputable def phase_parseX (M : TM2ComputableAux Bool Bool) (x rest acc : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.parseX)) (delimit (bitEncode x) ++ rest) [] [] acc [] []
        (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.parseY)) rest [] []
        ((bitEncode (delimit x)).reverse ++ acc) [] [] (emptyInner M.tm)))
      (x.length + 1) := by
  letI := M.tm.kDecidableEq
  induction x generalizing acc with
  | nil =>
    refine evalStep1 ?_
    have hft : (some false == some true) = false := rfl
    change some (TM2.stepAux (auxProgram M AuxΛ.parseX) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk (false :: rest) [] [] acc [] []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
      hft, cond_false, update_mergeStk_inl, upd_io, upd_uni]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.parseX)) (delimit (bitEncode (b :: t)) ++ rest) [] [] acc [] []
          (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.parseX)) (delimit (bitEncode t) ++ rest) [] []
          (false :: b :: true :: false :: true :: true :: acc) [] [] (emptyInner M.tm)) := by
      have hdx : delimit (bitEncode (b :: t)) =
          true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl
      change some (TM2.stepAux (auxProgram M AuxΛ.parseX) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk (delimit (bitEncode (b :: t)) ++ rest) [] [] acc [] [])
          (emptyInner M.tm))) = _
      rw [hdx]
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.cons_append, List.head?_cons,
        List.tail_cons, beq_self_eq_true, cond_true, Option.getD_some, update_mergeStk_inl,
        upd_io, upd_uni]
      rfl
    have hrest := ih (false :: b :: true :: false :: true :: true :: acc)
    have hrev : (bitEncode (delimit t)).reverse ++
        false :: b :: true :: false :: true :: true :: acc =
        (bitEncode (delimit (b :: t))).reverse ++ acc := by
      have h1 : bitEncode (delimit (b :: t)) =
          true :: true :: false :: true :: b :: false :: bitEncode (delimit t) := rfl
      rw [h1]
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_parseY (M : TM2ComputableAux Bool Bool) (y baseAcc remAcc uni : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.parseY)) (bitEncode y) baseAcc remAcc uni [] []
        (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.revX)) []
        ((bitEncode (delimit y)).reverse ++ baseAcc)
        (List.replicate y.length false ++ remAcc) uni [] [] (emptyInner M.tm)))
      (y.length + 1) := by
  letI := M.tm.kDecidableEq
  induction y generalizing baseAcc remAcc with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.parseY) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] baseAcc remAcc uni [] []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_io, upd_baseRev]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.parseY)) (bitEncode (b :: t)) baseAcc remAcc uni [] []
          (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.parseY)) (bitEncode t)
          (false :: b :: true :: false :: true :: true :: baseAcc)
          (false :: remAcc) uni [] [] (emptyInner M.tm)) := by
      have hby : bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl
      change some (TM2.stepAux (auxProgram M AuxΛ.parseY) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk (bitEncode (b :: t)) baseAcc remAcc uni [] [])
          (emptyInner M.tm))) = _
      rw [hby]
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl,
        upd_io, upd_baseRev, upd_rem]
      rfl
    have hrest := ih (false :: b :: true :: false :: true :: true :: baseAcc) (false :: remAcc)
    have hrev : (bitEncode (delimit t)).reverse ++
        false :: b :: true :: false :: true :: true :: baseAcc =
        (bitEncode (delimit (b :: t))).reverse ++ baseAcc := by
      have h1 : bitEncode (delimit (b :: t)) =
          true :: true :: false :: true :: b :: false :: bitEncode (delimit t) := rfl
      rw [h1]
      simp [List.reverse_cons, List.append_assoc]
    have hrep : List.replicate t.length false ++ false :: remAcc =
        List.replicate (b :: t).length false ++ remAcc := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc]
      rfl
    rw [hrev, hrep] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_revX (M : TM2ComputableAux Bool Bool) (baseRev rem uni tmp : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.revX)) [] baseRev rem uni [] tmp (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.appendX)) [] baseRev rem [] [] (uni.reverse ++ tmp)
        (emptyInner M.tm)))
      (uni.length + 1) := by
  letI := M.tm.kDecidableEq
  induction uni generalizing tmp with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.revX) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] baseRev rem [] [] tmp) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_uni]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.revX)) [] baseRev rem (b :: t) [] tmp (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.revX)) [] baseRev rem t [] (b :: tmp)
          (emptyInner M.tm)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.revX) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] baseRev rem (b :: t) [] tmp) (emptyInner M.tm))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, upd_uni, upd_tmp]
      rfl
    have hrest := ih (b :: tmp)
    have hrev : t.reverse ++ b :: tmp = (b :: t).reverse ++ tmp := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_appendX (M : TM2ComputableAux Bool Bool) (baseRev rem tmp : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.appendX)) [] baseRev rem [] [] tmp (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.loopCheck)) [] (tmp.reverse ++ baseRev) rem [] [] []
        (emptyInner M.tm)))
      (tmp.length + 1) := by
  letI := M.tm.kDecidableEq
  induction tmp generalizing baseRev with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.appendX) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] baseRev rem [] [] []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_tmp]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.appendX)) [] baseRev rem [] [] (b :: t) (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.appendX)) [] (b :: baseRev) rem [] [] t
          (emptyInner M.tm)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.appendX) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] baseRev rem [] [] (b :: t)) (emptyInner M.tm))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, upd_tmp, upd_baseRev]
      rfl
    have hrest := ih (b :: baseRev)
    have hrev : t.reverse ++ b :: baseRev = (b :: t).reverse ++ baseRev := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_loadUni (M : TM2ComputableAux Bool Bool)
    (baseRev rem uni ansRev tmp : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.loadUni)) [] baseRev rem uni ansRev tmp
        (singleInner M.tm M.tm.k₀ acc))
      (some (mkCfg M (some (Sum.inl AuxΛ.restoreUni)) [] baseRev rem [] ansRev
        (uni.reverse ++ tmp)
        (singleInner M.tm M.tm.k₀ (List.map M.inputAlphabet.invFun uni.reverse ++ acc))))
      (uni.length + 1) := by
  letI := M.tm.kDecidableEq
  induction uni generalizing tmp acc with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.loadUni) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] baseRev rem [] ansRev tmp) (singleInner M.tm M.tm.k₀ acc))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_uni]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.loadUni)) [] baseRev rem (b :: t) ansRev tmp
          (singleInner M.tm M.tm.k₀ acc)) =
        some (mkCfg M (some (Sum.inl AuxΛ.loadUni)) [] baseRev rem t ansRev (b :: tmp)
          (singleInner M.tm M.tm.k₀ (M.inputAlphabet.invFun b :: acc))) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.loadUni) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] baseRev rem (b :: t) ansRev tmp)
          (singleInner M.tm M.tm.k₀ acc))) = _
      have hlookup : singleInner M.tm M.tm.k₀ acc M.tm.k₀ = acc := singleInner_self M.tm M.tm.k₀ acc
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, update_mergeStk_inr,
        upd_uni, upd_tmp, hlookup, update_singleInner]
      rfl
    have hrest := ih (b :: tmp) (M.inputAlphabet.invFun b :: acc)
    have hrev1 : t.reverse ++ b :: tmp = (b :: t).reverse ++ tmp := by
      simp [List.reverse_cons, List.append_assoc]
    have hrev2 : List.map M.inputAlphabet.invFun t.reverse ++ M.inputAlphabet.invFun b :: acc =
        List.map M.inputAlphabet.invFun (b :: t).reverse ++ acc := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    rw [hrev1, hrev2] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_restoreUni (M : TM2ComputableAux Bool Bool)
    (baseRev rem uni ansRev tmp : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.restoreUni)) [] baseRev rem uni ansRev tmp
        (singleInner M.tm M.tm.k₀ acc))
      (some (mkCfg M (some (Sum.inl AuxΛ.loadBase)) [] baseRev rem
        (false :: true :: true :: (tmp.reverse ++ uni)) ansRev []
        (singleInner M.tm M.tm.k₀ acc)))
      (tmp.length + 1) := by
  letI := M.tm.kDecidableEq
  induction tmp generalizing uni with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.restoreUni) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] baseRev rem uni ansRev []) (singleInner M.tm M.tm.k₀ acc))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_tmp, upd_uni]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.restoreUni)) [] baseRev rem uni ansRev (b :: t)
          (singleInner M.tm M.tm.k₀ acc)) =
        some (mkCfg M (some (Sum.inl AuxΛ.restoreUni)) [] baseRev rem (b :: uni) ansRev t
          (singleInner M.tm M.tm.k₀ acc)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.restoreUni) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] baseRev rem uni ansRev (b :: t))
          (singleInner M.tm M.tm.k₀ acc))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, upd_tmp, upd_uni]
      rfl
    have hrest := ih (b :: uni)
    have hrev : t.reverse ++ b :: uni = (b :: t).reverse ++ uni := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_loadBase (M : TM2ComputableAux Bool Bool)
    (baseRev rem uni ansRev tmp : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.loadBase)) [] baseRev rem uni ansRev tmp
        (singleInner M.tm M.tm.k₀ acc))
      (some (mkCfg M (some (Sum.inl AuxΛ.restoreBase)) [] [] rem uni ansRev
        (baseRev.reverse ++ tmp)
        (singleInner M.tm M.tm.k₀ (List.map M.inputAlphabet.invFun baseRev.reverse ++ acc))))
      (baseRev.length + 1) := by
  letI := M.tm.kDecidableEq
  induction baseRev generalizing tmp acc with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.loadBase) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] [] rem uni ansRev tmp) (singleInner M.tm M.tm.k₀ acc))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_baseRev]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.loadBase)) [] (b :: t) rem uni ansRev tmp
          (singleInner M.tm M.tm.k₀ acc)) =
        some (mkCfg M (some (Sum.inl AuxΛ.loadBase)) [] t rem uni ansRev (b :: tmp)
          (singleInner M.tm M.tm.k₀ (M.inputAlphabet.invFun b :: acc))) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.loadBase) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] (b :: t) rem uni ansRev tmp)
          (singleInner M.tm M.tm.k₀ acc))) = _
      have hlookup : singleInner M.tm M.tm.k₀ acc M.tm.k₀ = acc := singleInner_self M.tm M.tm.k₀ acc
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, update_mergeStk_inr,
        upd_baseRev, upd_tmp, hlookup, update_singleInner]
      rfl
    have hrest := ih (b :: tmp) (M.inputAlphabet.invFun b :: acc)
    have hrev1 : t.reverse ++ b :: tmp = (b :: t).reverse ++ tmp := by
      simp [List.reverse_cons, List.append_assoc]
    have hrev2 : List.map M.inputAlphabet.invFun t.reverse ++ M.inputAlphabet.invFun b :: acc =
        List.map M.inputAlphabet.invFun (b :: t).reverse ++ acc := by
      simp [List.reverse_cons, List.map_append, List.append_assoc]
    rw [hrev1, hrev2] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_restoreBase (M : TM2ComputableAux Bool Bool)
    (baseRev rem uni ansRev tmp : List Bool) (acc : List (M.tm.Γ M.tm.k₀)) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.restoreBase)) [] baseRev rem uni ansRev tmp
        (singleInner M.tm M.tm.k₀ acc))
      (some (mkCfg M (some (Sum.inr M.tm.main)) [] (tmp.reverse ++ baseRev) rem uni ansRev []
        (singleInner M.tm M.tm.k₀ acc)))
      (tmp.length + 1) := by
  letI := M.tm.kDecidableEq
  induction tmp generalizing baseRev with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.restoreBase) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] baseRev rem uni ansRev []) (singleInner M.tm M.tm.k₀ acc))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_tmp]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.restoreBase)) [] baseRev rem uni ansRev (b :: t)
          (singleInner M.tm M.tm.k₀ acc)) =
        some (mkCfg M (some (Sum.inl AuxΛ.restoreBase)) [] (b :: baseRev) rem uni ansRev t
          (singleInner M.tm M.tm.k₀ acc)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.restoreBase) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] baseRev rem uni ansRev (b :: t))
          (singleInner M.tm M.tm.k₀ acc))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, upd_tmp, upd_baseRev]
      rfl
    have hrest := ih (b :: baseRev)
    have hrev : t.reverse ++ b :: baseRev = (b :: t).reverse ++ baseRev := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

private lemma phase_embed_iter (M : TM2ComputableAux Bool Bool) (a : Auxσ)
    (auxStk : AuxK → List Bool) (n : ℕ) (c₁ c₂ : M.tm.Cfg)
    (h : (flip bind M.tm.step)^[n] (some c₁) = some c₂) :
    (flip bind (gatherTM M).step)^[n] (some (liftCfg M.tm AuxΛ.recordAns a auxStk c₁)) =
      some (liftCfg M.tm AuxΛ.recordAns a auxStk c₂) := by
  letI := M.tm.kDecidableEq
  induction n generalizing c₁ with
  | zero =>
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip bind M.tm.step)^[n] (M.tm.step c₁) = some c₂ at h
    cases hstep : M.tm.step c₁ with
    | none =>
      rw [hstep, iterate_bind_none] at h
      cases h
    | some c₁' =>
      rw [hstep] at h
      rcases c₁ with ⟨hl, v, S⟩
      cases hl with
      | none =>
        simp [FinTM2.step, TM2.step] at hstep
      | some l =>
        have hc₁' : c₁' = TM2.stepAux (M.tm.m l) v S := by
          change some (TM2.stepAux (M.tm.m l) v S) = some c₁' at hstep
          exact (Option.some.inj hstep).symm
        have hw : (gatherTM M).step (liftCfg M.tm AuxΛ.recordAns a auxStk ⟨some l, v, S⟩) =
            some (liftCfg M.tm AuxΛ.recordAns a auxStk c₁') := by
          change some (TM2.stepAux (liftStmt M.tm AuxΛ.recordAns (M.tm.m l)) (a, v)
            (mergeStk M.tm auxStk S)) = _
          rw [stepAux_liftStmt, ← hc₁']
        change (flip bind (gatherTM M).step)^[n]
          ((gatherTM M).step (liftCfg M.tm AuxΛ.recordAns a auxStk ⟨some l, v, S⟩)) = _
        rw [hw]
        exact ih c₁' h

private lemma initList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    (initList tm s).stk = singleInner tm tm.k₀ s := rfl

private lemma haltList_stk (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    (haltList tm s).stk = singleInner tm tm.k₁ s := rfl

private noncomputable def phase_embed (M : TM2ComputableAux Bool Bool)
    (baseRev rem uni ansRev : List Bool)
    (inp : List (M.tm.Γ M.tm.k₀)) (out : List (M.tm.Γ M.tm.k₁)) (m : ℕ)
    (h : TM2OutputsInTime M.tm inp (some out) m) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inr M.tm.main)) [] baseRev rem uni ansRev []
        (singleInner M.tm M.tm.k₀ inp))
      (some (mkCfg M (some (Sum.inl AuxΛ.recordAns)) [] baseRev rem uni ansRev []
        (singleInner M.tm M.tm.k₁ out)))
      m :=
  { steps := h.steps
    evals_in_steps := by
      have hev := phase_embed_iter M none (mkAuxStk [] baseRev rem uni ansRev []) h.steps
        (initList M.tm inp) (haltList M.tm out) h.evals_in_steps
      have hstart : liftCfg M.tm AuxΛ.recordAns none (mkAuxStk [] baseRev rem uni ansRev [])
          (initList M.tm inp) =
          mkCfg M (some (Sum.inr M.tm.main)) [] baseRev rem uni ansRev []
            (singleInner M.tm M.tm.k₀ inp) := by
        unfold liftCfg mkCfg; rw [initList_stk]; rfl
      have hend : liftCfg M.tm AuxΛ.recordAns none (mkAuxStk [] baseRev rem uni ansRev [])
          (haltList M.tm out) =
          mkCfg M (some (Sum.inl AuxΛ.recordAns)) [] baseRev rem uni ansRev []
            (singleInner M.tm M.tm.k₁ out) := by
        unfold liftCfg mkCfg; rw [haltList_stk]; rfl
      rwa [hstart, hend] at hev
    steps_le_m := h.steps_le_m }

private noncomputable def phase_recordAns (M : TM2ComputableAux Bool Bool)
    (baseRev rem uni ansRev : List Bool) (d : Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.recordAns)) [] baseRev rem uni ansRev []
        (singleInner M.tm M.tm.k₁ [M.outputAlphabet.invFun d]))
      (some (mkCfg M (some (Sum.inl AuxΛ.loopCheck)) [] baseRev rem uni
        (false :: d :: true :: ansRev) [] (emptyInner M.tm)))
      1 := by
  letI := M.tm.kDecidableEq
  refine evalStep1 ?_
  have hlookup : singleInner M.tm M.tm.k₁ [M.outputAlphabet.invFun d] M.tm.k₁ =
      [M.outputAlphabet.invFun d] := singleInner_self M.tm M.tm.k₁ _
  change some (TM2.stepAux (auxProgram M AuxΛ.recordAns) (none, M.tm.initialState)
    (mergeStk M.tm (mkAuxStk [] baseRev rem uni ansRev [])
      (singleInner M.tm M.tm.k₁ [M.outputAlphabet.invFun d]))) = _
  have hinv : M.outputAlphabet.toFun (M.outputAlphabet.invFun d) = d :=
    M.outputAlphabet.right_inv d
  simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, hlookup, List.head?_cons, List.tail_cons,
    Option.map_some, hinv, Option.getD_some, update_mergeStk_inr,
    update_mergeStk_inl, update_singleInner, singleInner_nil, upd_ansRev]
  rfl

private noncomputable def phase_exit (M : TM2ComputableAux Bool Bool)
    (baseRev uni ansRev : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.loopCheck)) [] baseRev [] uni ansRev [] (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.cleanBase)) [] baseRev [] uni ansRev [] (emptyInner M.tm)))
      1 := by
  letI := M.tm.kDecidableEq
  refine evalStep1 ?_
  change some (TM2.stepAux (auxProgram M AuxΛ.loopCheck) (none, M.tm.initialState)
    (mergeStk M.tm (mkAuxStk [] baseRev [] uni ansRev []) (emptyInner M.tm))) = _
  simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
    Option.isSome_none, cond_false, update_mergeStk_inl, upd_rem]
  rfl

private noncomputable def phase_cleanBase (M : TM2ComputableAux Bool Bool)
    (baseRev uni ansRev : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.cleanBase)) [] baseRev [] uni ansRev [] (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.cleanUni)) [] [] [] uni ansRev [] (emptyInner M.tm)))
      (baseRev.length + 1) := by
  letI := M.tm.kDecidableEq
  induction baseRev with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.cleanBase) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] [] [] uni ansRev []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_baseRev]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.cleanBase)) [] (b :: t) [] uni ansRev [] (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.cleanBase)) [] t [] uni ansRev []
          (emptyInner M.tm)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.cleanBase) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] (b :: t) [] uni ansRev []) (emptyInner M.tm))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, update_mergeStk_inl, upd_baseRev]
      rfl
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) ih)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_cleanUni (M : TM2ComputableAux Bool Bool) (uni ansRev : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.cleanUni)) [] [] [] uni ansRev [] (emptyInner M.tm))
      (some (mkCfg M (some (Sum.inl AuxΛ.emitAns)) [] [] [] [] ansRev [] (emptyInner M.tm)))
      (uni.length + 1) := by
  letI := M.tm.kDecidableEq
  induction uni with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.cleanUni) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] [] [] [] ansRev []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_uni]
    rfl
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.cleanUni)) [] [] [] (b :: t) ansRev [] (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.cleanUni)) [] [] [] t ansRev [] (emptyInner M.tm)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.cleanUni) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk [] [] [] (b :: t) ansRev []) (emptyInner M.tm))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, update_mergeStk_inl, upd_uni]
      rfl
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) ih)
      (by simp only [List.length_cons]; omega)

private noncomputable def phase_emitAns (M : TM2ComputableAux Bool Bool) (io ansRev : List Bool) :
    EvalsToInTime (gatherTM M).step
      (mkCfg M (some (Sum.inl AuxΛ.emitAns)) io [] [] [] ansRev [] (emptyInner M.tm))
      (some (haltList (gatherTM M) (ansRev.reverse ++ io)))
      (ansRev.length + 1) := by
  letI := M.tm.kDecidableEq
  induction ansRev generalizing io with
  | nil =>
    refine evalStep1 ?_
    change some (TM2.stepAux (auxProgram M AuxΛ.emitAns) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk io [] [] [] [] []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, update_mergeStk_inl, upd_ansRev, List.reverse_nil,
      List.nil_append]
    congr 1
    unfold haltList gatherTM
    dsimp only
    congr 1
    funext k
    cases k with
    | inl j => cases j <;> simp [mergeStk, mkAuxStk]
    | inr k' => simp [mergeStk, emptyInner]
  | cons b t ih =>
    have hstep : (gatherTM M).step
        (mkCfg M (some (Sum.inl AuxΛ.emitAns)) io [] [] [] (b :: t) [] (emptyInner M.tm)) =
        some (mkCfg M (some (Sum.inl AuxΛ.emitAns)) (b :: io) [] [] [] t []
          (emptyInner M.tm)) := by
      change some (TM2.stepAux (auxProgram M AuxΛ.emitAns) (none, M.tm.initialState)
        (mergeStk M.tm (mkAuxStk io [] [] [] (b :: t) []) (emptyInner M.tm))) = _
      simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, update_mergeStk_inl, upd_ansRev, upd_io]
      rfl
    have hrest := ih (b :: io)
    have hrev : t.reverse ++ b :: io = (b :: t).reverse ++ io := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hrev] at hrest
    exact evalWeaken (EvalsToInTime.trans (gatherTM M).step _ _ _ _ _ (evalStep1 hstep) hrest)
      (by simp only [List.length_cons]; omega)

/-! ## Section 5: Loop induction and final assembly -/

private lemma initList_gather (M : TM2ComputableAux Bool Bool) (s : List Bool) :
    initList (gatherTM M) s =
      mkCfg M (some (Sum.inl AuxΛ.parseX)) s [] [] [] [] [] (emptyInner M.tm) := by
  letI := M.tm.kDecidableEq
  unfold initList gatherTM mkCfg
  dsimp only
  congr 1
  funext k
  cases k with
  | inl j => cases j <;> simp [mergeStk, mkAuxStk]
  | inr k' => simp [mergeStk, emptyInner]

private def gatherAux (M : TM2ComputableAux Bool Bool) : TM2ComputableAux Bool Bool where
  tm := gatherTM M
  inputAlphabet := Equiv.cast rfl
  outputAlphabet := Equiv.cast rfl

private lemma gatherAux_map_in (M : TM2ComputableAux Bool Bool) (s : List Bool) :
    List.map (gatherAux M).inputAlphabet.invFun s = s := by
  induction s with
  | nil => rfl
  | cons b t ih => exact congrArg (b :: ·) ih

private lemma gatherAux_map_out (M : TM2ComputableAux Bool Bool) (s : List Bool) :
    List.map (gatherAux M).outputAlphabet.invFun s = s := by
  induction s with
  | nil => rfl
  | cons b t ih => exact congrArg (b :: ·) ih

private def qBase (x y : List Bool) : List Bool :=
  bitEncode (delimit y ++ delimit x)

private def qFn (D : List Bool → Bool) (x y : List Bool) (j : ℕ) : Bool :=
  D (delimit y ++ (delimit x ++ List.replicate j true))

private noncomputable def phase_loop_step {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode D)
    (x y : List Bool) (i k : ℕ) :
    EvalsToInTime (gatherTM M.toTM2ComputableAux).step
      (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
        (List.replicate (k + 1) false)
        (bitEncode (List.replicate i true)).reverse
        (bitEncode (List.ofFn fun j : Fin i => qFn D x y j.val)).reverse
        [] (emptyInner M.tm))
      (some (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
        (List.replicate k false)
        (bitEncode (List.replicate (i + 1) true)).reverse
        (bitEncode (List.ofFn fun j : Fin (i + 1) => qFn D x y j.val)).reverse
        [] (emptyInner M.tm)))
      (M.time.eval ((qBase x y).length + 3 * i) + 2 * (qBase x y).length + 6 * i + 6) := by
  letI := M.tm.kDecidableEq
  let MA := M.toTM2ComputableAux
  let u := bitEncode (List.replicate i true)
  let ans_i := bitEncode (List.ofFn fun j : Fin i => qFn D x y j.val)
  -- Step 1: pop one token from `rem`
  have hpop : (gatherTM MA).step
      (mkCfg MA (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
        (List.replicate (k + 1) false) u.reverse ans_i.reverse [] (emptyInner M.tm)) =
      some (mkCfg MA (some (Sum.inl AuxΛ.loadUni)) [] (qBase x y).reverse
        (List.replicate k false) u.reverse ans_i.reverse [] (emptyInner M.tm)) := by
    change some (TM2.stepAux (auxProgram MA AuxΛ.loopCheck) (none, M.tm.initialState)
      (mergeStk M.tm (mkAuxStk [] (qBase x y).reverse (false :: List.replicate k false)
        u.reverse ans_i.reverse []) (emptyInner M.tm))) = _
    simp only [auxProgram, TM2.stepAux, mergeStk, mkAuxStk, List.head?_cons, List.tail_cons,
      Option.isSome_some, cond_true, update_mergeStk_inl, upd_rem]
    rfl
  -- Step 2: load `u` into `M.k₀` and `tmp`
  have h2 := phase_loadUni MA (qBase x y).reverse (List.replicate k false) u.reverse ans_i.reverse [] []
  rw [List.reverse_reverse, List.append_nil, List.append_nil, singleInner_nil] at h2
  -- Step 3: restore `u` into `uni` and extend to `i + 1`
  have h3 := phase_restoreUni MA (qBase x y).reverse (List.replicate k false) [] ans_i.reverse u
    (List.map M.inputAlphabet.invFun u)
  have hu_next : false :: true :: true :: (u.reverse ++ []) =
      (bitEncode (List.replicate (i + 1) true)).reverse := by
    rw [List.append_nil, List.replicate_succ', bitEncode_append]
    have h1 : bitEncode [true] = [true, true, false] := rfl
    rw [h1]
    simp [u, List.reverse_append]
  rw [hu_next] at h3
  -- Step 4: load `qBase x y` onto `M.k₀` (now `qBase x y ++ u`)
  have h4 := phase_loadBase MA (qBase x y).reverse (List.replicate k false)
    (bitEncode (List.replicate (i + 1) true)).reverse ans_i.reverse []
    (List.map M.inputAlphabet.invFun u)
  rw [List.reverse_reverse, List.append_nil] at h4
  have hmap_app : List.map M.inputAlphabet.invFun (qBase x y) ++ List.map M.inputAlphabet.invFun u =
      List.map M.inputAlphabet.invFun (bitEncode (delimit y ++ (delimit x ++ List.replicate i true))) := by
    dsimp only [qBase, u]
    rw [← List.map_append, ← bitEncode_append, List.append_assoc]
  rw [hmap_app] at h4
  -- Step 5: restore `qBase x y` into `baseRev`
  have h5 := phase_restoreBase MA [] (List.replicate k false)
    (bitEncode (List.replicate (i + 1) true)).reverse ans_i.reverse (qBase x y)
    (List.map M.inputAlphabet.invFun (bitEncode (delimit y ++ (delimit x ++ List.replicate i true))))
  rw [List.append_nil] at h5
  -- Step 6: run embedded `M`
  have hq_len : (bitEncode (delimit y ++ (delimit x ++ List.replicate i true))).length =
      (qBase x y).length + 3 * i := by
    dsimp only [qBase]
    rw [← List.append_assoc, bitEncode_append, List.length_append,
      length_bitEncode_listBool (List.replicate i true), List.length_replicate]
  have hMrun : TM2OutputsInTime M.tm
      (List.map M.inputAlphabet.invFun (bitEncode (delimit y ++ (delimit x ++ List.replicate i true))))
      (some (List.map M.outputAlphabet.invFun [qFn D x y i]))
      (M.time.eval ((qBase x y).length + 3 * i)) := by
    rw [← hq_len]
    exact M.outputsFun (delimit y ++ (delimit x ++ List.replicate i true))
  have h6 := phase_embed MA (qBase x y).reverse (List.replicate k false)
    (bitEncode (List.replicate (i + 1) true)).reverse ans_i.reverse
    (List.map M.inputAlphabet.invFun (bitEncode (delimit y ++ (delimit x ++ List.replicate i true))))
    (List.map M.outputAlphabet.invFun [qFn D x y i])
    (M.time.eval ((qBase x y).length + 3 * i)) hMrun
  -- Step 7: record answer bit into `ansRev`
  have h7 := phase_recordAns MA (qBase x y).reverse (List.replicate k false)
    (bitEncode (List.replicate (i + 1) true)).reverse ans_i.reverse (qFn D x y i)
  have hans_next : false :: qFn D x y i :: true :: ans_i.reverse =
      (bitEncode (List.ofFn fun j : Fin (i + 1) => qFn D x y j.val)).reverse := by
    rw [ofFn_succ_append (qFn D x y) i, bitEncode_append]
    have h1 : bitEncode [qFn D x y i] = [true, qFn D x y i, false] := rfl
    rw [h1]
    simp [ans_i, List.reverse_append]
  rw [hans_next] at h7
  -- Chain all 7 sub-phases
  have c12 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ (evalStep1 hpop) h2
  have c13 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c12 h3
  have c14 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c13 h4
  have c15 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c14 h5
  have c16 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c15 h6
  have c17 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c16 h7
  have hu_len : u.length = 3 * i := by
    rw [length_bitEncode_listBool, List.length_replicate]
  exact evalWeaken c17 (by simp only [List.length_reverse, hu_len]; omega)

private noncomputable def phase_loop {D : List Bool → Bool}
    (M : TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding (α := List Bool)).encode
      (BitstringEncoding.toEncoding (α := Bool)).encode D)
    (x y : List Bool) (k i : ℕ) :
    EvalsToInTime (gatherTM M.toTM2ComputableAux).step
      (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
        (List.replicate k false)
        (bitEncode (List.replicate i true)).reverse
        (bitEncode (List.ofFn fun j : Fin i => qFn D x y j.val)).reverse
        [] (emptyInner M.tm))
      (some (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
        []
        (bitEncode (List.replicate (i + k) true)).reverse
        (bitEncode (List.ofFn fun j : Fin (i + k) => qFn D x y j.val)).reverse
        [] (emptyInner M.tm)))
      (k * (M.time.eval ((qBase x y).length + 3 * (i + k)) + 2 * (qBase x y).length + 6 * (i + k) + 6)) := by
  induction k generalizing i with
  | zero =>
    rw [zero_mul]
    exact EvalsToInTime.refl _ _
  | succ k ih =>
    have hstep := phase_loop_step M x y i k
    have hrest := ih (i + 1)
    have hcast : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ →
        EvalsToInTime (gatherTM M.toTM2ComputableAux).step
          (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
            (List.replicate k false)
            (bitEncode (List.replicate (i + 1) true)).reverse
            (bitEncode (List.ofFn fun j : Fin (i + 1) => qFn D x y j.val)).reverse
            [] (emptyInner M.tm))
          (some (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
            []
            (bitEncode (List.replicate n₁ true)).reverse
            (bitEncode (List.ofFn fun j : Fin n₁ => qFn D x y j.val)).reverse
            [] (emptyInner M.tm)))
          (k * (M.time.eval ((qBase x y).length + 3 * n₁) + 2 * (qBase x y).length + 6 * n₁ + 6)) →
        EvalsToInTime (gatherTM M.toTM2ComputableAux).step
          (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
            (List.replicate k false)
            (bitEncode (List.replicate (i + 1) true)).reverse
            (bitEncode (List.ofFn fun j : Fin (i + 1) => qFn D x y j.val)).reverse
            [] (emptyInner M.tm))
          (some (mkCfg M.toTM2ComputableAux (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
            []
            (bitEncode (List.replicate n₂ true)).reverse
            (bitEncode (List.ofFn fun j : Fin n₂ => qFn D x y j.val)).reverse
            [] (emptyInner M.tm)))
          (k * (M.time.eval ((qBase x y).length + 3 * n₂) + 2 * (qBase x y).length + 6 * n₂ + 6)) := by
      rintro _ _ rfl h; exact h
    have hrest' := hcast (n₁ := i + 1 + k) (n₂ := i + (k + 1)) (by omega) hrest
    have hcomb := EvalsToInTime.trans (gatherTM M.toTM2ComputableAux).step _ _ _ _ _ hstep hrest'
    have hmono : M.time.eval ((qBase x y).length + 3 * i) ≤
        M.time.eval ((qBase x y).length + 3 * (i + (k + 1))) :=
      poly_eval_mono M.time (by omega)
    refine evalWeaken hcomb ?_
    have hmul : (k + 1) * (M.time.eval ((qBase x y).length + 3 * (i + (k + 1))) +
          2 * (qBase x y).length + 6 * (i + (k + 1)) + 6) =
        k * (M.time.eval ((qBase x y).length + 3 * (i + (k + 1))) +
          2 * (qBase x y).length + 6 * (i + (k + 1)) + 6) +
        (M.time.eval ((qBase x y).length + 3 * (i + (k + 1))) +
          2 * (qBase x y).length + 6 * (i + (k + 1)) + 6) := by
      rw [Nat.add_mul, one_mul]
    omega

theorem solution_H3 : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3.H3 := by
  intro D ⟨M⟩
  let q : Polynomial ℕ :=
    Polynomial.X * (M.time.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 6) +
      Polynomial.C 12 * Polynomial.X + Polynomial.C 24) +
    Polynomial.C 20 * Polynomial.X + Polynomial.C 30
  refine ⟨{ toTM2ComputableAux := gatherAux M.toTM2ComputableAux, time := q, outputsFun := fun p => ?_ }⟩
  rcases p with ⟨x, y⟩
  let MA := M.toTM2ComputableAux
  let inp : List Bool := bitEncode (x, y)
  let ans : List Bool := List.ofFn fun j : Fin y.length => qFn D x y j.val
  have hinp_eq : inp = delimit (bitEncode x) ++ bitEncode y := rfl
  -- Setup phases
  have h1 := phase_parseX MA x (bitEncode y) []
  rw [List.append_nil] at h1
  have h2 := phase_parseY MA y [] [] (bitEncode (delimit x)).reverse
  rw [List.append_nil, List.append_nil] at h2
  have h3 := phase_revX MA (bitEncode (delimit y)).reverse (List.replicate y.length false)
    (bitEncode (delimit x)).reverse []
  rw [List.reverse_reverse, List.append_nil] at h3
  have h4 := phase_appendX MA (bitEncode (delimit y)).reverse (List.replicate y.length false)
    (bitEncode (delimit x))
  have hbase_rev : (bitEncode (delimit x)).reverse ++ (bitEncode (delimit y)).reverse =
      (qBase x y).reverse := by
    simp [qBase, bitEncode_append, List.reverse_append]
  rw [hbase_rev] at h4
  -- Main loop (`i = 0`, `k = y.length`)
  have h5_raw := phase_loop M x y y.length 0
  have h0_uni : (bitEncode (List.replicate 0 true)).reverse = [] := rfl
  have h0_ans : (bitEncode (List.ofFn fun j : Fin 0 => qFn D x y j.val)).reverse = [] := rfl
  rw [h0_uni, h0_ans] at h5_raw
  have h5_cast : ∀ {n₁ n₂ : ℕ}, n₁ = n₂ →
      EvalsToInTime (gatherTM MA).step
        (mkCfg MA (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
          (List.replicate y.length false) [] [] [] (emptyInner M.tm))
        (some (mkCfg MA (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
          []
          (bitEncode (List.replicate n₁ true)).reverse
          (bitEncode (List.ofFn fun j : Fin n₁ => qFn D x y j.val)).reverse
          [] (emptyInner M.tm)))
        (y.length * (M.time.eval ((qBase x y).length + 3 * n₁) + 2 * (qBase x y).length + 6 * n₁ + 6)) →
      EvalsToInTime (gatherTM MA).step
        (mkCfg MA (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
          (List.replicate y.length false) [] [] [] (emptyInner M.tm))
        (some (mkCfg MA (some (Sum.inl AuxΛ.loopCheck)) [] (qBase x y).reverse
          []
          (bitEncode (List.replicate n₂ true)).reverse
          (bitEncode (List.ofFn fun j : Fin n₂ => qFn D x y j.val)).reverse
          [] (emptyInner M.tm)))
        (y.length * (M.time.eval ((qBase x y).length + 3 * n₂) + 2 * (qBase x y).length + 6 * n₂ + 6)) := by
    rintro _ _ rfl h; exact h
  have h5 := h5_cast (zero_add y.length) h5_raw
  -- Exit loop (`rem = []`)
  have h6 := phase_exit MA (qBase x y).reverse
    (bitEncode (List.replicate y.length true)).reverse (bitEncode ans).reverse
  -- Cleanup phases
  have h7 := phase_cleanBase MA (qBase x y).reverse
    (bitEncode (List.replicate y.length true)).reverse (bitEncode ans).reverse
  have h8 := phase_cleanUni MA (bitEncode (List.replicate y.length true)).reverse
    (bitEncode ans).reverse
  have h9 := phase_emitAns MA [] (bitEncode ans).reverse
  rw [List.reverse_reverse, List.append_nil] at h9
  -- Combine all phases
  have c12 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ h1 h2
  have c13 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c12 h3
  have c14 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c13 h4
  have c15 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c14 h5
  have c16 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c15 h6
  have c17 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c16 h7
  have c18 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c17 h8
  have c19 := EvalsToInTime.trans (gatherTM MA).step _ _ _ _ _ c18 h9
  -- Polynomial step bound
  have hN : inp.length = 6 * x.length + 3 * y.length + 1 :=
    length_bitEncode_prod_listBool x y
  have hbase_len : (qBase x y).length = 6 * y.length + 6 * x.length + 6 := by
    simp only [qBase, bitEncode_append, List.length_append, length_bitEncode_listBool,
      length_delimit]
    omega
  have hdx_len : (bitEncode (delimit x)).length = 6 * x.length + 3 := by
    rw [length_bitEncode_listBool, length_delimit]; omega
  have huni_len : (bitEncode (List.replicate y.length true)).length = 3 * y.length := by
    rw [length_bitEncode_listBool, List.length_replicate]
  have hans_len : (bitEncode ans).length = 3 * y.length := by
    dsimp only [ans]
    rw [length_bitEncode_listBool, List.length_ofFn]
  have hq_eval : q.eval inp.length =
      inp.length * (M.time.eval (3 * inp.length + 6) + 12 * inp.length + 24) +
        20 * inp.length + 30 := by
    simp [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_X, Polynomial.eval_C]
  have hpoly : M.time.eval ((qBase x y).length + 3 * y.length) ≤ M.time.eval (3 * inp.length + 6) :=
    poly_eval_mono M.time (by omega)
  have hloop_le :
      y.length * (M.time.eval ((qBase x y).length + 3 * y.length) + 2 * (qBase x y).length + 6 * y.length + 6) ≤
        inp.length * (M.time.eval (3 * inp.length + 6) + 12 * inp.length + 24) := by
    apply Nat.mul_le_mul (by omega)
    omega
  have hbound :
      ((bitEncode ans).reverse.length + 1) +
        (((bitEncode (List.replicate y.length true)).reverse.length + 1) +
          (((qBase x y).reverse.length + 1) +
            (1 +
              (y.length * (M.time.eval ((qBase x y).length + 3 * y.length) + 2 * (qBase x y).length +
                6 * y.length + 6) +
                (((bitEncode (delimit x)).length + 1) +
                  (((bitEncode (delimit x)).reverse.length + 1) +
                    ((y.length + 1) + (x.length + 1)))))))) ≤ q.eval inp.length := by
    simp only [List.length_reverse, hdx_len, huni_len, hans_len, hq_eval]
    omega
  change TM2OutputsInTime (gatherAux MA).tm
    (List.map (gatherAux MA).inputAlphabet.invFun inp)
    (some (List.map (gatherAux MA).outputAlphabet.invFun (bitEncode ans)))
    (q.eval inp.length)
  rw [gatherAux_map_in, gatherAux_map_out]
  unfold TM2OutputsInTime
  change EvalsToInTime (gatherTM MA).step (initList (gatherTM MA) inp)
    (some (haltList (gatherTM MA) (bitEncode ans))) (q.eval inp.length)
  rw [initList_gather, hinp_eq]
  exact evalWeaken c19 hbound

end OMA.P_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3.H3 :=
  OMA.P_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H3.solution_H3
