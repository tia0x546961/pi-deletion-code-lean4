import PIDeletionCode.CertData59

/-!
# Pure-Kernel Verification of Right Inverse `‖I - J̃ M‖_∞ ≤ 1/4`

Each of the 56 rows is verified directly by kernel `rfl` on GMP `Nat` arithmetic
(zero `native_decide`, zero `sorry`).
-/

namespace PIDeletionCode.Cert59
set_option maxRecDepth 2000

def checkMRRow (i : Nat) : Bool :=
  Nat.ble (rowErrNormAux i 8388608 (Jt_rows.getD i []) 0 M_cols 0) 2097152

theorem checkMR_0 : checkMRRow 0 = true := rfl
theorem checkMR_1 : checkMRRow 1 = true := rfl
theorem checkMR_2 : checkMRRow 2 = true := rfl
theorem checkMR_3 : checkMRRow 3 = true := rfl
theorem checkMR_4 : checkMRRow 4 = true := rfl
theorem checkMR_5 : checkMRRow 5 = true := rfl
theorem checkMR_6 : checkMRRow 6 = true := rfl
theorem checkMR_7 : checkMRRow 7 = true := rfl
theorem checkMR_8 : checkMRRow 8 = true := rfl
theorem checkMR_9 : checkMRRow 9 = true := rfl
theorem checkMR_10 : checkMRRow 10 = true := rfl
theorem checkMR_11 : checkMRRow 11 = true := rfl
theorem checkMR_12 : checkMRRow 12 = true := rfl
theorem checkMR_13 : checkMRRow 13 = true := rfl
theorem checkMR_14 : checkMRRow 14 = true := rfl
theorem checkMR_15 : checkMRRow 15 = true := rfl
theorem checkMR_16 : checkMRRow 16 = true := rfl
theorem checkMR_17 : checkMRRow 17 = true := rfl
theorem checkMR_18 : checkMRRow 18 = true := rfl
theorem checkMR_19 : checkMRRow 19 = true := rfl
theorem checkMR_20 : checkMRRow 20 = true := rfl
theorem checkMR_21 : checkMRRow 21 = true := rfl
theorem checkMR_22 : checkMRRow 22 = true := rfl
theorem checkMR_23 : checkMRRow 23 = true := rfl
theorem checkMR_24 : checkMRRow 24 = true := rfl
theorem checkMR_25 : checkMRRow 25 = true := rfl
theorem checkMR_26 : checkMRRow 26 = true := rfl
theorem checkMR_27 : checkMRRow 27 = true := rfl
theorem checkMR_28 : checkMRRow 28 = true := rfl
theorem checkMR_29 : checkMRRow 29 = true := rfl
theorem checkMR_30 : checkMRRow 30 = true := rfl
theorem checkMR_31 : checkMRRow 31 = true := rfl
theorem checkMR_32 : checkMRRow 32 = true := rfl
theorem checkMR_33 : checkMRRow 33 = true := rfl
theorem checkMR_34 : checkMRRow 34 = true := rfl
theorem checkMR_35 : checkMRRow 35 = true := rfl
theorem checkMR_36 : checkMRRow 36 = true := rfl
theorem checkMR_37 : checkMRRow 37 = true := rfl
theorem checkMR_38 : checkMRRow 38 = true := rfl
theorem checkMR_39 : checkMRRow 39 = true := rfl
theorem checkMR_40 : checkMRRow 40 = true := rfl
theorem checkMR_41 : checkMRRow 41 = true := rfl
theorem checkMR_42 : checkMRRow 42 = true := rfl
theorem checkMR_43 : checkMRRow 43 = true := rfl
theorem checkMR_44 : checkMRRow 44 = true := rfl
theorem checkMR_45 : checkMRRow 45 = true := rfl
theorem checkMR_46 : checkMRRow 46 = true := rfl
theorem checkMR_47 : checkMRRow 47 = true := rfl
theorem checkMR_48 : checkMRRow 48 = true := rfl
theorem checkMR_49 : checkMRRow 49 = true := rfl
theorem checkMR_50 : checkMRRow 50 = true := rfl
theorem checkMR_51 : checkMRRow 51 = true := rfl
theorem checkMR_52 : checkMRRow 52 = true := rfl
theorem checkMR_53 : checkMRRow 53 = true := rfl
theorem checkMR_54 : checkMRRow 54 = true := rfl
theorem checkMR_55 : checkMRRow 55 = true := rfl

theorem checkMR_all : ∀ i : Fin 56, rowErrNormAux i.val 8388608 (Jt_rows.getD i.val []) 0 M_cols 0 ≤ 2097152 := by
  intro ⟨i, hi⟩
  apply Nat.le_of_ble_eq_true
  match i, hi with
  | 0, _ => exact checkMR_0
  | 1, _ => exact checkMR_1
  | 2, _ => exact checkMR_2
  | 3, _ => exact checkMR_3
  | 4, _ => exact checkMR_4
  | 5, _ => exact checkMR_5
  | 6, _ => exact checkMR_6
  | 7, _ => exact checkMR_7
  | 8, _ => exact checkMR_8
  | 9, _ => exact checkMR_9
  | 10, _ => exact checkMR_10
  | 11, _ => exact checkMR_11
  | 12, _ => exact checkMR_12
  | 13, _ => exact checkMR_13
  | 14, _ => exact checkMR_14
  | 15, _ => exact checkMR_15
  | 16, _ => exact checkMR_16
  | 17, _ => exact checkMR_17
  | 18, _ => exact checkMR_18
  | 19, _ => exact checkMR_19
  | 20, _ => exact checkMR_20
  | 21, _ => exact checkMR_21
  | 22, _ => exact checkMR_22
  | 23, _ => exact checkMR_23
  | 24, _ => exact checkMR_24
  | 25, _ => exact checkMR_25
  | 26, _ => exact checkMR_26
  | 27, _ => exact checkMR_27
  | 28, _ => exact checkMR_28
  | 29, _ => exact checkMR_29
  | 30, _ => exact checkMR_30
  | 31, _ => exact checkMR_31
  | 32, _ => exact checkMR_32
  | 33, _ => exact checkMR_33
  | 34, _ => exact checkMR_34
  | 35, _ => exact checkMR_35
  | 36, _ => exact checkMR_36
  | 37, _ => exact checkMR_37
  | 38, _ => exact checkMR_38
  | 39, _ => exact checkMR_39
  | 40, _ => exact checkMR_40
  | 41, _ => exact checkMR_41
  | 42, _ => exact checkMR_42
  | 43, _ => exact checkMR_43
  | 44, _ => exact checkMR_44
  | 45, _ => exact checkMR_45
  | 46, _ => exact checkMR_46
  | 47, _ => exact checkMR_47
  | 48, _ => exact checkMR_48
  | 49, _ => exact checkMR_49
  | 50, _ => exact checkMR_50
  | 51, _ => exact checkMR_51
  | 52, _ => exact checkMR_52
  | 53, _ => exact checkMR_53
  | 54, _ => exact checkMR_54
  | 55, _ => exact checkMR_55
  | _ + 56, h => omega

end PIDeletionCode.Cert59
