import LeanVerify.Invariants
namespace LeanVerify
theorem assetvault_run_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : assetvault_runMint st amt val = none := by
  simp [assetvault_runMint, hLock]

theorem assetvault_run_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * assetvault_runUnitCostWei) : assetvault_runMint st amt val = none := by
  unfold assetvault_runMint
  simp [Nat.not_le_of_lt hUnder]

theorem assetvault_run_zero_owner_rejected (st : ContractState) :
    assetvault_runAcceptOwner st 0 = none := by
  simp [assetvault_runAcceptOwner]
end LeanVerify
