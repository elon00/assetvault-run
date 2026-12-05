import LeanVerify.Correctness
namespace LeanVerify
def assetvault_runInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (assetvault_runMint assetvault_runInit 2 (2 * assetvault_runUnitCostWei)).isSome = true := by decide
example : assetvault_runMint { assetvault_runInit with locked := 2 } 1 assetvault_runUnitCostWei = none := by decide
example : assetvault_runAcceptOwner assetvault_runInit 0 = none := by decide
end LeanVerify
