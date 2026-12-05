import LeanVerify.Transitions
namespace LeanVerify
def assetvault_runSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= assetvault_runMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
