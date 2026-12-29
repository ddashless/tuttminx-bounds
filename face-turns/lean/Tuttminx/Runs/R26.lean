import Tuttminx.Bound
import Tuttminx.Data
/-! Run 26: every position of the last stage is solved in at most 32 turns. -/
namespace Tuttminx
theorem run26 : full good s26 32 = true := by native_decide
end Tuttminx
