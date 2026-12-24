import AsIf.Machine.Math32.Table
import AsIf.Machine.Link32
import AsIf.MathCore.Source

/-!
The tables of `AsIf/MathCore/Source.lean` in the constants of the binary32 image: `at<offset>` says
which table is at that offset. `readTable` and `hasTable` find these theorems by name.
-/

namespace AsIf.Machine

tables32 AsIf.X86.Image32 X64.rodata32 AsIf.X86.Tables32

end AsIf.Machine
