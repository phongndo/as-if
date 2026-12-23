import AsIf.MathCore.Log1mexpRuns

/-! The inputs that the sweeps skip, part 2: each is computed on its own. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk125_points : job.settled walk125 0 walk125.r.skip.length = true := by decide +kernel
theorem walk126_points : job.settled walk126 0 walk126.r.skip.length = true := by decide +kernel
theorem walk127_points : job.settled walk127 0 walk127.r.skip.length = true := by decide +kernel
theorem walk128_points : job.settled walk128 0 walk128.r.skip.length = true := by decide +kernel
theorem walk129_points : job.settled walk129 0 walk129.r.skip.length = true := by decide +kernel
theorem walk130_points : job.settled walk130 0 walk130.r.skip.length = true := by decide +kernel
theorem walk131_points : job.settled walk131 0 walk131.r.skip.length = true := by decide +kernel
theorem walk132_points : job.settled walk132 0 walk132.r.skip.length = true := by decide +kernel
theorem walk133_points : job.settled walk133 0 walk133.r.skip.length = true := by decide +kernel
theorem walk134_points : job.settled walk134 0 walk134.r.skip.length = true := by decide +kernel
theorem walk135_points : job.settled walk135 0 walk135.r.skip.length = true := by decide +kernel
theorem walk136_points : job.settled walk136 0 walk136.r.skip.length = true := by decide +kernel
theorem walk137_points : job.settled walk137 0 walk137.r.skip.length = true := by decide +kernel
theorem walk138_points : job.settled walk138 0 walk138.r.skip.length = true := by decide +kernel
theorem walk139_points : job.settled walk139 0 walk139.r.skip.length = true := by decide +kernel
theorem walk140_points : job.settled walk140 0 walk140.r.skip.length = true := by decide +kernel
theorem walk141_points : job.settled walk141 0 walk141.r.skip.length = true := by decide +kernel
theorem walk142_points : job.settled walk142 0 walk142.r.skip.length = true := by decide +kernel
theorem walk143_points : job.settled walk143 0 walk143.r.skip.length = true := by decide +kernel
theorem walk144_points : job.settled walk144 0 walk144.r.skip.length = true := by decide +kernel
theorem walk145_points : job.settled walk145 0 walk145.r.skip.length = true := by decide +kernel
theorem walk146_points : job.settled walk146 0 walk146.r.skip.length = true := by decide +kernel
theorem walk147_points : job.settled walk147 0 walk147.r.skip.length = true := by decide +kernel
theorem walk148_points : job.settled walk148 0 walk148.r.skip.length = true := by decide +kernel
theorem walk149_points : job.settled walk149 0 walk149.r.skip.length = true := by decide +kernel
theorem walk150_points : job.settled walk150 0 walk150.r.skip.length = true := by decide +kernel
theorem walk151_points : job.settled walk151 0 walk151.r.skip.length = true := by decide +kernel
theorem walk152_points : job.settled walk152 0 walk152.r.skip.length = true := by decide +kernel
theorem walk153_points : job.settled walk153 0 walk153.r.skip.length = true := by decide +kernel
theorem walk154_points : job.settled walk154 0 walk154.r.skip.length = true := by decide +kernel
theorem walk155_points : job.settled walk155 0 walk155.r.skip.length = true := by decide +kernel
theorem walk156_points : job.settled walk156 0 walk156.r.skip.length = true := by decide +kernel
theorem walk157_points : job.settled walk157 0 walk157.r.skip.length = true := by decide +kernel
theorem walk158_points : job.settled walk158 0 walk158.r.skip.length = true := by decide +kernel
theorem walk159_points : job.settled walk159 0 walk159.r.skip.length = true := by decide +kernel
theorem walk160_points : job.settled walk160 0 walk160.r.skip.length = true := by decide +kernel
theorem walk161_points : job.settled walk161 0 walk161.r.skip.length = true := by decide +kernel
theorem walk162_points : job.settled walk162 0 walk162.r.skip.length = true := by decide +kernel
theorem walk163_points : job.settled walk163 0 walk163.r.skip.length = true := by decide +kernel
theorem walk164_points : job.settled walk164 0 walk164.r.skip.length = true := by decide +kernel
theorem walk165_points : job.settled walk165 0 walk165.r.skip.length = true := by decide +kernel
theorem walk166_points : job.settled walk166 0 walk166.r.skip.length = true := by decide +kernel
theorem walk167_points : job.settled walk167 0 walk167.r.skip.length = true := by decide +kernel
theorem walk168_points : job.settled walk168 0 walk168.r.skip.length = true := by decide +kernel
theorem walk169_points : job.settled walk169 0 walk169.r.skip.length = true := by decide +kernel
theorem walk170_points : job.settled walk170 0 walk170.r.skip.length = true := by decide +kernel
theorem walk171_points : job.settled walk171 0 walk171.r.skip.length = true := by decide +kernel
theorem walk172_points : job.settled walk172 0 walk172.r.skip.length = true := by decide +kernel
theorem walk173_points : job.settled walk173 0 walk173.r.skip.length = true := by decide +kernel
theorem walk174_points : job.settled walk174 0 walk174.r.skip.length = true := by decide +kernel
theorem walk175_points : job.settled walk175 0 walk175.r.skip.length = true := by decide +kernel
theorem walk176_points : job.settled walk176 0 walk176.r.skip.length = true := by decide +kernel
theorem walk177_points : job.settled walk177 0 walk177.r.skip.length = true := by decide +kernel
theorem walk178_points : job.settled walk178 0 walk178.r.skip.length = true := by decide +kernel
theorem walk179_points : job.settled walk179 0 walk179.r.skip.length = true := by decide +kernel
theorem walk180_points : job.settled walk180 0 walk180.r.skip.length = true := by decide +kernel
theorem walk181_points : job.settled walk181 0 walk181.r.skip.length = true := by decide +kernel
theorem walk182_points : job.settled walk182 0 walk182.r.skip.length = true := by decide +kernel
theorem walk183_points : job.settled walk183 0 walk183.r.skip.length = true := by decide +kernel
theorem walk184_points : job.settled walk184 0 walk184.r.skip.length = true := by decide +kernel
theorem walk185_points : job.settled walk185 0 walk185.r.skip.length = true := by decide +kernel
theorem walk186_points : job.settled walk186 0 walk186.r.skip.length = true := by decide +kernel
theorem walk187_points : job.settled walk187 0 walk187.r.skip.length = true := by decide +kernel
theorem walk188_points : job.settled walk188 0 walk188.r.skip.length = true := by decide +kernel
theorem walk189_points : job.settled walk189 0 walk189.r.skip.length = true := by decide +kernel
theorem walk190_points : job.settled walk190 0 walk190.r.skip.length = true := by decide +kernel
theorem walk191_points : job.settled walk191 0 walk191.r.skip.length = true := by decide +kernel
theorem walk192_points : job.settled walk192 0 walk192.r.skip.length = true := by decide +kernel
theorem walk193_points : job.settled walk193 0 walk193.r.skip.length = true := by decide +kernel
theorem walk194_points : job.settled walk194 0 walk194.r.skip.length = true := by decide +kernel
theorem walk195_points : job.settled walk195 0 walk195.r.skip.length = true := by decide +kernel
theorem walk196_points : job.settled walk196 0 walk196.r.skip.length = true := by decide +kernel
theorem walk197_points : job.settled walk197 0 walk197.r.skip.length = true := by decide +kernel
theorem walk198_points : job.settled walk198 0 walk198.r.skip.length = true := by decide +kernel
theorem walk199_points : job.settled walk199 0 walk199.r.skip.length = true := by decide +kernel
theorem walk200_points : job.settled walk200 0 walk200.r.skip.length = true := by decide +kernel
theorem walk201_points : job.settled walk201 0 walk201.r.skip.length = true := by decide +kernel
theorem walk202_points : job.settled walk202 0 walk202.r.skip.length = true := by decide +kernel

end AsIf.Log1mexp
