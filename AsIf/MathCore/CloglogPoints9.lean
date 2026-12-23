import AsIf.MathCore.CloglogRuns

/-! The inputs that the sweeps skip, part 9: each is computed on its own. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct101_points : direct101.r.points (sizeOne direct101.up direct101.c direct101.c') hardWords (magF direct101.up) 0 direct101.r.skip.length = true := by decide +kernel
theorem direct102_points : direct102.r.points (sizeOne direct102.up direct102.c direct102.c') hardWords (magF direct102.up) 0 direct102.r.skip.length = true := by decide +kernel
theorem direct103_points : direct103.r.points (sizeOne direct103.up direct103.c direct103.c') hardWords (magF direct103.up) 0 direct103.r.skip.length = true := by decide +kernel
theorem direct104_points : direct104.r.points (sizeOne direct104.up direct104.c direct104.c') hardWords (magF direct104.up) 0 direct104.r.skip.length = true := by decide +kernel
theorem direct105_points : direct105.r.points (sizeOne direct105.up direct105.c direct105.c') hardWords (magF direct105.up) 0 direct105.r.skip.length = true := by decide +kernel
theorem direct106_points : direct106.r.points (sizeOne direct106.up direct106.c direct106.c') hardWords (magF direct106.up) 0 direct106.r.skip.length = true := by decide +kernel
theorem direct107_points : direct107.r.points (sizeOne direct107.up direct107.c direct107.c') hardWords (magF direct107.up) 0 direct107.r.skip.length = true := by decide +kernel
theorem direct108_points : direct108.r.points (sizeOne direct108.up direct108.c direct108.c') hardWords (magF direct108.up) 0 direct108.r.skip.length = true := by decide +kernel
theorem direct109_points : direct109.r.points (sizeOne direct109.up direct109.c direct109.c') hardWords (magF direct109.up) 0 direct109.r.skip.length = true := by decide +kernel
theorem direct110_points : direct110.r.points (sizeOne direct110.up direct110.c direct110.c') hardWords (magF direct110.up) 0 direct110.r.skip.length = true := by decide +kernel
theorem direct111_points : direct111.r.points (sizeOne direct111.up direct111.c direct111.c') hardWords (magF direct111.up) 0 direct111.r.skip.length = true := by decide +kernel
theorem direct112_points : direct112.r.points (sizeOne direct112.up direct112.c direct112.c') hardWords (magF direct112.up) 0 direct112.r.skip.length = true := by decide +kernel
theorem direct113_points : direct113.r.points (sizeOne direct113.up direct113.c direct113.c') hardWords (magF direct113.up) 0 direct113.r.skip.length = true := by decide +kernel
theorem direct114_points : direct114.r.points (sizeOne direct114.up direct114.c direct114.c') hardWords (magF direct114.up) 0 direct114.r.skip.length = true := by decide +kernel
theorem direct115_points : direct115.r.points (sizeOne direct115.up direct115.c direct115.c') hardWords (magF direct115.up) 0 direct115.r.skip.length = true := by decide +kernel
theorem direct116_points : direct116.r.points (sizeOne direct116.up direct116.c direct116.c') hardWords (magF direct116.up) 0 direct116.r.skip.length = true := by decide +kernel
theorem direct117_points : direct117.r.points (sizeOne direct117.up direct117.c direct117.c') hardWords (magF direct117.up) 0 direct117.r.skip.length = true := by decide +kernel
theorem direct118_points : direct118.r.points (sizeOne direct118.up direct118.c direct118.c') hardWords (magF direct118.up) 0 direct118.r.skip.length = true := by decide +kernel
theorem direct119_points : direct119.r.points (sizeOne direct119.up direct119.c direct119.c') hardWords (magF direct119.up) 0 direct119.r.skip.length = true := by decide +kernel
theorem direct120_points : direct120.r.points (sizeOne direct120.up direct120.c direct120.c') hardWords (magF direct120.up) 0 direct120.r.skip.length = true := by decide +kernel
theorem direct121_points : direct121.r.points (sizeOne direct121.up direct121.c direct121.c') hardWords (magF direct121.up) 0 direct121.r.skip.length = true := by decide +kernel
theorem direct122_points : direct122.r.points (sizeOne direct122.up direct122.c direct122.c') hardWords (magF direct122.up) 0 direct122.r.skip.length = true := by decide +kernel
theorem direct123_points : direct123.r.points (sizeOne direct123.up direct123.c direct123.c') hardWords (magF direct123.up) 0 direct123.r.skip.length = true := by decide +kernel
theorem direct124_points : direct124.r.points (sizeOne direct124.up direct124.c direct124.c') hardWords (magF direct124.up) 0 direct124.r.skip.length = true := by decide +kernel
theorem direct125_points : direct125.r.points (sizeOne direct125.up direct125.c direct125.c') hardWords (magF direct125.up) 0 direct125.r.skip.length = true := by decide +kernel
theorem direct126_points : direct126.r.points (sizeOne direct126.up direct126.c direct126.c') hardWords (magF direct126.up) 0 direct126.r.skip.length = true := by decide +kernel
theorem direct127_points : direct127.r.points (sizeOne direct127.up direct127.c direct127.c') hardWords (magF direct127.up) 0 direct127.r.skip.length = true := by decide +kernel
theorem direct128_points : direct128.r.points (sizeOne direct128.up direct128.c direct128.c') hardWords (magF direct128.up) 0 direct128.r.skip.length = true := by decide +kernel
theorem direct129_points : direct129.r.points (sizeOne direct129.up direct129.c direct129.c') hardWords (magF direct129.up) 0 direct129.r.skip.length = true := by decide +kernel
theorem direct130_points : direct130.r.points (sizeOne direct130.up direct130.c direct130.c') hardWords (magF direct130.up) 0 direct130.r.skip.length = true := by decide +kernel
theorem direct131_points : direct131.r.points (sizeOne direct131.up direct131.c direct131.c') hardWords (magF direct131.up) 0 direct131.r.skip.length = true := by decide +kernel
theorem direct132_points : direct132.r.points (sizeOne direct132.up direct132.c direct132.c') hardWords (magF direct132.up) 0 direct132.r.skip.length = true := by decide +kernel
theorem direct133_points : direct133.r.points (sizeOne direct133.up direct133.c direct133.c') hardWords (magF direct133.up) 0 direct133.r.skip.length = true := by decide +kernel
theorem direct134_points : direct134.r.points (sizeOne direct134.up direct134.c direct134.c') hardWords (magF direct134.up) 0 direct134.r.skip.length = true := by decide +kernel
theorem direct135_points : direct135.r.points (sizeOne direct135.up direct135.c direct135.c') hardWords (magF direct135.up) 0 direct135.r.skip.length = true := by decide +kernel
theorem direct136_points : direct136.r.points (sizeOne direct136.up direct136.c direct136.c') hardWords (magF direct136.up) 0 direct136.r.skip.length = true := by decide +kernel
theorem direct137_points : direct137.r.points (sizeOne direct137.up direct137.c direct137.c') hardWords (magF direct137.up) 0 direct137.r.skip.length = true := by decide +kernel
theorem direct138_points : direct138.r.points (sizeOne direct138.up direct138.c direct138.c') hardWords (magF direct138.up) 0 direct138.r.skip.length = true := by decide +kernel
theorem direct139_points : direct139.r.points (sizeOne direct139.up direct139.c direct139.c') hardWords (magF direct139.up) 0 direct139.r.skip.length = true := by decide +kernel
theorem direct140_points : direct140.r.points (sizeOne direct140.up direct140.c direct140.c') hardWords (magF direct140.up) 0 direct140.r.skip.length = true := by decide +kernel
theorem direct141_points : direct141.r.points (sizeOne direct141.up direct141.c direct141.c') hardWords (magF direct141.up) 0 direct141.r.skip.length = true := by decide +kernel
theorem direct142_points : direct142.r.points (sizeOne direct142.up direct142.c direct142.c') hardWords (magF direct142.up) 0 direct142.r.skip.length = true := by decide +kernel
theorem direct143_points : direct143.r.points (sizeOne direct143.up direct143.c direct143.c') hardWords (magF direct143.up) 0 direct143.r.skip.length = true := by decide +kernel
theorem direct144_points : direct144.r.points (sizeOne direct144.up direct144.c direct144.c') hardWords (magF direct144.up) 0 direct144.r.skip.length = true := by decide +kernel
theorem direct145_points : direct145.r.points (sizeOne direct145.up direct145.c direct145.c') hardWords (magF direct145.up) 0 direct145.r.skip.length = true := by decide +kernel
theorem direct146_points : direct146.r.points (sizeOne direct146.up direct146.c direct146.c') hardWords (magF direct146.up) 0 direct146.r.skip.length = true := by decide +kernel
theorem direct147_points : direct147.r.points (sizeOne direct147.up direct147.c direct147.c') hardWords (magF direct147.up) 0 direct147.r.skip.length = true := by decide +kernel
theorem direct148_points : direct148.r.points (sizeOne direct148.up direct148.c direct148.c') hardWords (magF direct148.up) 0 direct148.r.skip.length = true := by decide +kernel
theorem direct149_points : direct149.r.points (sizeOne direct149.up direct149.c direct149.c') hardWords (magF direct149.up) 0 direct149.r.skip.length = true := by decide +kernel
theorem direct150_points : direct150.r.points (sizeOne direct150.up direct150.c direct150.c') hardWords (magF direct150.up) 0 direct150.r.skip.length = true := by decide +kernel
theorem direct151_points : direct151.r.points (sizeOne direct151.up direct151.c direct151.c') hardWords (magF direct151.up) 0 direct151.r.skip.length = true := by decide +kernel
theorem direct152_points : direct152.r.points (sizeOne direct152.up direct152.c direct152.c') hardWords (magF direct152.up) 0 direct152.r.skip.length = true := by decide +kernel
theorem direct153_points : direct153.r.points (sizeOne direct153.up direct153.c direct153.c') hardWords (magF direct153.up) 0 direct153.r.skip.length = true := by decide +kernel
theorem direct154_points : direct154.r.points (sizeOne direct154.up direct154.c direct154.c') hardWords (magF direct154.up) 0 direct154.r.skip.length = true := by decide +kernel
theorem direct155_points : direct155.r.points (sizeOne direct155.up direct155.c direct155.c') hardWords (magF direct155.up) 0 direct155.r.skip.length = true := by decide +kernel
theorem direct156_points : direct156.r.points (sizeOne direct156.up direct156.c direct156.c') hardWords (magF direct156.up) 0 direct156.r.skip.length = true := by decide +kernel
theorem direct157_points : direct157.r.points (sizeOne direct157.up direct157.c direct157.c') hardWords (magF direct157.up) 0 direct157.r.skip.length = true := by decide +kernel
theorem direct158_points : direct158.r.points (sizeOne direct158.up direct158.c direct158.c') hardWords (magF direct158.up) 0 direct158.r.skip.length = true := by decide +kernel
theorem direct159_points : direct159.r.points (sizeOne direct159.up direct159.c direct159.c') hardWords (magF direct159.up) 0 direct159.r.skip.length = true := by decide +kernel
theorem direct160_points : direct160.r.points (sizeOne direct160.up direct160.c direct160.c') hardWords (magF direct160.up) 0 direct160.r.skip.length = true := by decide +kernel
theorem direct161_points : direct161.r.points (sizeOne direct161.up direct161.c direct161.c') hardWords (magF direct161.up) 0 direct161.r.skip.length = true := by decide +kernel
theorem direct162_points : direct162.r.points (sizeOne direct162.up direct162.c direct162.c') hardWords (magF direct162.up) 0 direct162.r.skip.length = true := by decide +kernel
theorem direct163_points : direct163.r.points (sizeOne direct163.up direct163.c direct163.c') hardWords (magF direct163.up) 0 direct163.r.skip.length = true := by decide +kernel
theorem direct164_points : direct164.r.points (sizeOne direct164.up direct164.c direct164.c') hardWords (magF direct164.up) 0 direct164.r.skip.length = true := by decide +kernel
theorem direct165_points : direct165.r.points (sizeOne direct165.up direct165.c direct165.c') hardWords (magF direct165.up) 0 direct165.r.skip.length = true := by decide +kernel
theorem direct166_points : direct166.r.points (sizeOne direct166.up direct166.c direct166.c') hardWords (magF direct166.up) 0 direct166.r.skip.length = true := by decide +kernel
theorem direct167_points : direct167.r.points (sizeOne direct167.up direct167.c direct167.c') hardWords (magF direct167.up) 0 direct167.r.skip.length = true := by decide +kernel
theorem direct168_points : direct168.r.points (sizeOne direct168.up direct168.c direct168.c') hardWords (magF direct168.up) 0 direct168.r.skip.length = true := by decide +kernel
theorem direct169_points : direct169.r.points (sizeOne direct169.up direct169.c direct169.c') hardWords (magF direct169.up) 0 direct169.r.skip.length = true := by decide +kernel

end AsIf.Cloglog
