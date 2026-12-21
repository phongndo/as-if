// Expected synthetic failures of RN(1/2*r + 5*2^-50) on the reduced grid.
// (input, supplied estimate, correctly rounded direct result). Each result
// from the shortcut must be one step below the third word. This table is
// test data only. It is never consulted when computing a root.
#pragma once
static const unsigned linear_witness[][3] = {
    {0x3fba2a39, 0x3f54460a, 0x3f54460c}, {0x3fba2a39, 0x3f54460d, 0x3f54460c},
    {0x3fdae942, 0x3f43c112, 0x3f43c111}, {0x3fed3230, 0x3f3c0ec7, 0x3f3c0ec9},
    {0x3fed3230, 0x3f3c0eca, 0x3f3c0ec9}, {0x4009f038, 0x3f2e6053, 0x3f2e6055},
    {0x4009f038, 0x3f2e6056, 0x3f2e6055}, {0x4023707b, 0x3f20322a, 0x3f20322c},
    {0x407ffffe, 0x3effffff, 0x3f000001},
};
