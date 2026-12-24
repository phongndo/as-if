/* The functions of the image of the Q4 tile. They have the C calling convention of x86-64 Linux, and
 * every argument is in a register. They read `nb` blocks of the panel and `nb` blocks of X for each
 * token, and write 16 floats at Y + t * M for the token t. The panel is aligned to 64 bytes. */
#ifndef ASIF_TILE_IMAGE_BOUNDARY_H
#define ASIF_TILE_IMAGE_BOUNDARY_H

#ifndef ASIF_TILE_PUBLIC
#define ASIF_TILE_PUBLIC __attribute__((noinline, visibility("default")))
#endif

ASIF_TILE_PUBLIC void as_if_q4_tile1_fused(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M);
ASIF_TILE_PUBLIC void as_if_q4_tile1_separate(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M);
ASIF_TILE_PUBLIC void as_if_q4_tile8_fused(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M);
ASIF_TILE_PUBLIC void as_if_q4_tile8_separate(const AsIfQ4ColumnBlock *restrict panel,
    const AsIfQ8Block *restrict X, float *restrict Y, size_t nb, size_t M);

#endif
