/* Keep the exact extent used by AsIf.X86.ImageNdimage. */
SECTIONS {
  .asif_uniform ALIGN(4096) : {
    KEEP(*(.text._uniform_filter_groups))
    FILL(0xcccccccc)
    . += 30;
  }
}
INSERT BEFORE .text;
ASSERT(SIZEOF(.asif_uniform) == 880, "unexpected uniform filter code size");
