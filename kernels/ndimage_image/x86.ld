/* The layout of an x86-64 image without constants. An address is also the offset in the file up to the
 * end of the text. Each kind of memory has its own pages:
 *
 *   headers   read only     what the loader needs
 *   text      read, execute one section .text, which ends with 16 bytes or more of int3
 *   data      read only     .dynamic, which the loader writes and then makes read only (RELRO)
 *
 * There is no import, no relocation, no constant, no writable data, no stub and no code outside .text.
 * It is kernels/math32_image/x86.ld without the part for the constants: the loader refuses a library
 * with an empty one. */
OUTPUT_FORMAT(elf64-x86-64)
PHDRS
{
    headers PT_LOAD FILEHDR PHDRS FLAGS(4);
    text PT_LOAD FLAGS(5);
    data PT_LOAD FLAGS(6);
    dynamic PT_DYNAMIC FLAGS(6);
    stack PT_GNU_STACK FLAGS(6);
    relro PT_GNU_RELRO FLAGS(4);
}
SECTIONS
{
    . = SIZEOF_HEADERS;
    .gnu.hash : { *(.gnu.hash) } :headers
    .dynsym : { *(.dynsym) }
    .dynstr : { *(.dynstr) }
    . = ALIGN(0x1000);
    .text : { *(.text .text.*) . = ALIGN(16) + 16; } :text =0xcccccccc
    . = DATA_SEGMENT_ALIGN(0x1000, 0x1000);
    .dynamic : { *(.dynamic) } :data :dynamic
    . = DATA_SEGMENT_RELRO_END(0, .);
    . = ALIGN(0x1000);
    .none : { *(.rodata .rodata.* .rela.* .got .got.* .plt .plt.* .data .data.* .bss .bss.*
        COMMON .init_array .eh_frame) } :data
    . = DATA_SEGMENT_END(.);
    ASSERT(SIZEOF(.none) == 0, "the image has unexpected data or code")
    /DISCARD/ : { *(.comment .note.* .gnu.version .gnu.version_r .llvm_addrsig) }
}
