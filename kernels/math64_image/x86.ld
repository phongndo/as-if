/* The layout of the x86-64 image. An address is also the offset in the file up to the end of the
 * constants. Each kind of memory has its own pages:
 *
 *   headers   read only     what the loader needs
 *   text      read, execute one section .text, which ends with 16 bytes or more of int3
 *   rodata    read only     one section .rodata: all tables and constants
 *   data      read only     .dynamic, and .slots with the addresses of calloc, free and abort
 *
 * The loader fills the slots and then makes their page read only (RELRO, which ends at the end of a
 * page). There is no writable data, no stub and no code outside .text. */
OUTPUT_FORMAT(elf64-x86-64)
PHDRS
{
    headers PT_LOAD FILEHDR PHDRS FLAGS(4);
    text PT_LOAD FLAGS(5);
    rodata PT_LOAD FLAGS(4);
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
    .rela.dyn : { *(.rela.dyn) }
    . = ALIGN(0x1000);
    .text : { *(.text .text.*) . = ALIGN(16) + 16; } :text =0xcccccccc
    . = ALIGN(0x1000);
    .rodata : { *(.rodata .rodata.*) } :rodata
    . = DATA_SEGMENT_ALIGN(0x1000, 0x1000);
    .dynamic : { *(.dynamic) } :data :dynamic
    .slots : { *(.data.rel.ro .data.rel.ro.*) } :data
    . = DATA_SEGMENT_RELRO_END(0, .);
    . = ALIGN(0x1000);
    .none : { *(.got .got.* .plt .plt.* .data .data.* .bss .bss.*
        COMMON .init_array .eh_frame) } :data
    . = DATA_SEGMENT_END(.);
    ASSERT(SIZEOF(.slots) == 24 && SIZEOF(.none) == 0, "the image has unexpected data or code")
    /DISCARD/ : { *(.comment .note.* .gnu.version .gnu.version_r .llvm_addrsig) }
}
