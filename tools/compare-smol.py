# SPDX-License-Identifier: (Apache-2.0 WITH LLVM-exception) OR MIT
"""Compatibility entry point for the all-choice CPU vs Vulkan replay."""

import os

if __name__ == "__main__":
    os.execlp("make", "make", "inference-vulkan")
