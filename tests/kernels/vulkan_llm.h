#ifndef ASIF_VULKAN_LLM_H
#define ASIF_VULKAN_LLM_H

#include "vulkan_sync.h"
#include "vulkan_queue.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Keep the same harness for both shader builds. Never silently substitute the
 * GLSL.std.450 operations when a strict test was requested. */
static inline int asif_strict_shaders(void) {
    const char *s = getenv("AS_IF_VK_STRICT");
    if (!s || strcmp(s, "0") == 0) return 0;
    if (strcmp(s, "1") == 0) return 1;
    fprintf(stderr, "AS_IF_VK_STRICT must be 0 or 1\n");
    exit(2);
}

#define ASIF_LLM_SPV(kernel) (asif_strict_shaders() ? \
    "build/llm_" kernel ".strict.spv" : "build/llm_" kernel ".spv")

/* These harnesses request one queue and no device extensions on the original
 * path. Extensions promoted after Vulkan 1.1 are enabled explicitly here. */
static inline VkResult asif_llm_device(VkPhysicalDevice pd, VkDeviceCreateInfo request,
                                      VkDevice *out) {
    if (!asif_strict_shaders()) return vkCreateDevice(pd, &request, NULL, out);
    const char *names[] = {VK_KHR_SHADER_FLOAT_CONTROLS_EXTENSION_NAME,
                           VK_KHR_SHADER_FMA_EXTENSION_NAME};
    uint32_t count = 0;
    VkResult r = vkEnumerateDeviceExtensionProperties(pd, NULL, &count, NULL);
    if (r != VK_SUCCESS) return r;
    VkExtensionProperties *ext = calloc(count, sizeof(*ext));
    if (count && !ext) return VK_ERROR_OUT_OF_HOST_MEMORY;
    r = vkEnumerateDeviceExtensionProperties(pd, NULL, &count, ext);
    if (r == VK_SUCCESS) {
        for (size_t i = 0; i < sizeof(names)/sizeof(*names); ++i) {
            uint32_t j = 0;
            while (j < count && strcmp(names[i], ext[j].extensionName)) ++j;
            if (j == count) {
                fprintf(stderr, "strict inference requires %s\n", names[i]);
                r = VK_ERROR_EXTENSION_NOT_PRESENT;
            }
        }
    }
    free(ext);
    if (r != VK_SUCCESS) return r;

    VkPhysicalDeviceFloatControlsPropertiesKHR fp = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FLOAT_CONTROLS_PROPERTIES_KHR,
    };
    VkPhysicalDeviceProperties2 props = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &fp,
    };
    vkGetPhysicalDeviceProperties2(pd, &props);
    VkPhysicalDeviceShaderFmaFeaturesKHR fma = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SHADER_FMA_FEATURES_KHR,
    };
    VkPhysicalDeviceFeatures2 features = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &fma,
    };
    vkGetPhysicalDeviceFeatures2(pd, &features);
    if (!fma.shaderFmaFloat32 || !fp.shaderSignedZeroInfNanPreserveFloat32 ||
        !fp.shaderDenormPreserveFloat32 || !fp.shaderRoundingModeRTEFloat32) {
        fprintf(stderr, "%s lacks required float32 FMA or float controls\n",
                props.properties.deviceName);
        return VK_ERROR_FEATURE_NOT_PRESENT;
    }
    fma.shaderFmaFloat16 = VK_FALSE;
    fma.shaderFmaFloat64 = VK_FALSE;
    fma.pNext = (void *)request.pNext;
    request.pNext = &fma;
    request.enabledExtensionCount = sizeof(names)/sizeof(*names);
    request.ppEnabledExtensionNames = names;
    fprintf(stderr, "%s enabling FP32 controls and VK_KHR_shader_fma\n",
            props.properties.deviceName);
    return vkCreateDevice(pd, &request, NULL, out);
}

/* Single-kernel test runners accept arbitrary binaries for fault isolation
 * on the regular path. Pin their strict tests to the expected filename. */
static inline void asif_check_strict_module(const char *path, const char *expected) {
    if (asif_strict_shaders() && strcmp(path, expected)) {
        fprintf(stderr, "strict test expects %s\n", expected);
        exit(2);
    }
}
#endif
