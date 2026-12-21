#ifndef ASIF_VULKAN_QUEUE_H
#define ASIF_VULKAN_QUEUE_H

#include <stdlib.h>
#include <vulkan/vulkan.h>

enum AsIfDeviceKind { ASIF_ANY, ASIF_HARDWARE, ASIF_SOFTWARE };

/* Fail closed on an incomplete inventory. Use the count actually returned
 * by each second call and require a nonempty compute-capable queue family. */
static inline VkResult asif_compute_queue(VkInstance instance, enum AsIfDeviceKind kind,
                                          VkPhysicalDevice *device,
                                          VkPhysicalDeviceProperties *properties,
                                          uint32_t *family) {
    uint32_t count = 0;
    VkResult r = vkEnumeratePhysicalDevices(instance, &count, NULL);
    if (r != VK_SUCCESS) return r;
    if (!count) return VK_ERROR_INITIALIZATION_FAILED;
    VkPhysicalDevice *devices = calloc(count, sizeof(*devices));
    if (!devices) return VK_ERROR_OUT_OF_HOST_MEMORY;
    r = vkEnumeratePhysicalDevices(instance, &count, devices);
    if (r != VK_SUCCESS) {
        free(devices);
        return r;
    }
    for (uint32_t i = 0; i < count; ++i) {
        VkPhysicalDeviceProperties p;
        vkGetPhysicalDeviceProperties(devices[i], &p);
        if (p.apiVersion < VK_API_VERSION_1_1) continue;
        if (kind == ASIF_SOFTWARE && p.deviceType != VK_PHYSICAL_DEVICE_TYPE_CPU) continue;
        if (kind == ASIF_HARDWARE && p.deviceType != VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU &&
            p.deviceType != VK_PHYSICAL_DEVICE_TYPE_DISCRETE_GPU) continue;
        uint32_t n = 0;
        vkGetPhysicalDeviceQueueFamilyProperties(devices[i], &n, NULL);
        if (!n) continue;
        VkQueueFamilyProperties *queues = calloc(n, sizeof(*queues));
        if (!queues) {
            free(devices);
            return VK_ERROR_OUT_OF_HOST_MEMORY;
        }
        vkGetPhysicalDeviceQueueFamilyProperties(devices[i], &n, queues);
        for (uint32_t j = 0; j < n; ++j) {
            if (queues[j].queueCount && (queues[j].queueFlags & VK_QUEUE_COMPUTE_BIT)) {
                *device = devices[i];
                *properties = p;
                *family = j;
                free(queues);
                free(devices);
                return VK_SUCCESS;
            }
        }
        free(queues);
    }
    free(devices);
    return VK_ERROR_FEATURE_NOT_PRESENT;
}
#endif
