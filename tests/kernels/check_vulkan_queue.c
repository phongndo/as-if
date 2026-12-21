/* Synthetic inventories. No driver required. */
#include "vulkan_queue.h"
#include <stdint.h>

static uint32_t inventory, families, available;
static int incomplete;

VKAPI_ATTR VkResult VKAPI_CALL vkEnumeratePhysicalDevices(
    VkInstance instance, uint32_t *n, VkPhysicalDevice *out) {
    if (instance) abort();
    if (out) {
        if (*n != inventory) abort();
        if (incomplete) return VK_INCOMPLETE;
        for (uint32_t i = 0; i < *n; ++i) out[i] = (VkPhysicalDevice)(uintptr_t)(i + 1);
    }
    *n = inventory;
    return VK_SUCCESS;
}

VKAPI_ATTR void VKAPI_CALL vkGetPhysicalDeviceProperties(
    VkPhysicalDevice pd, VkPhysicalDeviceProperties *p) {
    *p = (VkPhysicalDeviceProperties){
        .apiVersion = VK_API_VERSION_1_1,
        .deviceType = (uintptr_t)pd == 1 ? VK_PHYSICAL_DEVICE_TYPE_CPU :
                                          VK_PHYSICAL_DEVICE_TYPE_INTEGRATED_GPU,
    };
}

VKAPI_ATTR void VKAPI_CALL vkGetPhysicalDeviceQueueFamilyProperties(
    VkPhysicalDevice pd, uint32_t *n, VkQueueFamilyProperties *out) {
    if (out) {
        if (*n != families) abort();
        for (uint32_t i = 0; i < *n; ++i) {
            int compute = i + 1 == families && (uintptr_t)pd == inventory;
            out[i] = (VkQueueFamilyProperties){
                .queueFlags = compute ? VK_QUEUE_COMPUTE_BIT : VK_QUEUE_TRANSFER_BIT,
                .queueCount = available,
            };
        }
    }
    *n = families;
}

static void check(enum AsIfDeviceKind kind, VkResult expected) {
    VkPhysicalDevice pd = VK_NULL_HANDLE;
    VkPhysicalDeviceProperties props;
    uint32_t family = UINT32_MAX;
    if (asif_compute_queue(VK_NULL_HANDLE, kind, &pd, &props, &family) != expected) abort();
    if (expected == VK_SUCCESS) {
        if ((uintptr_t)pd != inventory || family != families - 1) abort();
    } else if (pd || family != UINT32_MAX) abort();
}

int main(void) {
    check(ASIF_ANY, VK_ERROR_INITIALIZATION_FAILED);
    inventory = 9;
    incomplete = 1;
    check(ASIF_ANY, VK_INCOMPLETE);
    incomplete = 0;
    check(ASIF_ANY, VK_ERROR_FEATURE_NOT_PRESENT);
    families = 17;
    check(ASIF_ANY, VK_ERROR_FEATURE_NOT_PRESENT);
    available = 1;
    check(ASIF_SOFTWARE, VK_ERROR_FEATURE_NOT_PRESENT);
    check(ASIF_ANY, VK_SUCCESS);
    check(ASIF_HARDWARE, VK_SUCCESS);
    inventory = 1;
    check(ASIF_HARDWARE, VK_ERROR_FEATURE_NOT_PRESENT);
    check(ASIF_SOFTWARE, VK_SUCCESS);
    return 0;
}
