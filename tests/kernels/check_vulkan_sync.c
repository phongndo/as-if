/* Record the API arguments even when a coherent implementation happens to
 * expose writes without a dependency. This executable does not link Vulkan. */
#include "vulkan_sync.h"
#include <stdlib.h>

static VkPipelineStageFlags expected_stage;
static unsigned barriers;

VKAPI_ATTR void VKAPI_CALL vkCmdPipelineBarrier(
    VkCommandBuffer command, VkPipelineStageFlags src, VkPipelineStageFlags dst,
    VkDependencyFlags flags, uint32_t count, const VkMemoryBarrier *b,
    uint32_t buffers, const VkBufferMemoryBarrier *buffer,
    uint32_t images, const VkImageMemoryBarrier *image) {
    if (command || flags || count != 1 || !b || buffers || buffer || images || image ||
        b->sType != VK_STRUCTURE_TYPE_MEMORY_BARRIER || b->pNext ||
        expected_stage != src || barriers) abort();
    VkAccessFlags write = src == VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT ?
                           VK_ACCESS_SHADER_WRITE_BIT : VK_ACCESS_TRANSFER_WRITE_BIT;
    if (!(b->srcAccessMask & write) || !(dst & VK_PIPELINE_STAGE_HOST_BIT) ||
        !(b->dstAccessMask & VK_ACCESS_HOST_READ_BIT)) abort();
    if (src == VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT &&
        (!(dst & VK_PIPELINE_STAGE_TRANSFER_BIT) ||
         !(b->dstAccessMask & VK_ACCESS_TRANSFER_READ_BIT))) abort();
    if (src == VK_PIPELINE_STAGE_TRANSFER_BIT &&
        (!(dst & VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT) ||
         !(b->dstAccessMask & VK_ACCESS_SHADER_READ_BIT))) abort();
    ++barriers;
}

VKAPI_ATTR VkResult VKAPI_CALL vkEndCommandBuffer(VkCommandBuffer command) {
    if (barriers != 1 || command) abort();
    barriers = 0;
    return VK_ERROR_DEVICE_LOST;  // The wrapper must forward failures.
}

int main(void) {
    const VkPipelineStageFlagBits stages[] = {VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT,
                                             VK_PIPELINE_STAGE_TRANSFER_BIT};
    for (unsigned i = 0; i < 2; ++i) {
        expected_stage = stages[i];
        if (asif_end_storage_commands(VK_NULL_HANDLE, stages[i]) != VK_ERROR_DEVICE_LOST ||
            barriers != 0) return 1;
    }
    return 0;
}
