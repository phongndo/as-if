#ifndef ASIF_VULKAN_SYNC_H
#define ASIF_VULKAN_SYNC_H

#include <vulkan/vulkan.h>

/* These harnesses submit to one compute queue, wait for completion and use
 * host-coherent memory for readback. The queue wait alone is insufficient
 * for visibility. Later submissions can also consume or reuse the buffer.
 * Order this after any final device timestamp. */
static inline VkResult asif_end_storage_commands(VkCommandBuffer command,
                                                  VkPipelineStageFlagBits producer) {
    VkMemoryBarrier memory = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER,
        .srcAccessMask = producer == VK_PIPELINE_STAGE_TRANSFER_BIT
                             ? VK_ACCESS_TRANSFER_WRITE_BIT : VK_ACCESS_SHADER_WRITE_BIT,
        .dstAccessMask = VK_ACCESS_HOST_READ_BIT |
                         VK_ACCESS_SHADER_READ_BIT | VK_ACCESS_SHADER_WRITE_BIT |
                         VK_ACCESS_TRANSFER_READ_BIT | VK_ACCESS_TRANSFER_WRITE_BIT,
    };
    VkPipelineStageFlags consumers = VK_PIPELINE_STAGE_HOST_BIT |
                                      VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT |
                                      VK_PIPELINE_STAGE_TRANSFER_BIT;
    vkCmdPipelineBarrier(command, producer, consumers, 0, 1, &memory, 0, NULL, 0, NULL);
    return vkEndCommandBuffer(command);
}
#endif
