/* Diagnostic build for a single RADV installation. Use a fresh directory.
 * Do not import on-disk binaries. The second pipeline uses only the bytes
 * just exported by this physical device in this process. */
#ifndef AS_IF_VULKAN_CAPTURE_H
#define AS_IF_VULKAN_CAPTURE_H

#include <openssl/evp.h>

static const char *const extensions[] = {
    VK_KHR_PIPELINE_BINARY_EXTENSION_NAME,
    VK_KHR_PIPELINE_EXECUTABLE_PROPERTIES_EXTENSION_NAME,
    VK_EXT_DESCRIPTOR_BUFFER_EXTENSION_NAME,
};

static void capture_api(void) {
    uint32_t version = 0;
    VK(vkEnumerateInstanceVersion(&version));
    require(version >= VK_API_VERSION_1_4, "Need a Vulkan 1.4 loader");
    printf("loader_api=%u\n", version);
}

static void capture_features(VkPhysicalDevice physical, VkDeviceCreateInfo *dc,
                             uint32_t family, uint32_t groups, uint32_t stride) {
    uint32_t count;
    VK(vkEnumerateDeviceExtensionProperties(physical, NULL, &count, NULL));
    require(count > 0 && count <= 4096, "Invalid extension count");
    VkExtensionProperties *properties = calloc(count, sizeof *properties);
    require(properties != NULL, "Cannot allocate extension list");
    VK(vkEnumerateDeviceExtensionProperties(physical, NULL, &count, properties));
    for (unsigned k = 0; k < sizeof extensions / sizeof *extensions; ++k) {
        uint32_t i = 0;
        while (i < count && strcmp(extensions[k], properties[i].extensionName)) ++i;
        require(i != count, extensions[k]);
        printf("%s=%u\n", extensions[k], properties[i].specVersion);
    }
    free(properties);
    VkPhysicalDeviceDescriptorBufferPropertiesEXT table = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DESCRIPTOR_BUFFER_PROPERTIES_EXT,
    };
    VkPhysicalDevicePipelineBinaryPropertiesKHR policy = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PIPELINE_BINARY_PROPERTIES_KHR, .pNext = &table,
    };
    VkPhysicalDeviceDriverProperties driver = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES, .pNext = &policy,
    };
    VkPhysicalDeviceProperties2 info = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &driver,
    };
    vkGetPhysicalDeviceProperties2(physical, &info);
    const VkPhysicalDeviceProperties *p = &info.properties;
    require(p->apiVersion >= VK_API_VERSION_1_4 && p->vendorID == 0x1002 &&
            p->deviceID == 0x13c0 && driver.driverID == VK_DRIVER_ID_MESA_RADV,
            "Expected RADV RAPHAEL_MENDOCINO with Vulkan 1.4");
    require(p->limits.maxComputeWorkGroupCount[0] >= groups &&
            p->limits.maxComputeWorkGroupSize[0] >= 64 &&
            p->limits.maxComputeWorkGroupInvocations >= 64 &&
            p->limits.maxStorageBufferRange >= stride*4 &&
            !(stride*4 % p->limits.minStorageBufferOffsetAlignment), "Unsupported dispatch layout");
    require(table.storageBufferDescriptorSize == 16 && table.maxResourceDescriptorBufferBindings &&
            table.resourceDescriptorBufferAddressSpaceSize >= stride*8+32 &&
            table.descriptorBufferAddressSpaceSize >= stride*8+32 &&
            table.maxResourceDescriptorBufferRange >= stride*8+32 &&
            table.descriptorBufferOffsetAlignment && !(256 % table.descriptorBufferOffsetAlignment),
            "Unsupported descriptor table");
    printf("device=%s\nvendor_id=%u\ndevice_id=%u\ndriver_id=%u\ndriver_name=%s\n"
           "driver_info=%s\ndriver_version=%u\ndevice_api=%u\nqueue_family=%u\n"
           "internal_cache=%u\nprefers_internal_cache=%u\n",
           p->deviceName, p->vendorID, p->deviceID, driver.driverID, driver.driverName,
           driver.driverInfo, p->driverVersion, p->apiVersion, family,
           policy.pipelineBinaryInternalCache, policy.pipelineBinaryPrefersInternalCache);

    /* The queried structures outlive the device creation call. */
    static VkPhysicalDeviceBufferDeviceAddressFeatures address = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_BUFFER_DEVICE_ADDRESS_FEATURES,
    };
    static VkPhysicalDeviceDescriptorBufferFeaturesEXT descriptors = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DESCRIPTOR_BUFFER_FEATURES_EXT, .pNext = &address,
    };
    static VkPhysicalDeviceMaintenance5Features f5 = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_MAINTENANCE_5_FEATURES, .pNext = &descriptors,
    };
    static VkPhysicalDevicePipelineBinaryFeaturesKHR binary = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PIPELINE_BINARY_FEATURES_KHR, .pNext = &f5,
    };
    static VkPhysicalDevicePipelineExecutablePropertiesFeaturesKHR query = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PIPELINE_EXECUTABLE_PROPERTIES_FEATURES_KHR,
        .pNext = &binary,
    };
    VkPhysicalDeviceFeatures2 features = {
        .sType = VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &query,
    };
    vkGetPhysicalDeviceFeatures2(physical, &features);
    require(binary.pipelineBinaries && query.pipelineExecutableInfo && f5.maintenance5 &&
            address.bufferDeviceAddress && descriptors.descriptorBuffer,
            "Missing Vulkan inspection or extended flag features");
    descriptors.descriptorBufferCaptureReplay = descriptors.descriptorBufferImageLayoutIgnored =
        descriptors.descriptorBufferPushDescriptors = VK_FALSE;
    address.bufferDeviceAddressCaptureReplay = address.bufferDeviceAddressMultiDevice = VK_FALSE;
    dc->pNext = &query;
    dc->enabledExtensionCount = sizeof extensions / sizeof *extensions;
    dc->ppEnabledExtensionNames = extensions;
}

static void save_image(const char *name, const void *data, size_t n) {
    FILE *out = fopen(name, "wbx");
    require(out && n && fwrite(data, n, 1, out) == 1 && !fclose(out), "Cannot save capture");
}

#define LOOKUP(api) \
    PFN_##api api = (PFN_##api)vkGetDeviceProcAddr(device, #api); \
    require(api != NULL, "Missing " #api)

/* Materialize the actual table at the end of the data buffer. This
 * also forces the VA into the descriptor address space on RADV. */
static VkDeviceAddress descriptor_table(VkDevice device, VkDescriptorSetLayout layout,
                                        VkBuffer buffer, void *table, uint32_t n,
                                        uint32_t stride, int record) {
    LOOKUP(vkGetDescriptorSetLayoutSizeEXT);
    LOOKUP(vkGetDescriptorSetLayoutBindingOffsetEXT);
    LOOKUP(vkGetDescriptorEXT);
    VkDeviceSize size;
    vkGetDescriptorSetLayoutSizeEXT(device, layout, &size);
    require(size == 32, "Unexpected descriptor layout size");
    VkBufferDeviceAddressInfo bi = {.sType = VK_STRUCTURE_TYPE_BUFFER_DEVICE_ADDRESS_INFO,
                                    .buffer = buffer};
    VkDeviceAddress base = vkGetBufferDeviceAddress(device, &bi);
    require(base && !(base % 256) && base <= UINT64_MAX-8*stride-32, "Unexpected buffer address");
    for (unsigned i = 0; i < 2; ++i) {
        VkDeviceSize offset;
        vkGetDescriptorSetLayoutBindingOffsetEXT(device, layout, i, &offset);
        require(offset == 16*i, "Unexpected descriptor slot");
        VkDescriptorAddressInfoEXT info = {
            .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_ADDRESS_INFO_EXT,
            .address = base + 4*stride*i, .range = 4*(i ? stride : n),
        };
        VkDescriptorGetInfoEXT get = {
            .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_GET_INFO_EXT, .type = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER,
            .data.pStorageBuffer = &info,
        };
        vkGetDescriptorEXT(device, &get, 16, (unsigned char *)table + offset);
    }
    if (record) {
        save_image("table.bin", table, size);
        printf("buffer_va=%llu\ntable_va=%llu\ncount=%u\nstride=%u\n",
               (unsigned long long)base, (unsigned long long)(base + 8*stride), n, stride);
    }
    return base + 8*stride;
}

static void bind_table(VkDevice device, VkCommandBuffer cmd, VkPipelineLayout layout,
                       VkDeviceAddress va) {
    LOOKUP(vkCmdBindDescriptorBuffersEXT);
    LOOKUP(vkCmdSetDescriptorBufferOffsetsEXT);
    VkDescriptorBufferBindingInfoEXT binding = {
        .sType = VK_STRUCTURE_TYPE_DESCRIPTOR_BUFFER_BINDING_INFO_EXT,
        .address = va, .usage = VK_BUFFER_USAGE_RESOURCE_DESCRIPTOR_BUFFER_BIT_EXT,
    };
    vkCmdBindDescriptorBuffersEXT(cmd, 1, &binding);
    vkCmdSetDescriptorBufferOffsetsEXT(cmd, VK_PIPELINE_BIND_POINT_COMPUTE,
                                       layout, 0, 1, &(uint32_t){0}, &(VkDeviceSize){0});
}

static void capture_executable(VkDevice device, VkPipeline pipeline, int replay) {
    LOOKUP(vkGetPipelineExecutablePropertiesKHR);
    LOOKUP(vkGetPipelineExecutableInternalRepresentationsKHR);
    VkPipelineInfoKHR info = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_INFO_KHR, .pipeline = pipeline,
    };
    VkPipelineExecutablePropertiesKHR p = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_PROPERTIES_KHR,
    };
    uint32_t n = 0;
    VK(vkGetPipelineExecutablePropertiesKHR(device, &info, &n, NULL));
    require(n == 1, "Expected one pipeline executable");
    VK(vkGetPipelineExecutablePropertiesKHR(device, &info, &n, &p));
    require(n == 1 && p.stages == VK_SHADER_STAGE_COMPUTE_BIT && p.subgroupSize == 64,
            "Expected one wave64 compute executable");
    const char *label = replay ? "replay" : "first";
    printf("%s_executable=%s\n%s_subgroup=%u\n", label, p.name, label, p.subgroupSize);
    VkPipelineExecutableInfoKHR exec = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_INFO_KHR, .pipeline = pipeline,
    };
    VkPipelineExecutableInternalRepresentationKHR reps[16] = {0};
    VK(vkGetPipelineExecutableInternalRepresentationsKHR(device, &exec, &n, NULL));
    require(n && n <= sizeof reps / sizeof *reps, "Invalid representation count");
    uint32_t count = n;
    for (uint32_t i = 0; i < n; ++i)
        reps[i].sType = VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_INTERNAL_REPRESENTATION_KHR;
    VK(vkGetPipelineExecutableInternalRepresentationsKHR(device, &exec, &n, reps));
    require(n == count, "Representation count changed");
    size_t sizes[16];
    for (uint32_t i = 0; i < n; ++i) {
        sizes[i] = reps[i].dataSize;
        require(sizes[i] && sizes[i] <= 16*1024*1024, "Invalid representation size");
        reps[i].pData = malloc(sizes[i]);
        require(reps[i].pData != NULL, "Representation allocation");
    }
    VK(vkGetPipelineExecutableInternalRepresentationsKHR(device, &exec, &n, reps));
    require(n == count, "Representation count changed");
    unsigned saved = 0;
    for (uint32_t i = 0; i < n; ++i) {
        require(reps[i].dataSize == sizes[i], "Representation size changed");
        printf("%s_representation_%u=%s\n", label, i, reps[i].name);
        if (reps[i].isText) {
            const char *text = reps[i].pData;
            require(!text[sizes[i]-1] && strlen(text)+1 == sizes[i], "Incomplete text");
            if (!strcmp(reps[i].name, "Assembly")) {
                save_image(replay ? "replay.dis" : "first.dis", text, sizes[i]);
                ++saved;
            } else if (!strcmp(reps[i].name, "ACO IR")) {
                save_image(replay ? "replay.aco" : "first.aco", text, sizes[i]);
            } else if (!strcmp(reps[i].name, "NIR Shader(s)")) {
                save_image(replay ? "replay.nir" : "first.nir", text, sizes[i]);
            }
        }
        free(reps[i].pData);
    }
    require(saved == 1, "Expected one assembly listing");
}

static void save_key(const char *name, const VkPipelineBinaryKeyKHR *key) {
    require(key->keySize && key->keySize <= sizeof key->key, "Unexpected binary key size");
    save_image(name, key->key, key->keySize);
}

static VkPipeline recreate(VkDevice device, VkPipeline pipeline, const VkComputePipelineCreateInfo *cc) {
    LOOKUP(vkGetPipelineKeyKHR);
    LOOKUP(vkCreatePipelineBinariesKHR);
    LOOKUP(vkGetPipelineBinaryDataKHR);
    LOOKUP(vkDestroyPipelineBinaryKHR);
    LOOKUP(vkReleaseCapturedPipelineDataKHR);
    VkPipelineBinaryKeyKHR key = {.sType = VK_STRUCTURE_TYPE_PIPELINE_BINARY_KEY_KHR};
    VK(vkGetPipelineKeyKHR(device, NULL, &key));
    save_key("global.key", &key);
    VkPipelineCreateInfoKHR source = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_CREATE_INFO_KHR, .pNext = (void *)cc,
    };
    VK(vkGetPipelineKeyKHR(device, &source, &key));
    save_key("pipeline.key", &key);

    VkPipelineBinaryCreateInfoKHR create = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_BINARY_CREATE_INFO_KHR, .pipeline = pipeline,
    };
    VkPipelineBinaryHandlesInfoKHR handles = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_BINARY_HANDLES_INFO_KHR,
    };
    VK(vkCreatePipelineBinariesKHR(device, &create, NULL, &handles));
    require(handles.pipelineBinaryCount == 1, "Expected one compute binary");
    VkPipelineBinaryKHR handle;
    handles.pPipelineBinaries = &handle;
    VK(vkCreatePipelineBinariesKHR(device, &create, NULL, &handles));
    require(handles.pipelineBinaryCount == 1 && handle, "Missing compute binary");
    VkPipelineBinaryDataInfoKHR info = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_BINARY_DATA_INFO_KHR, .pipelineBinary = handle,
    };
    size_t n = 0;
    VK(vkGetPipelineBinaryDataKHR(device, &info, &key, &n, NULL));
    require(n && n <= 16*1024*1024, "Invalid binary size");
    save_key("shader.key", &key);
    VkPipelineBinaryKeyKHR again = {.sType = VK_STRUCTURE_TYPE_PIPELINE_BINARY_KEY_KHR};
    void *data = malloc(n);
    require(data != NULL, "Pipeline binary allocation");
    size_t got = n;
    VK(vkGetPipelineBinaryDataKHR(device, &info, &again, &got, data));
    require(got == n && again.keySize == key.keySize && !memcmp(again.key, key.key, key.keySize),
            "Pipeline key or size changed");
    save_image("pipeline.bin", data, n);
    vkDestroyPipelineBinaryKHR(device, handle, NULL);
    VkReleaseCapturedPipelineDataInfoKHR release = {
        .sType = VK_STRUCTURE_TYPE_RELEASE_CAPTURED_PIPELINE_DATA_INFO_KHR, .pipeline = pipeline,
    };
    VK(vkReleaseCapturedPipelineDataKHR(device, &release, NULL));

    VkPipelineBinaryDataKHR payload = {.dataSize = n, .pData = data};
    VkPipelineBinaryKeysAndDataKHR keys = {
        .binaryCount = 1, .pPipelineBinaryKeys = &key, .pPipelineBinaryData = &payload,
    };
    create.pipeline = VK_NULL_HANDLE;
    create.pKeysAndDataInfo = &keys;
    handle = VK_NULL_HANDLE;
    VK(vkCreatePipelineBinariesKHR(device, &create, NULL, &handles));
    require(handles.pipelineBinaryCount == 1 && handle, "Failed to re-import binary");
    info.pipelineBinary = handle;
    void *copy_bytes = malloc(n);
    require(copy_bytes != NULL, "Round trip allocation");
    VK(vkGetPipelineBinaryDataKHR(device, &info, &again, &got, copy_bytes));
    require(got == n && again.keySize == key.keySize && !memcmp(again.key, key.key, key.keySize) &&
            !memcmp(copy_bytes, data, n), "Re-imported bytes differ");
    free(copy_bytes);
    free(data);
    VkPipelineBinaryInfoKHR binary = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_BINARY_INFO_KHR, .binaryCount = 1, .pPipelineBinaries = &handle,
    };
    VkPipelineCreateFlags2CreateInfo flags = {
        .sType = VK_STRUCTURE_TYPE_PIPELINE_CREATE_FLAGS_2_CREATE_INFO, .pNext = &binary,
        .flags = VK_PIPELINE_CREATE_2_CAPTURE_INTERNAL_REPRESENTATIONS_BIT_KHR |
                 VK_PIPELINE_CREATE_2_DESCRIPTOR_BUFFER_BIT_EXT,
    };
    VkComputePipelineCreateInfo copy = *cc;
    copy.pNext = &flags;
    copy.stage.module = VK_NULL_HANDLE;
    VkPipeline result;
    VK(vkCreateComputePipelines(device, VK_NULL_HANDLE, 1, &copy, NULL, &result));
    vkDestroyPipelineBinaryKHR(device, handle, NULL);
    return result;
}

struct capture_trace {
    FILE *log;
    EVP_MD_CTX *src;
    EVP_MD_CTX *dst;
    uint64_t checked;
};

static EVP_MD_CTX *begin_hash(void) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    require(ctx && EVP_DigestInit_ex(ctx, EVP_sha256(), NULL) == 1, "SHA-256 initialization");
    return ctx;
}

static void finish_hash(EVP_MD_CTX *ctx, const char *pipeline, const char *field) {
    unsigned char hash[EVP_MAX_MD_SIZE];
    unsigned n;
    require(EVP_DigestFinal_ex(ctx, hash, &n) == 1 && n == 32, "SHA-256 finalization");
    printf("%s_%s=", pipeline, field);
    for (unsigned i = 0; i < n; ++i) printf("%02x", (unsigned)hash[i]);
    printf("\n");
    EVP_MD_CTX_free(ctx);
}

static void trial(struct capture_trace *trace,
                  VkDevice device, VkQueue queue, VkCommandBuffer cmd, VkPipeline pipeline,
                  VkDescriptorSetLayout set_layout, VkPipelineLayout layout, VkBuffer buffer,
                  uint32_t *src, uint32_t stride, uint32_t n, int record, int all, uint32_t base) {
    uint32_t *dst = src + stride, *table = dst + stride;
    unsigned char saved[32];
    uint32_t groups = (n+63)/64 + 1;
    require(n && groups*64 <= stride, "Insufficient dispatch padding");
    for (uint32_t i = 0; i < groups*64; ++i) {
        src[i] = i >= n ? 0xbadabbad : all ? base+i : vector_word(i);
        dst[i] = 0xdeadbeef;
    }
    VkDeviceAddress va = descriptor_table(device, set_layout, buffer, table, n, stride, record);
    memcpy(saved, table, sizeof saved);
    VkCommandBufferBeginInfo start = {.sType = VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO};
    VK(vkBeginCommandBuffer(cmd, &start));
    vkCmdBindPipeline(cmd, VK_PIPELINE_BIND_POINT_COMPUTE, pipeline);
    bind_table(device, cmd, layout, va);
    const uint32_t fields[] = {n, groups, base, all};
    require(fwrite(fields, sizeof fields, 1, trace->log) == 1 &&
            fwrite(&va, sizeof va, 1, trace->log) == 1 &&
            fwrite(saved, sizeof saved, 1, trace->log) == 1, "Dispatch record");
    vkCmdDispatch(cmd, groups, 1, 1);
    VkMemoryBarrier barrier = {
        .sType = VK_STRUCTURE_TYPE_MEMORY_BARRIER, .srcAccessMask = VK_ACCESS_SHADER_WRITE_BIT,
        .dstAccessMask = VK_ACCESS_HOST_READ_BIT,
    };
    vkCmdPipelineBarrier(cmd, VK_PIPELINE_STAGE_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_HOST_BIT,
                         0, 1, &barrier, 0, NULL, 0, NULL);
    VK(vkEndCommandBuffer(cmd));
    VkSubmitInfo submit = {
        .sType = VK_STRUCTURE_TYPE_SUBMIT_INFO, .commandBufferCount = 1, .pCommandBuffers = &cmd,
    };
    VK(vkQueueSubmit(queue, 1, &submit, VK_NULL_HANDLE));
    VK(vkQueueWaitIdle(queue));
    require(!memcmp(saved, table, sizeof saved), "Descriptor table overwritten");
    for (uint32_t i = 0; i < groups*64; ++i) {
        uint32_t x = i >= n ? 0xbadabbad : all ? base+i : vector_word(i);
        uint32_t want = i >= n ? 0xdeadbeef : expected_bf16(x);
        if (src[i] != x || dst[i] != want) {
            fprintf(stderr, "n=%u lane=%u input=%08x source=%08x result=%08x expected=%08x\n",
                    n, i, x, src[i], dst[i], want);
            exit(1);
        }
    }
    if (record) {
        printf("groups=%u\n", groups);
        save_image("input.bin", src, groups*256);
        save_image("output.bin", dst, groups*256);
    }
    require(EVP_DigestUpdate(trace->src, src, n*4) == 1 &&
            EVP_DigestUpdate(trace->dst, dst, n*4) == 1, "SHA-256 active rows");
    trace->checked += n;
}

enum { chunk = 1 << 20 };

static void trials(VkDevice device, VkQueue queue, VkCommandBuffer cmd, VkPipeline pipeline,
                   VkDescriptorSetLayout set_layout, VkPipelineLayout layout, VkBuffer buffer,
                   uint32_t *src, uint32_t stride, int replay, int all) {
    const char *label = replay ? "replay" : "first";
    struct capture_trace trace = {
        .log = fopen(replay ? "replay.trace" : "first.trace", "wbx"),
        .src = begin_hash(), .dst = begin_hash(),
    };
    require(trace.log != NULL, "Cannot open dispatch record");
    /* Rotate through all partial-wave lengths, then cover both signs
     * and all retained halves, with an extra wholly inactive group. */
    for (unsigned n = 1; n <= 128; ++n)
        trial(&trace, device, queue, cmd, pipeline, set_layout, layout, buffer, src, stride, n, 0, 0, 0);
    trial(&trace, device, queue, cmd, pipeline, set_layout, layout, buffer, src, stride, vector_count,
          !replay, 0, 0);
    if (replay) save_image("replay.bin", src + stride, ((vector_count+63)/64+1)*256);
    if (all) {
        for (uint64_t i = 0; i < UINT64_C(1) << 32; i += chunk)
            trial(&trace, device, queue, cmd, pipeline, set_layout, layout, buffer, src, stride,
                  chunk, 0, 1, (uint32_t)i);
    }
    require(!fclose(trace.log), "Cannot close dispatch record");
    printf("%s_checked=%llu\n", label, (unsigned long long)trace.checked);
    finish_hash(trace.src, label, "input");
    finish_hash(trace.dst, label, "output");
}

#undef LOOKUP
#endif
