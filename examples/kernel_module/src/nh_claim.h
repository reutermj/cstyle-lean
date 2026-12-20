/* SPDX-License-Identifier: MIT OR GPL-2.0 */
/*
 * What other modules call, written by hand. The types and nh_claim_core come from
 * nh_claim_api.h, which Lean generates.
 */
#pragma once

#include "nh_claim_api.h"

/* The status codes of nh_claim_core, as the spec declares them. */
#define NH_OK 0
#define NH_BUSY 1
#define NH_BAD_DEVICE 2

/*
 * Claims the first free core of device, 1 or 2, and on NH_OK writes its handle to *out. Handles
 * may only be compared: two claims that succeed hand out different ones. Safe to call from any
 * context that may sleep. out must not be NULL.
 */
nh_status nh_claim_core_locked(nh_device *device, nh_core **out);
