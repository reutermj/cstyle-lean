/* SPDX-License-Identifier: MIT */
/*
 * What other modules call, written by hand. The types, the status codes and nh_claim_core come
 * from CStyleTest/Claim.h, which Lean generates.
 */
#pragma once

#include "CStyleTest/Claim.h"

/*
 * Claims the first free core of device, 1 or 2, and on NH_OK writes its handle to *out. Handles
 * may only be compared: two successful claims on the same device hand out different handles
 * (prop_claims_are_exclusive). Nothing is promised about handles of different devices. Safe to
 * call from any context that may sleep. out must not be NULL.
 *
 * Call this, not nh_claim_core, which CStyleTest/Claim.h declares too: the module does not export
 * it, and calls of it would not be serialized.
 */
nh_status nh_claim_core_locked(nh_device *device, nh_core **out);
