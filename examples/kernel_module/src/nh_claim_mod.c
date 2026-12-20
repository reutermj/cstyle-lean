// SPDX-License-Identifier: MIT
/*
 * The kernel side of nh_claim_core, written by hand. nh_claim_impl.c, printed from the proved
 * implementation, has no lock: its proofs are about calls made one at a time. This file
 * serializes them and exports the result to other modules.
 */
#include <linux/module.h>
#include <linux/mutex.h>

#include "nh_claim.h"

static DEFINE_MUTEX(nh_claim_lock);

nh_status nh_claim_core_locked(nh_device *device, nh_core **out)
{
	nh_status status;

	mutex_lock(&nh_claim_lock);
	status = nh_claim_core(device, out);
	mutex_unlock(&nh_claim_lock);
	return status;
}
EXPORT_SYMBOL_GPL(nh_claim_core_locked);

MODULE_DESCRIPTION("Hands out a device's cores, from an implementation proved in Lean");
/*
 * The code is MIT, like the rest of the repository. The kernel has no MODULE_LICENSE string for
 * MIT alone: "Dual MIT/GPL" is the one that says MIT, and EXPORT_SYMBOL_GPL needs a GPL-compatible
 * licence.
 */
MODULE_LICENSE("Dual MIT/GPL");
