import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.store-subscription"],
	description: "Store subscriptions are not available in Svelte modules",
	kind: 'compile-error',
	error: { code: "store_invalid_subscription_module" }
});
