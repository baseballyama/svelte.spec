import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.store-subscription"],
	description: "A reference $s where s is a top-level function declaration",
	kind: 'compile-error',
	error: { code: "store_invalid_subscription_module" }
});
