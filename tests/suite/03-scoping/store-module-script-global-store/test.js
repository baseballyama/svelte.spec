import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.module-script","store.sub.global"],
	description: "A subscription to a global store in the module script is rejected",
	kind: 'compile-error',
	error: {code: "store_invalid_subscription"}
});
