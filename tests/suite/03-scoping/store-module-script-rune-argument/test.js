import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.module-script"],
	description: "A store subscription in the module script is rejected even as a rune argument (reference defect: not detected)",
	kind: 'compile-error',
	error: {code: "store_invalid_subscription"}
});
