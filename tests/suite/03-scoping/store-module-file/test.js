import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.module-file"],
	description: "A store subscription in a module is rejected",
	kind: 'compile-error',
	error: {code: "store_invalid_subscription_module"}
});
