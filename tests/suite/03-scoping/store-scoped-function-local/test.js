import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped"],
	description: "A store declared inside a function cannot be subscribed",
	kind: 'compile-error',
	error: {code: "store_invalid_scoped_subscription"}
});
