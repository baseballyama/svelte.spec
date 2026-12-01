import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped"],
	description: "A top-level store shadowed by a local variable cannot be subscribed where it is shadowed",
	kind: 'compile-error',
	error: {code: "store_invalid_scoped_subscription"}
});
