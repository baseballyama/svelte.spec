import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped"],
	description: "A declaration tag cannot be subscribed, even at the top level of the template",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "store_invalid_scoped_subscription"}
});
