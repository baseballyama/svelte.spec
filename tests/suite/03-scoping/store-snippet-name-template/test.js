import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.scoped","scope.top-level-snippet"],
	description: "A top-level snippet is not in the instance scope: $foo in the template, where foo is a snippet, is a scoped subscription",
	kind: 'compile-error',
	error: { code: "store_invalid_scoped_subscription" }
});
