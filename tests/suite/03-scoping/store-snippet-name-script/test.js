import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global","scope.top-level-snippet"],
	description: "A top-level snippet does not make $foo in the instance script a store subscription",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "global_reference_invalid" }
});
