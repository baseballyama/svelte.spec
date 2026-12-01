import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global"],
	description: "A store subscription to an undeclared lowercase name in the template is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "global_reference_invalid"}
});
