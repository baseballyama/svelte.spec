import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global"],
	description: "A store subscription to an undeclared lowercase name is rejected",
	kind: 'compile-error',
	error: {code: "global_reference_invalid"}
});
