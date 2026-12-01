import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global"],
	description: "A dollar reference whose store name is not an identifier is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "global_reference_invalid"}
});
