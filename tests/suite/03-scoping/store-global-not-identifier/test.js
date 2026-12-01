import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.global"],
	description: "A dollar reference whose store name is not an identifier is rejected (proposed expected failure: the reference accepts it and emits code that fails to load)",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "global_reference_invalid"}
});
