import { defineTest } from '#harness';

export default defineTest({
	spec: ["decl.warn.referenced-locally"],
	description: "A read of a $state.raw binding (even with an object argument) in a declaration tag initializer of the same fragment emits state_referenced_locally",
	kind: 'compile-warning',
	warnings: ["state_referenced_locally"]
});
