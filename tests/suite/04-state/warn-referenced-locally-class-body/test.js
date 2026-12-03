import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "A class field initializer and a class static block are not functions, so references there warn",
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally']
});
