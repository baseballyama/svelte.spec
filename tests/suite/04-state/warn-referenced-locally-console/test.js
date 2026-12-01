import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "The same reference as argument of an ordinary call (console.log) warns state_referenced_locally",
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
