import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally-props-fallback", "state.warn.referenced-locally"],
	description: "The same fallback in the destructuring of a plain object warns",
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
