import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.warn.referenced-locally"],
	description: "An identifier in a destructuring assignment pattern or a for...of target counts as a read and warns",
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally']
});
