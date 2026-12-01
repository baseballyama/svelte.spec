import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.valid"],
	description: "let, const and var declarations, destructuring, nested functions and blocks, and for initializers accept $state and $state.raw",
	kind: 'compile'
});
