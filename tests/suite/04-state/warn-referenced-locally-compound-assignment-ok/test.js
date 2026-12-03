import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'Near miss: the left operand of a compound assignment and the operand of an update expression are not reads for state_referenced_locally',
	kind: 'compile',
	warnings: []
});
