import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.referenced-locally'],
	description: 'Reads of a derived in a class field initializer, in the arguments of $state, $state.snapshot and $effect.root, and reads of a destructured derived variable, at the declaration depth, warn state_referenced_locally',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally', 'state_referenced_locally', 'state_referenced_locally', 'state_referenced_locally']
});
