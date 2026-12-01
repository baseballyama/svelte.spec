import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.invalid'],
	description: 'A constructor assignment this.x = $derived(...) that is the argument of a return statement is rejected (proposed expected failure: the reference accepts it, see 04-state/placement-constructor-return)',
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
