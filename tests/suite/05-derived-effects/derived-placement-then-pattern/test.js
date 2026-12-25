import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.invalid'],
	description: '$derived in a default value of a then pattern',
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
