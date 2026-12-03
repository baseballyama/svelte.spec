import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.invalid'],
	description: 'A constructor assignment to this[`t`], whose computed key is a template literal and not a literal, is not a valid placement for $derived',
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
