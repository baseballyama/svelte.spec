import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.placement'],
	description: '$effect in a default value of an each context pattern',
	kind: 'compile-error',
	error: { code: 'effect_invalid_placement' }
});
