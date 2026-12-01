import { defineTest } from '#harness';

export default defineTest({
	spec: ['effect.placement', 'effect.placement.ts'],
	description: 'A type assertion does not make an effect rune call in a declarator valid',
	kind: 'compile-error',
	error: { code: 'effect_invalid_placement' }
});
