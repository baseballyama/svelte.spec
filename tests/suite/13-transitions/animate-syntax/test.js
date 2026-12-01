import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.syntax', 'animate.placement'],
	description: 'An animate directive on the only element of a keyed each block, with value, modifiers and quoted value, is accepted',
	kind: 'compile',
	warnings: []
});
