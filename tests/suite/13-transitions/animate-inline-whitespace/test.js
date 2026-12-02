import { defineTest } from '#harness';

// ported from svelte/tests/validator/samples/animation-each-with-whitespace
export default defineTest({
	spec: ['animate.placement'],
	description: 'White space on the same line around the animated element of a keyed each block is not a significant node',
	kind: 'compile',
	warnings: []
});
