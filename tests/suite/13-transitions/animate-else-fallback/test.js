import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.else-fallback', 'animate.placement'],
	description: 'An animate directive in the {:else} fragment of a keyed each block with a single body element is accepted',
	kind: 'compile',
	warnings: []
});
