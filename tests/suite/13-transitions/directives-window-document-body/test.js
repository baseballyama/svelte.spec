import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.duplicate', 'transition.conflict', 'animate.placement', 'animate.duplicate', 'animate.missing-key'],
	description: 'The rules for the placement and the combination of transition and animate directives apply to regular elements and svelte:element, not to svelte:window, svelte:document and svelte:body',
	kind: 'compile',
	warnings: []
});
