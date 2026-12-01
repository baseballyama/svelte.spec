import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.placement', 'legacy.fragment.slot'],
	description: 'svelte:fragment may be a direct child of svelte:component',
	kind: 'runtime',
	html: '<b>x</b>'
});
