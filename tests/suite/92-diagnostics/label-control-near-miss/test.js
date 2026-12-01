import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'for, labelable descendants at any depth, components, render tags, svelte:element and spreads suppress the warning',
	kind: 'compile',
	warnings: []
});
