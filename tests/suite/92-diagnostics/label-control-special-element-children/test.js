import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.label-control'],
	description: 'svelte:component and svelte:self are not labelable descendants themselves, but their children are searched: an input inside them associates the label (legacy mode)',
	kind: 'compile',
	warnings: []
});
