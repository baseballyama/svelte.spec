import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content', 'a11y.consider-explicit-label'],
	description: 'Near miss of content-svelte-element-empty: a svelte:element child with text is content',
	kind: 'compile',
	warnings: []
});
