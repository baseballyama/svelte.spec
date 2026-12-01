import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.autofocus'],
	description: 'autofocus on dialog, on a direct child of dialog, or inside svelte:element is fine',
	kind: 'compile',
	warnings: []
});
