import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.redundant-role.nested'],
	description: 'Only the nearest element ancestor counts; blocks are skipped; svelte:element is assumed to be fine',
	kind: 'compile',
	warnings: []
});
