import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.misplaced-scope'],
	description: 'scope on th or svelte:element is fine',
	kind: 'compile',
	warnings: []
});
