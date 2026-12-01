import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.ignore'],
	description: 'A svelte-ignore comment suppresses the listed a11y code for the next element',
	kind: 'compile',
	warnings: []
});
