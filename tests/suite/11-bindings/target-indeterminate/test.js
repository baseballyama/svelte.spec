import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'bind:indeterminate on input is accepted',
	kind: 'compile',
	warnings: []
});
