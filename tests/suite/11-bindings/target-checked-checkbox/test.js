import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.checked-type'],
	description: 'bind:checked on a checkbox is accepted',
	kind: 'compile',
	warnings: []
});
