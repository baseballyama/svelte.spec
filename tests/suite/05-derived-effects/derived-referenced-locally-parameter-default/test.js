import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.referenced-locally'],
	description: 'A derived declared and read in a function in the default value of a parameter',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
