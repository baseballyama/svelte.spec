import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'A state variable declared and read in a function in the default value of a parameter',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
