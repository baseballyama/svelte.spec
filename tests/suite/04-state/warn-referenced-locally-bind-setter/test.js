import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'A state variable declared and read in the setter function of a bind: directive warns, as in any other function',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
