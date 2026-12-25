import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.referenced-locally'],
	description: 'A derived declared and read in the getter function of a bind: directive warns state_referenced_locally, as in any other function',
	compileOptions: { runes: true },
	kind: 'compile-warning',
	warnings: ['state_referenced_locally', 'state_referenced_locally']
});
