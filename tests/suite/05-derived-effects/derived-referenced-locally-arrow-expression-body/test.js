import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.referenced-locally'],
	description: 'A derived declared and read in a function inside an arrow function whose body is an expression',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
