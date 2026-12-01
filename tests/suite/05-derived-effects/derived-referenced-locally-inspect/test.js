import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.referenced-locally'],
	description: 'Reading a derived inside the arguments of $inspect does not warn state_referenced_locally',
	kind: 'compile',
	compileOptions: { dev: true },
	warnings: []
});
