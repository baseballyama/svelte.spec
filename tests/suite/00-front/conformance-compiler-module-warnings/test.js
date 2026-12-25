import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.warnings'],
	description: 'The compile warnings that this document requires for a Svelte module are reported',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
