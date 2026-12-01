import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Reading the identifier-form props object at the top level warns',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
