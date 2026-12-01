import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Passing a prop to $state() at the top level warns',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
