import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.warn.referenced-locally'],
	description: 'Reading a prop at the top level of the instance script warns',
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
