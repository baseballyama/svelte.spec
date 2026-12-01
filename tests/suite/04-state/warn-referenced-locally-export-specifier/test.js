import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.variable.reassigned-export-specifier", "state.warn.referenced-locally"],
	description: "An export specifier of the instance script marks the state variable as reassigned, so a later same-function read of a $state({}) variable warns",
	kind: 'compile-warning',
	warnings: ['state_referenced_locally']
});
