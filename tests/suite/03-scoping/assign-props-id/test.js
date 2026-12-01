import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.props-id"],
	description: "Assigning the $props.id() binding is rejected even if declared with let",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
