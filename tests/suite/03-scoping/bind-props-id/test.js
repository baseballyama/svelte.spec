import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.props-id"],
	description: "Binding to the $props.id() binding is rejected with constant_assignment",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
