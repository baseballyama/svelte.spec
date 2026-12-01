import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.props-id","scope.assign.patterns"],
	description: "A destructuring assignment to the $props.id() binding is rejected (proposed expected failure: the reference checks only whole-identifier targets)",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
