import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.static","scope.assign.const"],
	description: "An assignment target wrapped in an as expression is checked as its operand",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
