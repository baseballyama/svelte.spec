import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.static","scope.assign.import"],
	description: "An assignment target wrapped in an angle-bracket type assertion is checked as its operand",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "constant_assignment"}
});
