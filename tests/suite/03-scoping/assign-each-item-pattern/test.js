import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.each-item","scope.assign.patterns"],
	description: "In runes mode a destructuring assignment to an each item is rejected (reference defect: not detected)",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "each_item_invalid_assignment"}
});
