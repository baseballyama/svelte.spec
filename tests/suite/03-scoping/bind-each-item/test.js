import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.each-item"],
	description: "In runes mode binding to an each item is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "each_item_invalid_assignment"}
});
