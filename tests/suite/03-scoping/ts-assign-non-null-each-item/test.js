import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.static","scope.assign.each-item"],
	description: "An each item wrapped in a non-null assertion is checked as the each item",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "each_item_invalid_assignment"}
});
