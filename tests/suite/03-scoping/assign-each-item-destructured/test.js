import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.each-item"],
	description: "In runes mode assigning a destructured each context name is rejected",
	kind: 'compile-error',
	compileOptions: {runes: true},
	error: {code: "each_item_invalid_assignment"}
});
