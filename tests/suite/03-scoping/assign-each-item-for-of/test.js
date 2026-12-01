import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.assign.each-item","scope.assign.patterns"],
	description: "The head of a for-of statement that assigns an each item is rejected in runes mode",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "each_item_invalid_assignment" }
});
