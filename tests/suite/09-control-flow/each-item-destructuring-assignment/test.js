import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.context-bindings","scope.assign.each-item"],
	description: "Reassigning the each context with a destructuring assignment is a reassignment and must be rejected (reference bug: accepted)",
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
