import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.context-bindings","scope.assign.each-item"],
	description: "Binding to the each context is rejected with each_item_invalid_assignment",
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
