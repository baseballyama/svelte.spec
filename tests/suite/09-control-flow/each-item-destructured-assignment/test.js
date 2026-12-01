import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.context-bindings","scope.assign.each-item"],
	description: "Assigning to an identifier declared by a destructuring context is rejected",
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
