import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.shorthand', 'bind.early.unresolved'],
	description: 'A bind directive without a value whose name is a reserved word names no binding and is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_value' }
});
