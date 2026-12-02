import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'The binding expression rules apply to bindings on components as well',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
