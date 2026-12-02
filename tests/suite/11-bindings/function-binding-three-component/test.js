import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.function-arity'],
	description: 'A sequence expression with three operands is rejected as the binding expression of a component prop binding',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
