import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression', 'bind.syntax.shorthand'],
	description: 'bind:this without a value is rejected on a component: this is not an identifier reference',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
