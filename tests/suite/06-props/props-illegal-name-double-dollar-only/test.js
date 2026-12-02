import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-name'],
	description: 'Boundary: the prop name $$ (exactly two dollar signs) starts with $$ and is rejected',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
