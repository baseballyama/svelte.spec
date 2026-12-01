import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-name'],
	description: 'A prop name starting with $$ written as a string literal key is rejected (proposed expected failure: the reference only checks identifier keys)',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
