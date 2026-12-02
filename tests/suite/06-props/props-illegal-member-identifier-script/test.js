import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-member'],
	description: 'Accessing $$slots on the identifier-form props object in the instance script is rejected (ported from compiler-errors/runes-props-illegal-name-2)',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
