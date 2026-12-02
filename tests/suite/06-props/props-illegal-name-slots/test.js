import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-name'],
	description: 'Destructuring the reserved name $$slots from $props() is rejected (ported from compiler-errors/runes-props-illegal-name-1)',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
