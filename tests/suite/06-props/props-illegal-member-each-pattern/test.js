import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-member'],
	description: 'props.$$x in a default value of the pattern of an each block is rejected',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
