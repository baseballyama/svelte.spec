import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.illegal-member'],
	description: 'rest.$$slots in a function that precedes the props declaration is rejected',
	kind: 'compile-error',
	error: { code: 'props_illegal_name' }
});
