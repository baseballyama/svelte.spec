import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.early.identifier'],
	description: '$props() assigned to an array pattern is rejected',
	kind: 'compile-error',
	error: { code: 'props_invalid_identifier' }
});
