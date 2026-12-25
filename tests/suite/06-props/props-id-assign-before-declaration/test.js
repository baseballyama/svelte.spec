import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.early.constant', 'scope.assign.props-id'],
	description: 'An assignment to the $props.id() binding in a function that precedes the declaration is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
