import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'A member expression whose innermost object is a call expression is rejected also for bind:this',
	kind: 'compile-error',
	error: { code: 'bind_invalid_expression' }
});
