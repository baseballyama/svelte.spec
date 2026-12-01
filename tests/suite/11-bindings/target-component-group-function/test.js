import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.group-function'],
	description: 'bind:group with a getter/setter pair is rejected on components too',
	kind: 'compile-error',
	error: { code: 'bind_group_invalid_expression' }
});
