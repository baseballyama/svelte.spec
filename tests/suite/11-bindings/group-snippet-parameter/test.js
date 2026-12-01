import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.group-snippet'],
	description: 'bind:group whose expression is rooted in a snippet parameter is rejected',
	kind: 'compile-error',
	error: { code: 'bind_group_invalid_snippet_parameter' }
});
