import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution'],
	description: 'A parameter default resolves in the parameter scope, not in the function body, so it sees the outer binding even when the body declares the same name',
	kind: 'runtime',

	test({ assert, logs }) {
		assert.deepEqual(logs, [42, 43]);
	}
});
