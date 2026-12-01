import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.equality-array-methods"],
	description: "includes, indexOf and lastIndexOf that miss a value whose proxy is in the array warn in development mode",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: ['state_proxy_equality_mismatch', 'state_proxy_equality_mismatch', 'state_proxy_equality_mismatch'],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs.at(-1), [false, -1, -1, true]);
	}
});
