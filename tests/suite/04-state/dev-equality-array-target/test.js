import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.equality-operator", "state.dev.equality-array-methods"],
	description: "Comparing an array state proxy with the array it was created from, and searching for that array in an array containing the proxy, warn in development mode (proposed expected failure of the reference implementation; client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeWarnings: ['state_proxy_equality_mismatch', 'state_proxy_equality_mismatch'],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[false, false]]);
	}
});
