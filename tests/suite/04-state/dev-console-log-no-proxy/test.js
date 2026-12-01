import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.console-log-no-proxy"],
	description: "Logging values that are not state proxies does not warn",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[1, { b: 1 }, { a: 1 }]]);
	}
});
