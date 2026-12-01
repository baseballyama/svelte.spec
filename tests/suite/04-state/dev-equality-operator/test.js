import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.equality-operator"],
	description: "Comparing a state proxy with the object it wraps warns in development mode; the result is unchanged",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: [
		'state_proxy_equality_mismatch',
		'state_proxy_equality_mismatch',
		'state_proxy_equality_mismatch',
		'state_proxy_equality_mismatch'
	],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[false, true, false, true, false, true]]);
	}
});
