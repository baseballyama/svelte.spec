import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.production", "state.dev.equality-operator"],
	description: "No state_proxy_equality_mismatch in production mode",
	kind: 'runtime',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [[false, false]]);
	}
});
