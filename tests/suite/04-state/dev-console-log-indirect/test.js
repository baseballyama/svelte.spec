import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.console-log-syntactic"],
	description: "console['log'](p) and a call through an alias of console.log do not emit console_log_state (development mode, client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeWarnings: [],

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(logs.length, 2);
	}
});
