import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.log', 'debug.server'],
	description: 'With experimental.async, a debug tag whose argument is a const tag initialized with await logs the awaited value, on the client and on the server (ported from runtime-runes/async-debug-awaited-expression)',
	kind: 'runtime',
	compileOptions: { dev: true, runes: true, experimental: { async: true } },
	html: '',

	async test({ assert, logs, tick }) {
		for (let i = 0; i < 10 && logs.length === 0; i++) await tick();
		assert.deepEqual(logs, [{ data: 'works' }]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [{ data: 'works' }]);
	}
});
