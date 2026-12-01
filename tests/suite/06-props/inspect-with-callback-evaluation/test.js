import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.with.callback-evaluation', 'inspect.server.with'],
	description: 'On the client the callback expression is evaluated after the inspected expressions on every invocation; on the server it is evaluated once, first',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		// the inspected expressions may be evaluated additional times (Annex E), so only check
		// the callback invocations and that each is directly preceded by an evaluation of them
		assert.deepEqual(
			logs.filter((entry) => entry !== 'inspected expression'),
			['callback expression', ['init', 0], 'callback expression', ['update', 1]]
		);
		logs.forEach((entry, i) => {
			if (entry === 'callback expression') assert.equal(logs[i - 1], 'inspected expression');
		});
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['callback expression', 'inspected expression', ['init', 0]]);
	}
});
