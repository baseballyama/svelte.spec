import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.untaken-branch'],
	description: 'Async const tags in branches of an if block that are not selected are not evaluated (observed through a log in the awaited function); the one in the selected else branch is',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '3',

	async test({ assert, target, tick, logs }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '3');
		assert.deepEqual(logs, [3]);
	},

	async testServer({ assert, logs }) {
		assert.deepEqual(logs, [3]);
	}
});
