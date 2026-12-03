import { defineTest } from '#harness';

const evaluated = ['', 'also', 'else-if 2', 'if 1', 'yes'];

export default defineTest({
	spec: ['async.expr.untaken-branch', 'async.ssr.await-render'],
	description: 'Async expressions in branches of an if block that are not selected, and else-if conditions after the selected branch, are not evaluated (observed through a log in the awaited function), so a rejected promise there causes no error; on the client and on the server',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: 'yes also',

	async test({ assert, target, tick, logs }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, 'yes also');
		// the two if blocks are evaluated concurrently: compare as a set
		assert.deepEqual([...logs].sort(), evaluated);
	},

	async testServer({ assert, logs }) {
		assert.deepEqual([...logs].sort(), evaluated);
	}
});
