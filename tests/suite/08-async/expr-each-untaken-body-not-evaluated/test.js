import { defineTest } from '#harness';

const evaluated = ['else of empty each', 'item a', 'item b'];

export default defineTest({
	spec: ['async.expr.untaken-branch', 'async.ssr.await-render'],
	description: 'Async expressions in the body of an each block over an empty collection are not evaluated while those of its else branch are; those in the else branch of a non-empty each block are not evaluated (observed through a log in the awaited function, so a rejected promise there causes no error); on the client and on the server',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: 'else of empty each <span>item a</span><span>item b</span>',

	async test({ assert, target, tick, logs }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, 'else of empty each <span>item a</span><span>item b</span>');
		// logs other than strings (the empty array) are the each expression itself
		assert.deepEqual(logs.filter((l) => typeof l === 'string').sort(), evaluated);
	},

	async testServer({ assert, logs }) {
		assert.deepEqual(logs.filter((l) => typeof l === 'string').sort(), evaluated);
	}
});
