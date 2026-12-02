import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.untaken-branch', 'async.ssr.await-render'],
	description: 'Awaits in a branch of an if block that is not selected are not evaluated, so a rejected promise there causes no error, on the client and on the server',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: 'yes also',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, 'yes also');
	}
});
