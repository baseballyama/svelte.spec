import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.value', 'async.ssr.await-render'],
	description: 'Each item of an each block whose expression awaits can itself be awaited in the body',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '123',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '123');
	}
});
