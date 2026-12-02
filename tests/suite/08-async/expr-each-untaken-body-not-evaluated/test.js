import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.untaken-branch', 'async.ssr.await-render'],
	description: 'Awaits in the body of an each block over an empty collection are not evaluated, and awaits in its else branch are evaluated; awaits in the else branch of a non-empty each block are not evaluated',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '4 each',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '4 each');
	}
});
