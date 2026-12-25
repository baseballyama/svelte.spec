import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored', 'async.expr.update'],
	description:
		'State read by a chunk of a style directive value that follows a chunk with an await is a dependency of the value',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>inc</button><div style="margin: 3px 4px;">x</div>',

	async test({ target, assert, tick }) {
		await tick();
		const div = target.querySelector('div');
		assert.equal(div.style.margin, '3px 4px');

		target.querySelector('button').click();
		await tick();
		await tick();
		assert.equal(div.style.margin, '3px 5px');
	}
});
