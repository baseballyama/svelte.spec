import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored'],
	description: 'State read after an await inside a template expression is a dependency of the expression',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>b</button><p>11</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [b] = target.querySelectorAll('button');
		assert.htmlEqual(target.querySelector('p').innerHTML, '11');

		b.click();
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '12');
	}
});
