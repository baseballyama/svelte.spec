import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored', 'async.derived.rerun'],
	description: 'An async derived depends on state read before and after an await in its expression',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>a</button><button>b</button><p>11</p>',

	async test({ assert, target, tick }) {
		await tick();
		const [a, b] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(p.innerHTML, '11');

		a.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '12');

		b.click();
		await tick();
		assert.htmlEqual(p.innerHTML, '13');
	}
});
