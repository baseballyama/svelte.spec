import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored', 'async.expr.update'],
	description: 'State read by the `then` getter of a thenable awaited after another await of the same expression is a dependency of the expression',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>a</button><button>b</button><p>1 1</p>',

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		const [a, b] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		assert.equal(p.textContent, '1 1');
		a.click();
		await tick();
		assert.equal(p.textContent, '2 1');
		b.click();
		await tick();
		assert.equal(p.textContent, '2 2');
	}
});
