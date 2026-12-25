import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored', 'async.derived.rerun'],
	description:
		'State read synchronously by a function called with an awaited argument is a dependency of the template expression or $derived expression that contains the call',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>b</button><p>11</p><p>12</p>',

	async test({ target, assert, tick }) {
		await tick();
		await tick();
		const [d, t] = target.querySelectorAll('p');
		assert.deepEqual([d.textContent, t.textContent], ['11', '12']);

		target.querySelector('button').click();
		await tick();
		await tick();
		assert.deepEqual([d.textContent, t.textContent], ['12', '13']);
	}
});
