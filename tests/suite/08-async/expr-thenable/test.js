import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.value', 'async.expr.update'],
	description: 'An awaited thenable that is not a promise is resolved like a promise, on creation and on update',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>more</button><output>10</output>',

	async test({ assert, target, tick }) {
		await new Promise((r) => setTimeout(r, 10));
		await tick();
		const [more] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '10');

		more.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '10');
		await new Promise((r) => setTimeout(r, 10));
		await tick();
		assert.htmlEqual(output.innerHTML, '20');
	}
});
