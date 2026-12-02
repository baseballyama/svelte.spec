import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.value', 'async.expr.context-restored', 'async.expr.update'],
	description: 'An expression with several awaits, including an await in the operand of another await, takes the final value, and depends on state read in every segment',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>a</button><button>b</button><output>11 10</output>',

	async test({ assert, target, tick }) {
		await tick();
		const [a, b] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '11 10');

		b.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '12 11');

		a.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '13 22');
	}
});
