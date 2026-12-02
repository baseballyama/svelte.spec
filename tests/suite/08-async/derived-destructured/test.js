import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.value', 'async.derived.rerun'],
	description: 'An async derived declared with an object or array destructuring pattern gives each name its part of the fulfilled value, and updates when its dependencies change',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>increment</button><output>1 1 1 1 2</output>',

	async test({ assert, target, tick }) {
		await tick();
		const [increment] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '1 1 1 1 2');

		increment.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '2 4 8 2 3');
	}
});
