import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.value'],
	description: 'Const tags with await (including destructuring, const tags that depend on earlier async const tags, and const tags inside snippets, if blocks and each blocks) take the fulfilled values',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<output><h1>Hello, world!</h1> 01234 5 sync 6 5 0</output>',

	async test({ assert, target, tick }) {
		await tick();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<h1>Hello, world!</h1> 01234 5 sync 6 5 0');
	}
});
