import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.context-restored'],
	description: "State read when an awaited value is converted by a compound assignment is a dependency of the $derived expression",
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>change</button><output>1000</output>',

	async test({ target, assert, tick }) {
		await tick();
		const output = target.querySelector('output');
		assert.htmlEqual(output.innerHTML, "1000");

		target.querySelector('button').click();
		await tick();
		await tick();
		assert.htmlEqual(output.innerHTML, "900");
	}
});
