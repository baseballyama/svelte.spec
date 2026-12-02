import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.value'],
	description: 'Awaited null and undefined render as empty text and remove an attribute, other non-promise values (0, the empty string, NaN, non-ASCII text) are rendered as their string value',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<output><span></span><span></span><span>0</span><span></span><span>NaN</span><span>日本語 ✓</span><span>a</span><span>b</span></output>',

	async test({ assert, target, tick }) {
		await tick();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(
			output.innerHTML,
			'<span></span><span></span><span>0</span><span></span><span>NaN</span><span>日本語 ✓</span><span>a</span><span>b</span>'
		);
	}
});
