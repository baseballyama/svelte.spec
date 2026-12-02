import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.suspending.positions', 'async.expr.value'],
	description: 'Awaits in class: and style: directives are applied both on elements with and without spread attributes, on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<output><div class="one">one</div><div class="two">two</div><div style="color: red;" title="t">red</div><div style="color: blue;">blue</div></output>',

	async test({ assert, target, tick }) {
		await tick();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(
			output.innerHTML,
			'<div class="one">one</div><div class="two">two</div><div style="color: red;" title="t">red</div><div style="color: blue;">blue</div>'
		);
	}
});
