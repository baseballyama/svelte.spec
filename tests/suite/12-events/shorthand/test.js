import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.shorthand"],
	description: "The shorthand {onclick} attaches the declared function",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>add</button><output>0</output>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '2');
	}
});
