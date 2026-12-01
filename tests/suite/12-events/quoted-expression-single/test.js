import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attr.quoted", "event.early.invalid-handler"],
	description: "onclick='{handler}' (single quotation marks) behaves like onclick={handler}",
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>add</button><output>0</output>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '1');
	}
});
