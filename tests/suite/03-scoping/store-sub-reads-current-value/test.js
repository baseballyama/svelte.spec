import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.value","store.sub.update"],
	description: "$name reads the current value of the store and updates when the store changes",
	kind: 'runtime',
	html: "<button>inc</button><output>1</output>",

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '2');
	}
});
