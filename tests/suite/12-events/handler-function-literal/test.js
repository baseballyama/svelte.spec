import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.handler.function"],
	description: "A function expression handler is called with the event",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'click');
	}
});
