import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.bind"],
	description: "bind: to a store subscription calls set",
	kind: 'runtime',

	test({ target, assert, flushSync, logs, window }) {
		const input = target.querySelector('input');
		assert.equal(input.value, 'a');
		input.value = 'b';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.htmlEqual(target.querySelector('p').innerHTML, 'b');
		assert.equal(logs.at(-1), 'b');
	}
});
