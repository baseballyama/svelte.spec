import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.selected"],
	description: "The selected attribute of option is added and removed with its value",
	kind: "runtime",
	compileOptions: {"runes":true},
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const [, b] = target.querySelectorAll('option');
		assert.ok(!b.hasAttribute('selected'));
		button.click();
		flushSync();
		assert.ok(b.hasAttribute('selected'));
		assert.equal(target.querySelector('select').value, 'b');
		button.click();
		flushSync();
		assert.ok(!b.hasAttribute('selected'));
	}
});
