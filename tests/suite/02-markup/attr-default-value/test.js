import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.default-value"],
	description: "defaultValue sets the default without changing the current value",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"runes":true},
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const input = target.querySelector('input');
		assert.equal(input.value, 'v');
		assert.equal(input.defaultValue, 'x');
		button.click();
		flushSync();
		assert.equal(input.value, 'v');
		assert.equal(input.defaultValue, 'y');
	}
});
