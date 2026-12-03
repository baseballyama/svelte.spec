import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.default-value"],
	description: "defaultValue sets the default without changing the current value given by a text-only value attribute, on the client and after hydration of the server output (which has value=\"v\")",
	kind: "runtime",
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
