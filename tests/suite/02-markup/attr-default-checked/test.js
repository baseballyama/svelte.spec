import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.default-value"],
	description: "defaultChecked sets the default without changing the current checked state given by a checked attribute, on the client and after hydration",
	kind: "runtime",
	compileOptions: {"runes":true},
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const input = target.querySelector('input');
		assert.equal(input.checked, true);
		assert.equal(input.defaultChecked, false);
		button.click();
		flushSync();
		assert.equal(input.defaultChecked, true);
		assert.equal(input.checked, true);
	}
});
