import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.checked-property"],
	description: "A dynamic checked attribute sets the checked property",
	kind: "runtime",
	compileOptions: {"runes":true},
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const input = target.querySelector('input');
		assert.equal(input.checked, true);
		button.click();
		flushSync();
		assert.equal(input.checked, false);
	}
});
