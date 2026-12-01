import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.value-property"],
	description: "A dynamic value attribute of input sets the value property; a static one sets the attribute",
	kind: "runtime",
	compileOptions: {"runes":true},
	test: ({ target, assert, flushSync }) => {
		const [button] = target.querySelectorAll('button');
		const [a, b] = target.querySelectorAll('input');
		assert.equal(a.value, 'a');
		assert.equal(b.value, 's');
		assert.equal(b.getAttribute('value'), 's');
		button.click();
		flushSync();
		assert.equal(a.value, '');
	}
});
