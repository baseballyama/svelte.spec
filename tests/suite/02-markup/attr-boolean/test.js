import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.runtime.boolean","attr.server.boolean"],
	description: "Boolean attributes are present iff the value is truthy",
	kind: "runtime",
	html: "<input readonly=\"\" required=\"\"><input><details open=\"\"></details>",
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('input');
		assert.equal(a.disabled, false);
		assert.equal(a.readOnly, true);
		assert.equal(a.required, true);
		assert.equal(b.checked, false);
		assert.equal(target.querySelector('details').open, true);
	}
});
