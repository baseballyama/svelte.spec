import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.attribute-without-semicolon","attr.eval.text"],
	description: "In attribute values, legacy names without `;` are not decoded before `=`, alphanumerics or `_`",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('a').getAttribute('href'), '?a=1&copy=2&b=3&ampc&amp_&-');
	}
});
