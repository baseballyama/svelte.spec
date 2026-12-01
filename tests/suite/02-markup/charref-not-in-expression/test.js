import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.charref.no-other-decoding"],
	description: "References inside expressions are not decoded",
	kind: "runtime",
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').textContent, "&amp;|&");
	}
});
