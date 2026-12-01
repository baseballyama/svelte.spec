import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.class.static-empty"],
	description: "class=\"\" produces no attribute; a valueless class produces an empty one",
	kind: "runtime",
	html: "<div></div><div class=\"\"></div>",
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('div');
		assert.ok(!a.hasAttribute('class'));
		assert.ok(b.hasAttribute('class'));
	}
});
