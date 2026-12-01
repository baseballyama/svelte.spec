import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.style.string","attr.style.server"],
	description: "A style String sets the inline style",
	kind: "runtime",
	ssrHtml: "<div style=\"color: red\"></div><div style=\"color: blue; display: none\"></div>",
	test: ({ target, assert }) => {
		const [a, b] = target.querySelectorAll('div');
		assert.equal(a.style.color, 'red');
		assert.equal(b.style.color, 'blue');
		assert.equal(b.style.display, 'none');
	}
});
