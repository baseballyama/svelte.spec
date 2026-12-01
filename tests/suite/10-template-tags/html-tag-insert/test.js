import { defineTest } from '#harness';

export default defineTest({
	spec: ["html-tag.insert", "html-tag.siblings", "html-tag.server"],
	description: "An HTML tag inserts parsed markup without escaping, as siblings of the surrounding nodes",
	kind: "runtime",
	html: "<p>before <b>bold</b> and <i>italic</i> after</p>",

	test({ target, assert }) {
		const p = target.querySelector('p');
		assert.equal(p.querySelector('b').parentNode, p);
		assert.equal(p.querySelector('i').parentNode, p);
	}
});
