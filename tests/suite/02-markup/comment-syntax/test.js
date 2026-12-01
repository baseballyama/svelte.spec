import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.comment.syntax","markup.comment.removed"],
	description: "A comment ends at the first `-->`, may contain `--`, and is not rendered",
	kind: "runtime",
	html: "<p>abc</p>",
	test: ({ target, assert }) => {
		const [p] = target.querySelectorAll('p');
		assert.equal([...p.childNodes].filter((n) => n.nodeType === 8 && n.data !== '' && !n.data.startsWith('[') && !n.data.startsWith(']')).length, 0);
		assert.equal(p.textContent, 'abc');
	}
});
