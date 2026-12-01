import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.comment.preserved"],
	description: "With preserveComments, comments produce DOM comment nodes on the client (hydrate mode is not used because server output differs in comment placement)",
	kind: "runtime",
	modes: ["client"],
	compileOptions: {"preserveComments":true},
	html: "<p>ab</p><span></span>",
	test: ({ target, assert }) => {
		const [p] = target.querySelectorAll('p');
		assert.deepEqual([...p.childNodes].map((n) => n.nodeType === 8 ? 'c:' + n.data : n.data), ['a', 'c: one ', 'b']);
		assert.ok([...target.childNodes].some((n) => n.nodeType === 8 && n.data === ' two '));
	}
});
