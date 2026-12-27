import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.interior', 'markup.whitespace.collapse-between', 'markup.whitespace.trim-edges'],
	description: 'White space between an expression tag and an element is collapsed, white space between an expression tag and the edge of the fragment is removed, and other white space next to an expression tag is kept',
	kind: 'runtime',
	html: '<p>1 <b>x</b></p><p>1</p><p>1 a</p>',
	test: ({ target, assert }) => {
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['1 x', '1', '1  a']);
	}
});
