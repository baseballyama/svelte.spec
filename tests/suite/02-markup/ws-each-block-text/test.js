import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.whitespace.trim-edges', 'markup.whitespace.interior'],
	description: 'White space at the edges of each block branches is removed, including after an expression tag at the end of an element; the values of expression tags are not trimmed',
	kind: 'runtime',
	compileOptions: { runes: true },
	test: ({ target, assert }) => {
		const [a, b, c] = target.querySelectorAll('p');
		assert.equal(a.innerHTML.replace(/<!--[^>]*-->/g, ''), 'A<br>B<br>C<br>');
		assert.equal(b.textContent, 'space between');
		assert.equal(c.innerHTML.replace(/<!--[^>]*-->/g, ''), '<span>A</span><span>B</span><span>C</span>');
	}
});
