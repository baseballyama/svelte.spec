import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.whitespace.pre-newline"],
	description: "A leading line feed in pre and textarea is not part of the content",
	kind: "runtime",
	test: ({ target, assert }) => {
		const [a, b, c] = target.querySelectorAll('pre');
		assert.equal(a.textContent, 'x');
		assert.equal(b.textContent, '\ny');
		assert.equal(c.textContent, 'z');
		assert.equal(target.querySelector('textarea').value, 't');
	}
});
