import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.textarea.content'],
	description: 'The end tag of a textarea is the first match of `</textarea(\\s[^>]*)?>`: `</textar`, `</textaread` are content, and the end tag may contain white space and other text before `>`',
	kind: 'runtime',
	test: ({ target, assert }) => {
		const [a, b, c] = target.querySelectorAll('textarea');
		assert.equal(a.value, 'x </textar y');
		assert.equal(b.value, 'p </textaread >q1');
		assert.equal(c.value, 'r');
		assert.equal(target.querySelectorAll('textarea').length, 3);
	}
});
