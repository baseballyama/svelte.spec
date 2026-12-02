import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.precedence', 'class.update'],
	description: 'A class: directive written before the class attribute still takes precedence over it, on mount and after the class attribute changes',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ['small', 'dark extra small']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['big', 'big dark extra']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ['small', 'dark extra small']);
	}
});
