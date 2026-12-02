import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.truthy', 'class.update'],
	description: 'A class: directive in an each block whose condition reads the each context and state is evaluated per item and updated per item',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ['', 'selected', '']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['', '', 'selected']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ['', 'selected', '']);
	}
});
