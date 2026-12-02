import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => (el.getAttribute('class') ?? '').split(/\s+/).filter(Boolean).sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.svg'],
	description: 'class: directives on MathML elements set and update the class attribute as on HTML elements',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'mi'), ['base on']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'mi'), ['base off']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'mi'), ['base on']);
	}
});
