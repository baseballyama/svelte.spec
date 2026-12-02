import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};
const initial = ['bar foo', 'one three two', 'active', 'one three two', 'one two x'];

export default defineTest({
	spec: ['class.truthy', 'class.shorthand', 'class.update', 'class.spread', 'class.server', 'class.hydrate'],
	description: 'In legacy mode, shorthand and expression class: directives, also combined with a dynamic class attribute and spread attributes, set the classes and update them when the variables they read are reassigned',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), initial);
		assert.equal(target.querySelectorAll('div')[3].getAttribute('role'), 'button');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['bar', 'one three', '', 'one three', 'one two x']);
		const spread = target.querySelectorAll('div')[3];
		assert.equal(spread.getAttribute('role'), null);
		assert.equal(spread.getAttribute('aria-label'), 'Test');
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), initial);
	}
});
