import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.shorthand", "class.spread"],
	description: "A shorthand class: directive whose name is a store subscription, on an element with spread attributes, is rendered by the server with the class $name and hydrates (server and hydrate modes; client mode is tested by class-shorthand-store-spread)",
	kind: 'runtime',
	modes: ['server', 'hydrate'],
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ['$active']);
		assert.equal(target.querySelector('div').id, 'x');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ['$active']);
	}
});
