import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.shorthand", "class.spread"],
	description: "A shorthand class: directive whose name is a store subscription, on an element with spread attributes, toggles the class $name according to the store value (client mode only: server rendering and hydration are tested by class-shorthand-store-spread-server)",
	kind: 'runtime',
	modes: ['client'],
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ['$active']);
		assert.equal(target.querySelector('div').id, 'x');
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['']);
	}
});
