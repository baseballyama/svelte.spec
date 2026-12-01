import { defineTest } from '#harness';

const classes = (root, selector) => [...root.querySelectorAll(selector)].map((el) => [...el.classList].sort().join(' '));
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ["class.update","class.hydrate"],
	description: "Changing a condition adds or removes the class; changing the class attribute recomputes the classes with the current directive values",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target, 'div'), ["a b"]);
		const [toggle, change] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['a on']);
		change.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['c on']);
		toggle.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['b c']);
		toggle.click();
		flushSync();
		assert.deepEqual(classes(target, 'div'), ['c on']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html), 'div'), ["a b"]);
	}
});
